import Mathlib

/-! Finite enumeration of 24-bit restrictions of a hypothetical 44-element
3-progression-free subset of [1,212]. The boundary condition uses the published
values r₃(203)=41 and r₃(208)=42. -/

namespace Erdos142Hybrid

/-- A mask with no positive-step three-term progression inside its bit width. -/
def freeMask (w a : Nat) : Bool :=
  (List.range ((w+1)/2)).all fun d =>
    d == 0 || (a &&& (a >>> d) &&& (a >>> (2*d))) == 0

def shells : List Nat := (List.range 512).filter fun a =>
  a.testBit 0 && (2 ≤ ((List.range 4).countP a.testBit)) &&
  (3 ≤ ((List.range 9).countP a.testBit)) && freeMask 9 a

def centers : List Nat := (List.range 256).filter (freeMask 8)

def encode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (encode n (fun j => f (j+1)))

private lemma encode_lt (n : ℕ) (f : ℕ → Bool) : encode n f < 2^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    have hy := ih (fun j => f (j+1))
    rw [encode,Nat.bit_val,pow_succ]
    cases f 0 <;> simp <;> omega

private lemma encode_bit (n : ℕ) (f : ℕ → Bool) (j : ℕ) :
    (encode n f).testBit j = if j<n then f j else false := by
  induction n generalizing f j with
  | zero => simp [encode]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [encode, Nat.zero_lt_succ, if_true, Nat.testBit_zero, Nat.bit_val]
      cases f 0 <;> simp
    | succ j => simp [encode, Nat.testBit_bit_succ, ih] 

/-- The offset i−j of a left point i+1 and right point 212−j equals 2q−7
precisely when their midpoint is 103+q. -/
def cross (a b : Nat) : Nat :=
  encode 8 (fun q =>
    if 7 ≤ 2*q then (a &&& (b <<< (2*q-7))) != 0
    else ((a <<< (7-2*q)) &&& b) != 0)

def maskedCount (a : Nat) : Nat := centers.countP fun z => z &&& a == 0

def reflect8 (z : Nat) : Nat :=
  ((List.range 8).filter z.testBit).foldl (fun x i => x ||| (1 <<< (7-i))) 0

def fixedCount (a : Nat) : Nat :=
  centers.countP fun z => z &&& a == 0 && reflect8 z == z

def orientedCount : Nat :=
  (shells.map fun l => (shells.map fun r => maskedCount (cross l r)).sum).sum

def symmetricCount : Nat := (shells.map fun a => fixedCount (cross a a)).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts : shells.length = 41 ∧ orientedCount = 14501 ∧
    symmetricCount = 131 ∧ (orientedCount + symmetricCount)/2 = 7316 := by
  decide +kernel

end Erdos142Hybrid
#print axioms Erdos142Hybrid.counts
namespace Erdos142Hybrid
open Finset

private lemma noAP_bits {w : ℕ} (p : ℕ → Bool)
    (h : ∀ i d, 0<d → i+2*d<w → p i=true → p (i+d)=true → p (i+2*d)=false) :
    freeMask w (encode w p) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  by_cases hzero : d=0
  · simp [hzero]
  · simp only [beq_iff_eq, Bool.or_eq_true, hzero, false_or]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight,Nat.zero_testBit,Bool.and_eq_false_imp]
    rw [encode_bit,encode_bit,encode_bit]
    by_cases p0 : p i = true <;> by_cases p1 : p (i+d) = true <;>
      split_ifs <;> simp_all [Nat.add_comm]
    all_goals first | omega | simpa [Nat.add_comm] using h i d (by omega) (by omega) p0 (by simpa [Nat.add_comm] using p1)

private lemma leftCount {A : Finset ℕ} {N w : ℕ}
    (hA : A ⊆ Ico 0 N) (free : ThreeAPFree (A : Set ℕ)) :
    A.card ≤ (Nat.count (fun i => i∈A) w) + rothNumberNat (N-w) := by
  classical
  rw [Nat.count_eq_card_filter_range]
  let B := A.filter (fun i => w ≤ i)
  have hB := (free.mono (show (B : Set ℕ) ⊆ A from fun _ h => (mem_filter.mp h).1)).le_addRothNumber
      (show B ⊆ Ico w N from fun x hx => mem_Ico.mpr ⟨(mem_filter.mp hx).2,(mem_Ico.mp (hA (mem_filter.mp hx).1)).2⟩)
  rw [addRothNumber_Ico] at hB
  have h := card_le_card (show A ⊆ ((range w).filter (fun i => i∈A)) ∪ B from by
    intro x hx
    by_cases h : x<w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩))
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left hB _))

end Erdos142Hybrid

namespace Erdos142Hybrid
open Finset

private lemma pack_count {w k : ℕ} (h : k≤w) (p : ℕ → Bool) :
    (List.range k).countP (encode w p).testBit = (List.range k).countP p := by
  apply List.countP_congr
  intro j hj
  simp only [List.mem_range] at hj
  simp [encode_bit, show j<w by omega]

def nearMask (A : Finset ℕ) : ℕ := encode 9 (fun i => decide (i ∈ A))
def centerMask (A : Finset ℕ) : ℕ := encode 8 (fun i => decide (102+i ∈ A))
def reflected (A : Finset ℕ) : Finset ℕ := A.image (fun a => 211-a)

private lemma shell_mem {a : ℕ} (ha : a<512) (h0 : a.testBit 0=true)
    (h4 : 2≤(List.range 4).countP a.testBit) (h9 : 3≤(List.range 9).countP a.testBit)
    (hf : freeMask 9 a=true) : a ∈ shells := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr ha,by simp only [h0,hf,decide_eq_true h4,decide_eq_true h9,
    Bool.and_self]⟩

private lemma table_arith {a b x y : ℕ} (hx : 44≤x+y) (hy : y≤a) (h : 44 = a+b) : b≤x := by omega

private lemma necessary_shell {A : Finset ℕ}
    (hA : A ⊆ Ico 0 212) (free : ThreeAPFree (A : Set ℕ)) (hcard : A.card=44)
    (h211 : rothNumberNat 211 ≤ 43) (h208 : rothNumberNat 208 ≤ 42)
    (h203 : rothNumberNat 203 ≤ 41) : nearMask A ∈ shells := by
  have hcnt (k : ℕ) : 44 ≤ Nat.count (fun i => i∈A) k + rothNumberNat (212-k) := by
    rw [← hcard]
    exact leftCount hA free
  have c1 := table_arith (hcnt 1) h211 (by decide : 44=43+1)
  have c4 := table_arith (hcnt 4) h208 (by decide : 44=42+2)
  have c9 := table_arith (hcnt 9) h203 (by decide : 44=41+3)
  have h0 : 0 ∈ A := by
    by_contra h
    simp [Nat.count, h] at c1
  apply shell_mem (encode_lt 9 _)
  · rw [encode_bit,if_pos (by decide : 0<9)]
    exact decide_eq_true h0
  · rw [pack_count (by decide : 4≤9)]
    exact c4
  · rw [pack_count (by decide : 9≤9)]
    exact c9
  · apply noAP_bits
    intro i d hd hi ha hb
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb ⊢
    intro hc
    have := free ha hb hc (by omega)
    omega

private lemma necessary_centers {A : Finset ℕ} (free : ThreeAPFree (A : Set ℕ)) :
    centerMask A ∈ centers := by
  simp only [centers, List.mem_filter, List.mem_range, centerMask]
  refine ⟨by simpa using encode_lt 8 (fun i => decide (102+i ∈ A)), ?_⟩
  apply noAP_bits
  intro i d hd hi ha hb
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
  intro hc
  have := free ha hb hc (by omega)
  omega

private lemma reflection_specs {A : Finset ℕ} (hA : A ⊆ Ico 0 212)
    (free : ThreeAPFree (A : Set ℕ)) :
    reflected A ⊆ Ico 0 212 ∧ (reflected A).card=A.card ∧
      ThreeAPFree ((reflected A : Finset ℕ) : Set ℕ) ∧
      ∀ i < 212, i ∈ reflected A ↔ 211-i ∈ A := by
  have hbound (a : ℕ) (ha : a∈A) : a≤211 := by
    have := (mem_Ico.mp (hA ha)).2
    omega
  have refl (i : ℕ) (hi : i < 212) : i ∈ reflected A ↔ 211-i ∈ A := by
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      simpa [Nat.sub_sub_self (hbound x hx)] using hx
    · intro hx
      exact mem_image.mpr ⟨211-i, hx, by omega⟩
  refine ⟨?_,?_,?_,refl⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · apply card_image_of_injOn
    intro a ha b hb heq
    have := hbound a ha
    have := hbound b hb
    change 211-a=211-b at heq
    omega
  · intro a ha b hb c hc heq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have := hbound x hx
    have := hbound y hy
    have := hbound z hz
    have := free hx hy hz (by omega)
    omega

private lemma positiveBit {a : ℕ} (h : a≠0) : ∃ i, a.testBit i = true := by
  by_contra! hf
  exact h (Nat.eq_of_testBit_eq fun i => by simpa using hf i)
  
private lemma bit_lt_nine {a i : ℕ} (ha : a ∈ shells) (hb : a.testBit i = true) : i<9 := by
  have bound := List.mem_range.mp (List.mem_filter.mp ha).1
  by_contra! hi
  have hpow : 512 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le bound hpow)
  simp [hb] at this

private theorem cross_witness (l : ℕ) (hl : l ∈ shells) (r : ℕ) (hr : r ∈ shells)
    (q : Fin 8) (h : (cross l r).testBit q=true) :
    ∃ i : Fin 9, ∃ j : Fin 9, l.testBit i=true ∧ r.testBit j=true ∧
      i.val + (211-j.val) = (102+q.val)+(102+q.val) := by
  simp only [cross,encode_bit, q.isLt, if_true] at h
  split_ifs at h with hside
  · obtain ⟨i,hi⟩ := positiveBit (by simpa using h)
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨hi,hle,hj⟩ := hi
    have hbi := bit_lt_nine hl hi
    have hbj := bit_lt_nine hr hj
    exact ⟨⟨i,hbi⟩,⟨i-(2*q.val-7),hbj⟩,hi,hj,by dsimp; omega⟩
  · obtain ⟨j,hj⟩ := positiveBit (by simpa using h)
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨⟨hle,hi⟩,hj⟩ := hj
    have hbi := bit_lt_nine hl hi
    have hbj := bit_lt_nine hr hj
    exact ⟨⟨j-(7-2*q.val),hbi⟩,⟨j,hbj⟩,hi,hj,by dsimp; omega⟩

/-- Every actual 44-point 3-free set in the 212-point interval falls into a cube
enumerated by orientedCount. The hypotheses state its three table dependencies. -/
theorem covered {A : Finset ℕ} (hA : A ⊆ Ico 0 212)
    (free : ThreeAPFree (A : Set ℕ)) (hcard : A.card=44)
    (h211 : rothNumberNat 211 ≤ 43) (h208 : rothNumberNat 208 ≤ 42)
    (h203 : rothNumberNat 203 ≤ 41) :
    nearMask A ∈ shells ∧ nearMask (reflected A) ∈ shells ∧ centerMask A ∈ centers ∧
    centerMask A &&& cross (nearMask A) (nearMask (reflected A)) = 0 := by
  obtain ⟨hr,hrc,hrf,hrmem⟩ := reflection_specs hA free
  have hl := necessary_shell hA free hcard h211 h208 h203
  have hright := necessary_shell hr hrf (hrc.trans hcard) h211 h208 h203
  refine ⟨hl,hright,necessary_centers free,?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit,Nat.testBit_and]
  by_cases hc : (centerMask A).testBit k = true
  · simp only [hc,Bool.true_and]
    by_contra! hc'
    simp only [Bool.not_eq_false] at hc'
    have hkc := hc
    simp only [centerMask,encode_bit] at hkc
    split_ifs at hkc with hk
    · obtain ⟨i,j,hi,hj,he⟩ := cross_witness _ hl _ hright ⟨k,hk⟩ hc'
      simp only [nearMask,encode_bit, i.isLt, j.isLt, if_true,decide_eq_true_eq] at hi hj
      have hj' := (hrmem j (by omega)).mp hj
      have heq := free hi (of_decide_eq_true hkc) hj' he
      omega
  · simp [Bool.eq_false_iff.mpr hc]
end Erdos142Hybrid
#print axioms Erdos142Hybrid.covered
namespace Erdos142Hybrid
open Finset

/-- Each reflected pair has one canonical representative. -/
def canonical (A : Finset ℕ) : Prop :=
  nearMask A < nearMask (reflected A) ∨
    nearMask A = nearMask (reflected A) ∧ centerMask A ≤ reflect8 (centerMask A)

def canonicalCount : Nat :=
  (shells.map fun l => (shells.map fun r =>
    if l < r then maskedCount (cross l r)
    else if l = r then centers.countP (fun z => z &&& cross l r == 0 && (z ≤ reflect8 z))
    else 0).sum).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actualCanonicalCount : canonicalCount = 7316 := by decide +kernel

private theorem reflect_finite :
    (∀ z : Fin 256, reflect8 z.val < 256) ∧
    (∀ z : Fin 256, ∀ i : Fin 8,
      (reflect8 z.val).testBit i.val = z.val.testBit (7-i.val)) := by decide +kernel

private lemma reflected_involution {A : Finset ℕ} (hA : A ⊆ Ico 0 212) :
    reflected (reflected A) = A := by
  ext x
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have := (mem_Ico.mp (hA ha)).2
    simpa [Nat.sub_sub_self (show a≤211 by omega)] using ha
  · intro hx
    have := (mem_Ico.mp (hA hx)).2
    exact mem_image.mpr ⟨211-x, mem_image.mpr ⟨x,hx,rfl⟩, by omega⟩

private lemma center_reflect {A : Finset ℕ} (hA : A ⊆ Ico 0 212)
    (free : ThreeAPFree (A : Set ℕ)) :
    centerMask (reflected A) = reflect8 (centerMask A) := by
  have hm : centerMask A < 256 := encode_lt 8 _
  have hm' : reflect8 (centerMask A) < 256 := reflect_finite.1 ⟨_,hm⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<8
  · rw [reflect_finite.2 ⟨_,hm⟩ ⟨i,hi⟩]
    simp only [centerMask,encode_bit, hi, if_true, show 7-i<8 by omega]
    have he := (reflection_specs hA free).2.2.2 (102+i) (by omega)
    rw [show 211-(102+i)=102+(7-i) by omega] at he
    simp [he]
  · have hp : 256 ≤ 2^i :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ i by omega)
    have hleft : centerMask (reflected A) < 256 := encode_lt 8 _
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hp),
      Nat.testBit_lt_two_pow (hm'.trans_le hp)]

/-- A hypothetical set or its reflection satisfies the canonical cut counted
above, with all selected coordinates inherited from the original set. -/
theorem covered_up_to_reflection {A : Finset ℕ} (hA : A ⊆ Ico 0 212)
    (free : ThreeAPFree (A : Set ℕ)) (hcard : A.card=44)
    (h211 : rothNumberNat 211 ≤ 43) (h208 : rothNumberNat 208 ≤ 42)
    (h203 : rothNumberNat 203 ≤ 41) :
    ∃ B : Finset ℕ, (B=A ∨ B=reflected A) ∧ canonical B ∧
      nearMask B ∈ shells ∧ nearMask (reflected B) ∈ shells ∧ centerMask B ∈ centers ∧
      centerMask B &&& cross (nearMask B) (nearMask (reflected B)) = 0 := by
  by_cases hc : canonical A
  · exact ⟨A,Or.inl rfl,hc,covered hA free hcard h211 h208 h203⟩
  obtain ⟨hr,hrc,hrf,_⟩ := reflection_specs hA free
  have hswap : canonical (reflected A) := by
    unfold canonical at *
    rw [reflected_involution hA]
    rcases lt_trichotomy (nearMask A) (nearMask (reflected A)) with h|h|h
    · exact (hc (Or.inl h)).elim
    · right
      refine ⟨h.symm,?_⟩
      have hct : reflect8 (centerMask A) < centerMask A :=
        lt_of_not_ge (fun hge => hc (Or.inr ⟨h,hge⟩))
      have hrev := center_reflect hr hrf
      rw [reflected_involution hA] at hrev
      rw [← hrev,center_reflect hA free]
      exact hct.le
    · exact Or.inl h
  exact ⟨reflected A,Or.inr rfl,hswap,covered hr hrf (hrc.trans hcard) h211 h208 h203⟩

end Erdos142Hybrid
#print axioms Erdos142Hybrid.covered_up_to_reflection
#print axioms Erdos142Hybrid.actualCanonicalCount
