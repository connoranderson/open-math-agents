import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-!
# Finite seven-term-progression-free sets

The seven-term witnesses, subadditivity and residue-fiber theorems use the
formal-conjectures definition of the largest progression-free subset of
[1,N]. The numerical evaluations retain their finite upper inputs as
explicit hypotheses. For example, Rubin's published bound r₇(94) ≤ 72
gives r₇(188) = 144. Our independent enumeration and LRAT checks find
r₇(66) ≤ 51, needed at 136, 137 and 138. Details, corrections to Rubin's
printed table, and reproducibility instructions accompany this file.

Karl C. Rubin, On sequences of integers with no k terms in arithmetic
progression (1973), Table I: https://oeis.org/A003002/a003002.pdf .
The digit construction goes back to S. S. Wagstaff Jr., On k-free
sequences of integers (1972): https://doi.org/10.1090/S0025-5718-1972-0325500-5 .
-/

namespace Erdos142Seven
open Finset

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

theorem free_iff {k : ℕ} (hk : 1 < k) (s : Set ℕ) :
    s.IsAPOfLengthFree k ↔
    ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i*d ∈ s := by
  constructor
  · intro h a d hd ha
    let f : ℕ ↪ ℕ := ⟨fun i => a+i*d, fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)⟩
    let t := (range k).map f
    have hcard : ((t:Set ℕ)).encard = k  := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      simp [t]
    have heq : (t:Set ℕ) = {a + i • d | (i : ℕ) (_ : (i:ℕ∞) < k)} := by
      ext x
      simp [t,f]
      rfl
    have hsub : (t:Set ℕ) ⊆ s := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact ha i (mem_range.mp hi)
    have hb := h _ hsub ⟨a,d,hcard,heq⟩
    exact (show ¬ (k:ℕ∞) ≤ 1 by exact_mod_cast Nat.not_le_of_gt hk) hb
  · intro h t ht hap
    exfalso
    obtain ⟨a,d,hcard,heq⟩ := hap
    have inc (i : ℕ) (hi : i<k) : a+i*d∈s := by
      apply ht
      rw [heq]
      exact ⟨i,by exact_mod_cast hi,by simp⟩
    apply h a d _ inc
    by_contra! hz
    have hd : d=0 := by omega
    subst d
    have ht' : t={a} := by
      rw [heq]
      ext x
      constructor
      · rintro ⟨i,_,rfl⟩
        simp
      · rintro rfl
        exact ⟨0,by exact_mod_cast (show 0<k by omega),by simp⟩
    change t.encard = k at hcard
    rw [ht',Set.encard_singleton] at hcard
    have he : 1=k := by exact_mod_cast hcard
    omega

private theorem card_le {k N : ℕ} (S : Finset ℕ) (hs : S ⊆ Icc 1 N)
    (hf : (S:Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,hs,hf,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨A,hA,_,rfl⟩
  exact card_le_card hA

theorem subadditive (k m n : ℕ) (hk : 1<k) : r k (m+n) ≤ r k m + r k n := by
  unfold r Set.IsAPOfLengthFree.maxCard at ⊢
  apply csSup_le'
  rintro _ ⟨s,hs,hf,rfl⟩
  let l := s.filter (· ≤ m)
  let u := s.filter (fun x => ¬ x ≤ m)
  let t := u.image (fun x => x-m)
  have hl : l ⊆ Icc 1 m := by
    intro x hx
    obtain ⟨hm,hu⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hs hm)).1,hu⟩
  have hlf : (l:Set ℕ).IsAPOfLengthFree k :=
    fun a b => hf a (Set.Subset.trans b (fun _ h => (mem_filter.mp h).1))
  have htu : t ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hgt⟩ := mem_filter.mp hy
    have hb := (mem_Icc.mp (hs hm)).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have htf : (t:Set ℕ).IsAPOfLengthFree k := by
    rw [free_iff hk] at hf ⊢
    intro a d hd ha
    apply hf (m+a) d hd
    intro i hi
    obtain ⟨y,hy,he⟩ := mem_image.mp (ha i hi)
    obtain ⟨hm,hgt⟩ := mem_filter.mp hy
    change y - m = a + i*d at he
    have heq : m+a+i*d=y := by omega
    rwa [heq]
  have hct : t.card = u.card := card_image_of_injOn fun x hx y hy he => by
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    change x-m=y-m at he
    omega
  have hh : l.card + u.card = s.card := card_filter_add_card_filter_not ..
  have h₁ := card_le l hl hlf
  have h₂ := card_le t htu htf
  change s.card ≤ r k m + r k n
  omega

-- The bit-mask verifier is shared with the finite event certificates.
def maskSet (N M : ℕ) := (Icc 1 N).filter fun a => M.testBit a

def common (M d : ℕ) : ℕ → ℕ
  | 0 => M
  | j+1 => common M d j &&& (M >>> ((j+1)*d))

private lemma common_bit (M d a j : ℕ) (h : ∀ i≤j, M.testBit (a+i*d)=true) :
    (common M d j).testBit a=true := by
  induction j with
  | zero => simpa [common] using h 0 le_rfl
  | succ j ih =>
    simp only [common,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    exact ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)),by simpa only [Nat.add_comm] using h (j+1) le_rfl⟩

private lemma certified_free (N M k : ℕ) (hk : 2≤k)
    (hc : ∀ d : Fin (N+1), d.val≠0 → common M d.val (k-1)=0) :
    ((maskSet N M : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t hsub hAP
  exfalso
  obtain ⟨a,d,hs,he⟩ := hAP
  have inside (i : ℕ) (hi : i<k) : a+i*d ∈ maskSet N M := by
    apply hsub
    rw [he]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have hd : d≠0 := by
    rintro rfl
    have hh : t={a} := by
      rw [he]
      ext x
      constructor
      · rintro ⟨i,_,rfl⟩
        simp
      · rintro rfl
        exact ⟨0,by exact_mod_cast (show 0<k by omega),by simp⟩
    change t.encard = k at hs
    rw [hh,Set.encard_singleton] at hs
    have bad : (1:ℕ)=k := by exact_mod_cast hs
    omega
  have hlim := (mem_Icc.mp (mem_filter.mp (inside 1 (by omega))).1).2
  have hdN : d<N+1 := by omega
  have hit := common_bit M d a (k-1) fun i hi =>
    of_decide_eq_true (by simpa using (mem_filter.mp (inside i (by omega))).2)
  rw [hc ⟨d,hdN⟩ hd] at hit
  simp at hit


theorem numeric_lower (N M v : ℕ)
    (hc : ∀ d : Fin (N+1), d.val≠0 → common M d.val 6=0)
    (hcard : (maskSet N M).card=v) : v≤r 7 N :=
  hcard ▸ card_le (maskSet N M) (filter_subset _ _) (certified_free N M 7 (by decide) hc)

def witness188 : ℕ := 778459467183605657461590574302616414378624292223193169790

set_option maxRecDepth 5000 in
theorem lower188 : 144 ≤ r 7 188 := by
  have hc : ∀ d : Fin 189, d.val≠0 → common witness188 d.val 6=0 := by decide
  have hf := certified_free 188 witness188 7 (by decide) hc
  have hcard : (maskSet 188 witness188).card=144 := by decide
  exact hcard ▸ card_le (maskSet 188 witness188) (filter_subset _ _) hf

theorem exact188 (rubin : r 7 94 ≤ 72) : r 7 188 = 144 := by
  have hu := subadditive 7 94 94 (by decide)
  change r 7 188 ≤ r 7 94 + r 7 94 at hu
  have hl := lower188
  omega

/-- If one class modulo seven is empty, every seven-term progression has
step divisible by seven. Thus all six nonempty fibers may be chosen
independently. The quotients in this formulation start at zero. -/
theorem punctured_iff (s : Set ℕ) (h : ∀ x ∈ s, x % 7 ≠ 0) :
    s.IsAPOfLengthFree 7 ↔
    ∀ j : Fin 7, {q : ℕ | 7*q+j.val∈s}.IsAPOfLengthFree 7 := by
  have hk : 1 < (7:ℕ) := by decide
  constructor
  · intro hf j
    apply (free_iff hk _).mpr
    have hf := (free_iff hk _).mp hf
    intro a d hd ha
    apply hf (7*a+j.val) (7*d) (by omega)
    intro i hi
    have hi' : 7*(a+i*d)+j.val∈s := ha i hi
    convert hi' using 1
    ring
  · intro hf
    apply (free_iff hk _).mpr
    intro a d hd ha
    have hzero : d%7=0 := by
      by_contra hz
      have hit : ∀ a d : Fin 7, d.val≠0 →
          ∃ i : Fin 7, (a.val+i.val*d.val)%7=0 := by decide
      obtain ⟨i,hi⟩ := hit ⟨a%7,Nat.mod_lt _ (by decide)⟩
        ⟨d%7,Nat.mod_lt _ (by decide)⟩ hz
      apply h _ (ha i i.isLt)
      change (a%7+i.val*(d%7))%7=0 at hi
      have he : (a%7+i.val*(d%7))%7 = (a+i.val*d)%7 := (Nat.mod_modEq a 7).add ((Nat.mod_modEq d 7).mul_left i.val)
      exact he.symm.trans hi
    have hd' : d=7*(d/7) := by omega
    let j : Fin 7 := ⟨a%7,Nat.mod_lt _ (by decide)⟩
    apply (free_iff hk _).mp (hf j) (a/7) (d/7) (by omega)
    intro i hi
    change 7*(a/7+i*(d/7))+a%7∈s
    convert ha i hi using 1
    have hv : a=7*(a/7)+a%7 := by omega
    calc
      7*(a/7+i*(d/7))+a%7 = (7*(a/7)+a%7)+i*(7*(d/7)) := by ring
      _ = a+i*d := by rw [← hv,← hd']

/-- Lift every element of s to six successive integers. -/
def lift (s : Finset ℕ) : Finset ℕ :=
  (s ×ˢ range 6).image (fun x => 7*(x.1-1)+x.2+1)

theorem lift_spec {N : ℕ} (s : Finset ℕ) (hs : s⊆Icc 1 N)
    (hf : (s:Set ℕ).IsAPOfLengthFree 7) :
    lift s ⊆ Icc 1 (7*N-1) ∧ (lift s).card = 6*s.card ∧
      ((lift s:Set ℕ)).IsAPOfLengthFree 7 := by
  have data {y : ℕ} (hy : y∈lift s) : (y/7+1)∈s ∧ y%7≠0 ∧ y≤7*N-1 := by
    obtain ⟨⟨x,j⟩,h,he⟩ := mem_image.mp hy
    obtain ⟨hx,hj⟩ := mem_product.mp h
    have hb := mem_Icc.mp (hs hx)
    have hj' := mem_range.mp hj
    change 7*(x-1)+j+1=y at he
    have hxy : y/7+1=x := by omega
    exact ⟨hxy ▸ hx, by omega, by omega⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,h₁,h₂⟩ := data hx
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  · unfold lift
    rw [card_image_of_injOn, card_product, card_range, mul_comm]
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have h₁ := mem_Icc.mp (hs hx)
    have h₂ := mem_Icc.mp (hs hy)
    have h₃ := mem_range.mp hi
    have h₄ := mem_range.mp hj
    change 7*(x-1)+i+1=7*(y-1)+j+1 at he
    exact Prod.ext (by omega) (by omega)
  · apply (punctured_iff _ (fun x hx => (data hx).2.1)).mpr
    intro j
    apply (free_iff (k:=7) (by decide) _).mpr
    intro a d hd ha
    apply (free_iff (k:=7) (by decide) _).mp hf (a+1) d hd
    intro i hi
    have hi' := (data (ha i hi)).1
    change (7*(a+i*d)+j.val)/7+1∈s at hi'
    have hj := j.isLt
    have he : (7*(a+i*d)+j.val)/7=a+i*d := by omega
    rw [he] at hi'
    change a+1+i*d∈s
    simpa only [Nat.add_right_comm] using hi'

/-- Among sets in [1,7N−1] omitting the zero class modulo seven, the exact
maximum is 6r₇(N).  This proves the upper bound for every such set; the lift
of each extremizer in [1,N] attains it, by `lift_spec`. -/
theorem punctured_upper {N : ℕ} (s : Finset ℕ) (hs : s⊆Icc 1 (7*N-1))
    (hf : (s:Set ℕ).IsAPOfLengthFree 7) (hp : ∀ x∈s, x%7≠0) :
    s.card ≤ 6*r 7 N := by
  have hsum : s.card = ∑ j ∈ Icc 1 6, (s.filter (fun x => x%7=j)).card :=
    card_eq_sum_card_fiberwise (f:=fun x : ℕ => x%7) fun x hx => by
      change x%7 ∈ Icc 1 6
      have hn := hp x hx
      have hb := Nat.mod_lt x (by decide : 0<7)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hpiece (j : ℕ) (hj : j∈Icc 1 6) : (s.filter (fun x => x%7=j)).card ≤ r 7 N := by
    let B := s.filter (fun x => x%7=j)
    let C := B.image (fun x => x/7+1)
    have hc : C.card=B.card := card_image_of_injOn fun x hx y hy he => by
      have h₁ := (mem_filter.mp hx).2
      have h₂ := (mem_filter.mp hy).2
      change x%7=j at h₁
      change y%7=j at h₂
      change x/7+1=y/7+1 at he
      omega
    have hI : C ⊆ Icc 1 N := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have h := mem_Icc.mp (hs (mem_filter.mp hx).1)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hfree : (C:Set ℕ).IsAPOfLengthFree 7 := by
      apply (free_iff (k:=7) (by decide) _).mpr
      intro a d hd ha
      have ha0 := ha 0 (by decide)
      obtain ⟨x,_,he⟩ := mem_image.mp ha0
      change x/7+1=a+0*d at he
      have ha1 : 1≤a := by omega
      apply (free_iff (k:=7) (by decide) _).mp hf (7*(a-1)+j) (7*d) (by omega)
      intro i hi
      obtain ⟨y,hy,he'⟩ := mem_image.mp (ha i hi)
      have hs' := (mem_filter.mp hy).1
      have hr := (mem_filter.mp hy).2
      change y%7=j at hr
      change y/7+1=a+i*d at he'
      have hid : y=7*(a-1)+j+i*(7*d) := by
        rw [show i*(7*d)=7*(i*d) by ring]
        omega
      exact hid ▸ hs'
    simpa only [hc] using card_le C hI hfree
  rw [hsum]
  calc
    _ ≤ ∑ _j ∈ Icc 1 6, r 7 N := sum_le_sum hpiece
    _ = _ := by simp

theorem amplify (N : ℕ) : 6*r 7 N ≤ r 7 (7*N-1) := by
  let sizes := { Finset.card s | (s : Finset ℕ) (_ : s⊆Icc 1 N) (_ : (s:Set ℕ).IsAPOfLengthFree (7:ℕ)) }
  have hne : sizes.Nonempty := by
    refine ⟨0,∅,empty_subset _,?_,rfl⟩
    apply (free_iff (k:=7) (by decide) _).mpr
    intro a d hd ha
    simpa using ha 0 (by decide)
  have hbd : BddAbove sizes := by
    refine ⟨(Icc 1 N : Finset ℕ).card,?_⟩
    rintro _ ⟨s,hs,_,rfl⟩
    exact card_le_card hs
  obtain ⟨s,hs,hf,he⟩ := Nat.sSup_mem hne hbd
  obtain ⟨h₁,h₂,h₃⟩ := lift_spec s hs hf
  have h := card_le _ h₁ h₃
  rw [h₂,he] at h
  exact h


set_option maxRecDepth 5000 in
theorem lower49 : 38 ≤ r 7 49 := by
  let M : ℕ := 419936935591806
  have hc : ∀ d : Fin 50, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 49 M 7 (by decide) hc
  have hcard : (maskSet 49 M).card=38 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower54 : 42 ≤ r 7 54 := by
  let M : ℕ := 17869122412986238
  have hc : ∀ d : Fin 55, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 54 M 7 (by decide) hc
  have hcard : (maskSet 54 M).card=42 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower55 : 43 ≤ r 7 55 := by
  let M : ℕ := 70787692197035902
  have hc : ∀ d : Fin 56, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 55 M 7 (by decide) hc
  have hcard : (maskSet 55 M).card=43 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower66 : 51 ≤ r 7 66 := by
  let M : ℕ := 71462977040476401534
  have hc : ∀ d : Fin 67, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 66 M 7 (by decide) hc
  have hcard : (maskSet 66 M).card=51 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower132 : 102 ≤ r 7 132 := by
  let M : ℕ := 10803295302248857099740449106058878631806
  have hc : ∀ d : Fin 133, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 132 M 7 (by decide) hc
  have hcard : (maskSet 132 M).card=102 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower136 : 105 ≤ r 7 136 := by
  let M : ℕ := 163249795682829288731332273235491037364094
  have hc : ∀ d : Fin 137, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 136 M 7 (by decide) hc
  have hcard : (maskSet 136 M).card=105 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower137 : 106 ≤ r 7 137 := by
  let M : ℕ := 337474367546349782024580072240556361629566
  have hc : ∀ d : Fin 138, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 137 M 7 (by decide) hc
  have hcard : (maskSet 137 M).card=106 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower138 : 107 ≤ r 7 138 := by
  let M : ℕ := 685923511273390768611075670250687010160510
  have hc : ∀ d : Fin 139, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 138 M 7 (by decide) hc
  have hcard : (maskSet 138 M).card=107 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower139 : 108 ≤ r 7 139 := by
  let M : ℕ := 1382821798727472741784066866270948307222398
  have hc : ∀ d : Fin 140, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 139 M 7 (by decide) hc
  have hcard : (maskSet 139 M).card=108 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

set_option maxRecDepth 5000 in
theorem lower140 : 108 ≤ r 7 140 := by
  let M : ℕ := 1382821798727472741784066866270948307222398
  have hc : ∀ d : Fin 141, d.val≠0 → common M d.val 6=0 := by dsimp only [M]; decide
  have hf := certified_free 140 M 7 (by decide) hc
  have hcard : (maskSet 140 M).card=108 := by dsimp only [M]; decide
  exact hcard ▸ card_le _ (filter_subset _ _) hf

theorem exact55_of_upper54 (h : r 7 54 ≤ 42) : r 7 55 = 43 := by
  have hone : r 7 1 ≤ 1 := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨u,hu,_,rfl⟩
    simpa using card_le_card hu
  have hs : r 7 55 ≤ r 7 54 + r 7 1 := subadditive 7 54 1 (by decide)
  have hl := lower55
  omega

theorem exact_from_split (N a b u v : ℕ) (hn : N=a+b) (h₁ : r 7 a ≤ u)
    (h₂ : r 7 b ≤ v) (h₃ : u+v ≤ r 7 N) : r 7 N = u+v := by
  have hu := subadditive 7 a b (by decide)
  rw [← hn] at hu
  omega

theorem exact132 (ha : r 7 62 ≤ 48) (hb : r 7 70 ≤ 54) : r 7 132 = 102 :=
  exact_from_split 132 62 70 48 54 rfl ha hb lower132

theorem exact136 (ha : r 7 66 ≤ 51) (hb : r 7 70 ≤ 54) : r 7 136 = 105 :=
  exact_from_split 136 66 70 51 54 rfl ha hb lower136

theorem exact137 (ha : r 7 66 ≤ 51) (hb : r 7 71 ≤ 55) : r 7 137 = 106 :=
  exact_from_split 137 66 71 51 55 rfl ha hb lower137

theorem exact138 (ha : r 7 66 ≤ 51) (hb : r 7 72 ≤ 56) : r 7 138 = 107 :=
  exact_from_split 138 66 72 51 56 rfl ha hb lower138

theorem exact139 (ha : r 7 45 ≤ 36) (hb : r 7 94 ≤ 72) : r 7 139 = 108 :=
  exact_from_split 139 45 94 36 72 rfl ha hb lower139

theorem exact140 (ha : r 7 70 ≤ 54) : r 7 140 = 108 :=
  exact_from_split 140 70 70 54 54 rfl ha ha lower140

/-- The 38-element seed on [49] exceeds the two base-seven digit construction
of size 36 there. Every subsequent amplification preserves the factor 38/36. -/
theorem powers_lower (m : ℕ) : 38*6^m ≤ r 7 (49*7^m) := by
  induction m with
  | zero => simpa using lower49
  | succ m ih =>
    have h := amplify (49*7^m)
    have mono {u v : ℕ} (hu : u≤v) : r 7 u ≤ r 7 v := by
      unfold r Set.IsAPOfLengthFree.maxCard
      apply csSup_le'
      rintro _ ⟨s,hs,hf,rfl⟩
      apply card_le s _ hf
      exact hs.trans (Finset.Icc_subset_Icc_right hu)
    have h' := mono (Nat.sub_le (7*(49*7^m)) 1)
    calc
      38*6^(m+1) = 6*(38*6^m) := by ring
      _ ≤ 6*r 7 (49*7^m) := Nat.mul_le_mul_left _ ih
      _ ≤ r 7 (7*(49*7^m)-1) := h
      _ ≤ r 7 (7*(49*7^m)) := h'
      _ = r 7 (49*7^(m+1)) := by ring_nf

end Erdos142Seven

#print axioms Erdos142Seven.exact188
#print axioms Erdos142Seven.lower54
#print axioms Erdos142Seven.lower55
#print axioms Erdos142Seven.lower66
#print axioms Erdos142Seven.punctured_iff
#print axioms Erdos142Seven.amplify
#print axioms Erdos142Seven.powers_lower
#print axioms Erdos142Seven.exact132
#print axioms Erdos142Seven.exact136
#print axioms Erdos142Seven.exact137
#print axioms Erdos142Seven.exact138
#print axioms Erdos142Seven.exact139
#print axioms Erdos142Seven.exact140

#print axioms Erdos142Seven.punctured_upper

#print axioms Erdos142Seven.exact55_of_upper54
