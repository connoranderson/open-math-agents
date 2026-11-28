import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Std.Sat.CNF
import Std.Tactic.BVDecide.LRAT.Checker

namespace Erdos142Upper
open Finset Std.Sat

abbrev Var := Sum ℕ (ℕ × ℕ)
abbrev Clause := CNF.Clause Var
def pt (x : ℕ) : Var := .inl x
def countVar (i t : ℕ) : Var := .inr (i,t)
def prefixCard (A : Finset ℕ) (i : ℕ) := (A.filter (· ≤ i)).card

private lemma prefix_step (A : Finset ℕ) (i : ℕ) :
    prefixCard A (i+1) = prefixCard A i + if i+1∈A then 1 else 0 := by
  by_cases h : i+1∈A
  · have he : A.filter (· ≤ i+1) = insert (i+1) (A.filter (· ≤ i)) := by
      ext x
      simp only [mem_filter,mem_insert]
      by_cases hx : x=i+1
      · subst x
        simp [h]
      · constructor
        · rintro ⟨ha,hle⟩
          exact .inr ⟨ha,by omega⟩
        · rintro (he | ⟨ha,hle⟩)
          · contradiction
          · exact ⟨ha,by omega⟩
    simp [prefixCard,he,h]
  · have he : A.filter (· ≤ i+1) = A.filter (· ≤ i) := by
      ext x
      simp only [mem_filter]
      by_cases hx : x=i+1
      · subst x
        simp [h]
      · exact and_congr_right fun _ => by omega
    simp [prefixCard,he,h]

private lemma ap_gap {k : ℕ} (hk : 1<k) {A : Finset ℕ}
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (a d : ℕ) (hd : 0<d) :
    ∃ j<k, a+j*d∉A := by
  by_contra! hall
  let T := (range k).image (fun j : ℕ => a+j*d)
  have hT : (T : Set ℕ)⊆(A : Set ℕ) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x∈T from hx)
    exact hall j (mem_range.mp hj)
  have hcard : T.card=k := by
    unfold T
    rw [card_image_of_injective, card_range]
    intro x y hxy
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hxy)
  have hp : (T:Set ℕ).IsAPOfLength k := by
    refine ⟨a,d,?_,?_⟩
    · change (T:Set ℕ).encard = (k:ℕ∞)
      simp [hcard]
    · ext x
      simp [T]
  have hh := hf _ hT hp
  exact (not_le_of_gt hk) (by exact_mod_cast hh)

def counters (N t : ℕ) (v : ℕ → ℕ) : List Clause :=
  (List.range t).map (fun q => [(countVar 0 (q+1),false)]) ++
  (List.range N).flatMap (fun i => (List.range t).flatMap fun q =>
    [[(countVar (i+1) (q+1),false),(countVar i q,true)],
     [(countVar (i+1) (q+1),false),(pt (v (i+1)),true),(countVar i (q+1),true)]]) ++
  [[(countVar N t,true)]]

def progressionClauses (N k : ℕ) (v : ℕ → ℕ) : List Clause :=
  (List.range N).flatMap fun a => (List.range N).flatMap fun d =>
    if a+1+(k-1)*(d+1)≤N then
      [((List.range k).map fun j => (pt (v (a+1+j*(d+1))),false))]
    else []

def encoding (N k t : ℕ) (v : ℕ → ℕ) (pins : List (ℕ × Bool)) : CNF Var :=
  ⟨(counters N t v ++ progressionClauses N k v ++
    pins.map (fun z => [(pt z.1,z.2)])).toArray⟩

def valuation (A : Finset ℕ) (members : ℕ → Bool) : Var → Bool
  | .inl x => members x
  | .inr (i,q) => decide (q ≤ prefixCard A i)

private theorem counter_sound {N t : ℕ} (A : Finset ℕ) (hA : A⊆Icc 1 N) (ht : t≤A.card)
    (v : ℕ → ℕ) (members : ℕ → Bool)
    (hv : ∀ x∈Icc 1 N, members (v x) = decide (x∈A)) :
    ∀ c∈counters N t v, c.eval (valuation A members)=true := by
  have hstart : prefixCard A 0=0 := by
    have he : A.filter (· ≤ 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hx0⟩ := mem_filter.mp hx
      have := (mem_Icc.mp (hA hx)).1
      omega
    unfold prefixCard
    rw [he]
    rfl
  have hend : prefixCard A N=A.card := by
    simp [prefixCard,filter_eq_self.mpr fun _ h => (mem_Icc.mp (hA h)).2]
  intro c hc
  simp only [counters,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ((⟨q,_,rfl⟩ | ⟨i,hi,q,_,hc | hc⟩) | hc)
  · simp [CNF.Clause.eval,valuation,countVar,hstart]
  · subst c
    have hrec := prefix_step A i
    by_cases h : i+1∈A <;> simp [h] at hrec <;>
      simp [CNF.Clause.eval,valuation,countVar] <;> omega
  · subst c
    have hbit := hv (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hrec := prefix_step A i
    by_cases h : i+1∈A
    · simp [h] at hbit
      simp [CNF.Clause.eval,valuation,countVar,pt,hbit]
    · simp [h] at hrec hbit
      simp [CNF.Clause.eval,valuation,countVar,pt,hbit]
      omega
  · subst c
    simp [CNF.Clause.eval,valuation,countVar,hend,ht]

private theorem progression_sound {N k : ℕ} (hk : 1<k) (A : Finset ℕ)
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (v : ℕ → ℕ) (members : ℕ → Bool)
    (hv : ∀ x∈Icc 1 N, members (v x) = decide (x∈A)) :
    ∀ c∈progressionClauses N k v, c.eval (valuation A members)=true := by
  intro c hc
  simp only [progressionClauses,List.mem_flatMap,List.mem_range] at hc
  obtain ⟨a,ha,d,hd,hc⟩ := hc
  split at hc
  next hlim =>
    simp only [List.mem_singleton] at hc
    subst c
    obtain ⟨j,hj,hmiss⟩ := ap_gap hk hf (a+1) (d+1) (by omega)
    have hspan := Nat.mul_le_mul_right (d+1) (show j≤k-1 by omega)
    have hbit := hv (a+1+j*(d+1)) (mem_Icc.mpr ⟨by omega,by omega⟩)
    apply List.any_eq_true.mpr
    refine ⟨(pt (v (a+1+j*(d+1))),false),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
    simp [valuation,pt,hbit,hmiss]
  next => simp at hc

theorem solution_encodes {N k t : ℕ} (hk : 1<k) (A : Finset ℕ) (hA : A⊆Icc 1 N)
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (ht : t≤A.card)
    (v : ℕ → ℕ) (members : ℕ → Bool)
    (hv : ∀ x∈Icc 1 N, members (v x) = decide (x∈A))
    (pins : List (ℕ × Bool)) (hpins : ∀ z∈pins, members z.1=z.2) :
    (encoding N k t v pins).Sat (valuation A members) := by
  change _ = true
  simp only [CNF.eval,encoding,List.all_toArray,List.all_eq_true,List.mem_append]
  intro c hc
  rcases hc with (hc|hc)|hc
  · exact counter_sound A hA ht v members hv c hc
  · exact progression_sound hk A hf v members hv c hc
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    simp [CNF.Clause.eval,valuation,pt,hpins z hz]

def number : Var → ℕ
  | .inl x => 2*x
  | .inr (i,q) => 2*(Nat.pair i q)+1

private theorem number_injective : Function.Injective number := by
  rintro (x|⟨i,q⟩) (y|⟨j,r⟩) h <;> simp only [number] at h
  · congr 1
    omega
  · omega
  · omega
  · obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair i q=Nat.pair j r by omega)
    rfl

def formula (N k t : ℕ) (v : ℕ → ℕ) (pins : List (ℕ × Bool)) : CNF ℕ :=
  (encoding N k t v pins).relabel number

theorem upper_of_unsat {N k t : ℕ} (hk : 1<k) (A : Finset ℕ) (hA : A⊆Icc 1 N)
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (v : ℕ → ℕ) (members : ℕ → Bool)
    (hv : ∀ x∈Icc 1 N, members (v x) = decide (x∈A))
    (pins : List (ℕ × Bool)) (hpins : ∀ z∈pins, members z.1=z.2)
    (hunsat : (formula N k t v pins).Unsat) : A.card<t := by
  by_contra! ht
  have hs := solution_encodes hk A hA hf ht v members hv pins hpins
  have hu : (encoding N k t v pins).Unsat :=
    (CNF.unsat_relabel_iff fun _ _ h => number_injective h).mp hunsat
  exact Bool.noConfusion ((hu _).symm.trans hs)

theorem maxCard_of_unsat {N k b : ℕ} (hk : 1<k)
    (hu : (formula N k (b+1) id []).Unsat) : Set.IsAPOfLengthFree.maxCard k N ≤ b := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨A,hA,hf,rfl⟩
  have hh := upper_of_unsat hk A hA hf id (fun x => decide (x∈A)) (fun _ _ => rfl) [] (by simp) hu
  omega

theorem checked_upper {N k b : ℕ} (hk : 1<k)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (formula N k (b+1) id [])) :
    Set.IsAPOfLengthFree.maxCard k N ≤ b :=
  maxCard_of_unsat hk (Std.Tactic.BVDecide.LRAT.check_sound proof _ checked)

def reflectPoint (N x : ℕ) := N+1-x

def orbit (N x : ℕ) := min x (reflectPoint N x)

def IsSymmetric (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x∈Icc 1 N, (reflectPoint N x∈A ↔ x∈A)

def half (N : ℕ) (A : Finset ℕ) := A.filter (· ≤ N/2)

def centerCount (N : ℕ) (A : Finset ℕ) : ℕ :=
  if N%2=1 ∧ N/2+1∈A then 1 else 0

theorem card_le_pairs (N : ℕ) (A : Finset ℕ) (ha : A⊆Icc 1 N) (hs : IsSymmetric N A) :
    A.card ≤ 2*(half N A).card + centerCount N A := by
  let B := half N A
  let C : Finset ℕ := if N%2=1 ∧ N/2+1∈A then {N/2+1} else ∅
  have bound : A⊆(B ∪ B.image (reflectPoint N)) ∪ C := by
    intro x hx
    have hxI := ha hx
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp hxI
    by_cases hleft : x≤N/2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hleft⟩))
    by_cases hc : N%2=1 ∧ x=N/2+1
    · apply mem_union_right
      have hcin : N/2+1∈A := hc.2 ▸ hx
      simp [C,hc.1,hcin,hc.2]
    · apply mem_union_left
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨reflectPoint N x,mem_filter.mpr ⟨(hs x hxI).2 hx,?_⟩,?_⟩ <;>
        unfold reflectPoint <;> omega
  have h₁ := card_le_card bound
  have h₂ := card_union_le (B ∪ B.image (reflectPoint N)) C
  have h₃ := card_union_le B (B.image (reflectPoint N))
  have h₄ : (B.image (reflectPoint N)).card ≤ B.card := card_image_le
  have hC : C.card=centerCount N A := by
    by_cases h : N%2=1 ∧ N/2+1∈A <;> simp [C,centerCount,h]
  dsimp only [B] at *
  omega

def grouped (N k s : ℕ) (pins : List (ℕ × Bool)) : CNF Var :=
  ⟨(counters (N/2) s id ++ progressionClauses N k (orbit N) ++
    pins.map (fun z => [(pt z.1,z.2)])).toArray⟩

def groupedFormula (N k s : ℕ) (pins : List (ℕ × Bool)) : CNF ℕ :=
  (grouped N k s pins).relabel number

theorem upper_symmetric {N k s : ℕ} (hk : 1<k) (A : Finset ℕ) (ha : A⊆Icc 1 N)
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (hs : IsSymmetric N A) (pins : List (ℕ × Bool))
    (hpins : ∀ z∈pins, decide (z.1∈A)=z.2) (hu : (groupedFormula N k s pins).Unsat) :
    (half N A).card < s := by
  by_contra! ht
  let B := half N A
  let b : ℕ → Bool := fun x => decide (x∈A)
  have hB : B⊆Icc 1 (N/2) := by
    intro x hx
    obtain ⟨hm,hle⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (ha hm)).1,hle⟩
  have hlow : ∀ x∈Icc 1 (N/2), b (id x) = decide (x∈B) := by
    intro x hx
    simp [b,B,half,(mem_Icc.mp hx).2]
  have hview : ∀ x∈Icc 1 N, b (orbit N x) = decide (x∈A) := by
    intro x hx
    by_cases h : x≤reflectPoint N x
    · simp [b,orbit,min_eq_left h]
    · simp [b,orbit,min_eq_right (le_of_not_ge h),(hs x hx)]
  have hu' : (grouped N k s pins).Unsat :=
    (CNF.unsat_relabel_iff fun _ _ h => number_injective h).mp hu
  have sat : (grouped N k s pins).Sat (valuation B b) := by
    change _ = true
    simp only [CNF.eval,grouped,List.all_toArray,List.all_eq_true,List.mem_append]
    intro c hc
    rcases hc with (hc|hc)|hc
    · exact counter_sound B hB ht id b hlow c hc
    · have h := progression_sound hk A hf (orbit N) b hview c hc
      have hagree : ∀ z∈c, (valuation A b) z.1 = (valuation B b) z.1 := by
        intro z hz
        simp only [progressionClauses,List.mem_flatMap] at hc
        obtain ⟨a,_,d,_,hc⟩ := hc
        split at hc
        · simp only [List.mem_singleton] at hc
          subst c
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
          rfl
        · simp at hc
      obtain ⟨z,hz,htrue⟩ := List.any_eq_true.mp h
      apply List.any_eq_true.mpr
      exact ⟨z,hz,by simpa only [← hagree z hz] using htrue⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
      simp [CNF.Clause.eval,valuation,pt,b,hpins z hz]
  exact Bool.noConfusion ((hu' _).symm.trans sat)

end Erdos142Upper

#print axioms Erdos142Upper.checked_upper
#print axioms Erdos142Upper.upper_symmetric
#print axioms Erdos142Upper.card_le_pairs

namespace Erdos142Upper
open Finset

/-- Deleting an omitted ambient point forces a progression across the resulting gap
whenever the original free set exceeds the preceding extremal number. -/
theorem progression_across_each_hole {N k : ℕ} (hk : 1 < k) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (N+1)) (hf : (A : Set ℕ).IsAPOfLengthFree k)
    (hlarge : Set.IsAPOfLengthFree.maxCard k N < A.card)
    (h : ℕ) (hh : h ∈ Icc 1 (N+1)) (hmiss : h ∉ A) :
    ∃ a d : ℕ, 0 < d ∧ a < h ∧ h ≤ a+(k-1)*d ∧
      ∀ j < k, (if a+j*d < h then a+j*d else a+j*d+1) ∈ A := by
  classical
  let down (x : ℕ) := if x < h then x else x-1
  let up (y : ℕ) := if y < h then y else y+1
  let B := A.image down
  have hh' := mem_Icc.mp hh
  have inv (x : ℕ) (hx : x ∈ A) : up (down x) = x := by
    have hn : x ≠ h := fun he => hmiss (he ▸ hx)
    dsimp [up, down]
    split_ifs <;> omega
  have Bcard : B.card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    simpa only [inv x hx, inv y hy] using congrArg up he
  have Bsub : B ⊆ Icc 1 N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have ha := mem_Icc.mp (hA hx)
    have hn : x ≠ h := fun he => hmiss (he ▸ hx)
    apply mem_Icc.mpr
    dsimp [down]
    split_ifs <;> omega
  have hex : ∃ T : Set ℕ, T ⊆ (B : Set ℕ) ∧ T.IsAPOfLength k := by
    by_contra! hb
    have hB : (B : Set ℕ).IsAPOfLengthFree k := fun T ht hp => (hb T ht hp).elim
    have hcard : B.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
      unfold Set.IsAPOfLengthFree.maxCard
      refine le_csSup ?_ ⟨B, Bsub, hB, rfl⟩
      refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
      rintro _ ⟨S,hS,_,rfl⟩
      exact card_le_card hS
    omega
  obtain ⟨T,hT,a,d,hlen,hset⟩ := hex
  have hin (j : ℕ) (hj : j < k) : a+j*d ∈ B := by
    apply hT
    rw [hset]
    exact ⟨j, by exact_mod_cast hj, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    have hs : T = {a} := by
      rw [hset]
      ext z
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_,_,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    change T.encard = k at hlen
    rw [hs, Set.encard_singleton] at hlen
    have : (1 : ℕ) = k := by exact_mod_cast hlen
    omega
  have lifted (j : ℕ) (hj : j < k) : up (a+j*d) ∈ A := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (hin j hj)
    rw [← he,inv x hx]
    exact hx
  have below : a < h := by
    by_contra! ha
    obtain ⟨j,hj,hnot⟩ := ap_gap hk hf (a+1) d hd
    have hp := lifted j hj
    have hhi : ¬ a+j*d < h := by omega
    simp only [up, if_neg hhi] at hp
    exact hnot (by simpa only [Nat.add_right_comm a (j*d) 1] using hp)
  have above : h ≤ a+(k-1)*d := by
    by_contra! hend
    obtain ⟨j,hj,hnot⟩ := ap_gap hk hf a d hd
    have hj' : j ≤ k-1 := by omega
    have hsmall : a+j*d < h := by
      apply lt_of_le_of_lt _ hend
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d hj') a
    exact hnot (by simpa only [up, if_pos hsmall] using lifted j hj)
  exact ⟨a,d,hd,below,above,lifted⟩

end Erdos142Upper

#print axioms Erdos142Upper.progression_across_each_hole

namespace Erdos142Upper
open Finset

/-- Across each hole there is a nearly arithmetic progression. Exactly one gap is
one unit longer than its other gaps. The preceding extremal number is the only
hypothesis on the size. -/
theorem one_long_gap_at_each_hole {N k : ℕ} (hk : 1 < k) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (N+1)) (hf : (A : Set ℕ).IsAPOfLengthFree k)
    (hlarge : Set.IsAPOfLengthFree.maxCard k N < A.card)
    {h : ℕ} (hh : h ∈ Icc 1 (N+1)) (hmiss : h ∉ A) :
    ∃ a d b : ℕ, 1 ≤ a ∧ 0 < d ∧ 0 < b ∧ b < k ∧ a+(k-1)*d ≤ N ∧
      a+(b-1)*d < h ∧ h ≤ a+b*d ∧
      ∀ j < k, a+j*d+(if j<b then 0 else 1) ∈ A := by
  obtain ⟨a,d,hd,hl,hr,hmem⟩ := progression_across_each_hole hk A hA hf hlarge h hh hmiss
  have crossing : ∃ j : ℕ, h ≤ a+j*d := ⟨k-1, hr⟩
  let b := Nat.find crossing
  have hb : h ≤ a+b*d := Nat.find_spec crossing
  have hb_le : b ≤ k-1 := Nat.find_min' crossing hr
  have hfirst (j : ℕ) (hj : j < b) : a+j*d < h :=
    lt_of_not_ge (Nat.find_min crossing hj)
  have hb_pos : 0 < b := by
    by_contra! hzero
    have : b = 0 := by omega
    simp [this] at hb
    omega
  have ha : a ∈ A := by simpa [hl] using hmem 0 (by omega)
  have hend : a+(k-1)*d+1 ∈ A := by simpa [not_lt.mpr hr] using hmem (k-1) (by omega)
  have hlo := (mem_Icc.mp (hA ha)).1
  have hhi := (mem_Icc.mp (hA hend)).2
  refine ⟨a,d,b,hlo,hd,hb_pos,by omega,by omega,hfirst _ (by omega),hb,?_⟩
  intro j hj
  by_cases hbefore : j < b
  · simpa [hbefore,hfirst j hbefore] using hmem j hj
  · have hafter : h ≤ a+j*d := hb.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right d (Nat.le_of_not_gt hbefore)) a)
    simpa [hbefore,not_lt.mpr hafter] using hmem j hj

end Erdos142Upper

#print axioms Erdos142Upper.one_long_gap_at_each_hole
