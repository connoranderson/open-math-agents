import CertifiedUpper
import Chunked

/-!
# Four-term progression-free sets near 143

The finite bit-mask test follows the earlier `Erdos142Finite` development in
`../finite-progression-free-bounds.lean`. A set bit at index j selects j.
-/
namespace Erdos142Four
open Finset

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

private lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hs : S⊆Icc 1 N)
    (hf : (S:Set ℕ).IsAPOfLengthFree k) : S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,hs,hf,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨A,hA,_,rfl⟩
  exact card_le_card hA


def reflected56mask : ℕ := 20589635853257866097945905363006826991563886

set_option maxRecDepth 5000 in
theorem reflected56_exists : ∃ S : Finset ℕ, S ⊆ Icc 1 143 ∧ S.card = 56 ∧
    (S : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ x ∈ S, 144-x ∈ S := by
  have hc : ∀ d : Fin 144, d.val≠0 → common reflected56mask d.val 3=0 := by decide
  refine ⟨maskSet 143 reflected56mask, filter_subset _ _, by decide,
    certified_free 143 reflected56mask 4 (by decide) hc, ?_⟩
  have h : ∀ x : Fin 144, x.val ∈ maskSet 143 reflected56mask →
      144-x.val ∈ maskSet 143 reflected56mask := by decide
  intro a ha
  have hal := (mem_Icc.mp (mem_filter.mp ha).1).2
  exact h ⟨a, by omega⟩ ha

def witness4_147 : ℕ := 219788976763960750840486293008625178652052942

set_option maxRecDepth 5000 in
theorem lower_4_147 : 60 ≤ Set.IsAPOfLengthFree.maxCard 4 147 := by
  have checks : ∀ d : Fin 148, d.val≠0 → common witness4_147 d.val 3=0 := by decide
  have hs := certified_free 147 witness4_147 4 (by decide) checks
  have hcard : (maskSet 147 witness4_147).card=60 := by decide
  exact hcard ▸ card_le_r (maskSet 147 witness4_147) (filter_subset _ _) hs


set_option maxRecDepth 5000 in
theorem lower_4_151 : 61 ≤ Set.IsAPOfLengthFree.maxCard 4 151 := by
  let M : ℕ := 4143796564578152190177593670003084805152360242
  have hc : ∀ d : Fin 152, d.val ≠ 0 → common M d.val 3 = 0 := by decide
  have hh : (maskSet 151 M).card = 61 := by decide
  exact hh ▸ card_le_r (maskSet 151 M) (filter_subset _ _) (certified_free 151 M 4 (by decide) hc)


set_option maxRecDepth 5000 in
theorem lower_4_144 : 59 ≤ Set.IsAPOfLengthFree.maxCard 4 144 := by
  let M : ℕ := 40311589994825245209700676007752235270194030
  have hc : ∀ d : Fin 145, d.val ≠ 0 → common M d.val 3 = 0 := by decide
  have hh : (maskSet 144 M).card = 59 := by decide
  exact hh ▸ card_le_r (maskSet 144 M) (filter_subset _ _) (certified_free 144 M 4 (by decide) hc)

private theorem witness_at (N M s : ℕ) (center : Bool)
    (hcard : (maskSet N M).card = s)
    (hfree : ∀ d : Fin (N+1), d.val ≠ 0 → common M d.val 3 = 0)
    (href : ∀ x : Fin (N+1), x.val ∈ maskSet N M → N+1-x.val ∈ maskSet N M)
    (hc : decide (N/2+1 ∈ maskSet N M) = center) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      Erdos142Upper.IsSymmetric N A ∧ A.card = s ∧ decide (N/2+1 ∈ A) = center := by
  refine ⟨maskSet N M,filter_subset _ _,certified_free N M 4 (by decide) hfree,?_,hcard,hc⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  change N+1-x ∈ maskSet N M ↔ x ∈ maskSet N M
  constructor
  · intro hm
    have h := href ⟨N+1-x,by omega⟩ hm
    simpa only [show N+1-(N+1-x)=x by omega] using h
  · exact href ⟨x,by omega⟩

set_option maxRecDepth 5000 in
theorem witness_139_55 : ∃ A : Finset ℕ, A ⊆ Icc 1 139 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    Erdos142Upper.IsSymmetric 139 A ∧ A.card = 55 ∧ decide (70 ∈ A) = true := by
  exact witness_at 139 1293193628080418590751344911308062137729902 55 true (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem witness_139_56 : ∃ A : Finset ℕ, A ⊆ Icc 1 139 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    Erdos142Upper.IsSymmetric 139 A ∧ A.card = 56 ∧ decide (70 ∈ A) = false := by
  exact witness_at 139 1286816324255666460159489499477139757937774 56 false (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem witness_141_55 : ∃ A : Finset ℕ, A ⊆ Icc 1 141 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    Erdos142Upper.IsSymmetric 141 A ∧ A.card = 55 ∧ decide (71 ∈ A) = true := by
  exact witness_at 141 3987127252269941278199557709685554352509402 55 true (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem witness_141_56 : ∃ A : Finset ℕ, A ⊆ Icc 1 141 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    Erdos142Upper.IsSymmetric 141 A ∧ A.card = 56 ∧ decide (71 ∈ A) = false := by
  exact witness_at 141 4416985266140067085941149342444338352559782 56 false (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem witness_143_55 : ∃ A : Finset ℕ, A ⊆ Icc 1 143 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    Erdos142Upper.IsSymmetric 143 A ∧ A.card = 55 ∧ decide (72 ∈ A) = true := by
  exact witness_at 143 20668007532096085688661836487820991433999726 55 true (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem witness_142_56 : ∃ A : Finset ℕ, A ⊆ Icc 1 142 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
    Erdos142Upper.IsSymmetric 142 A ∧ A.card = 56 ∧ decide (72 ∈ A) = true := by
  exact witness_at 142 7292270733500710968225320166593972688416202 56 true (by decide) (by decide) (by decide) (by decide)

end Erdos142Four

namespace Erdos142Upper

open Finset
open Std.Tactic.BVDecide

theorem reflection_bound_143_of_unsat
    (hin : (groupedFormula 143 4 28 [(72, true)]).Unsat)
    (hout : (groupedFormula 143 4 29 [(72, false)]).Unsat)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 143) (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    (hs : IsSymmetric 143 A) : A.card ≤ 56 := by
  have hcard := card_le_pairs 143 A ha hs
  by_cases hc : 72 ∈ A
  · have hhalf := upper_symmetric (N := 143) (k := 4) (s := 28) (by decide) A ha hf hs
        [(72, true)] (by simpa using hc) hin
    have hcenter : centerCount 143 A = 1 := by simpa [centerCount] using hc
    omega
  · have hhalf := upper_symmetric (N := 143) (k := 4) (s := 29) (by decide) A ha hf hs
        [(72, false)] (by simpa using hc) hout
    have hcenter : centerCount 143 A = 0 := by simpa [centerCount] using hc
    omega

theorem checked_reflection_bound_143
    (centerIn centerOut : Array LRAT.IntAction)
    (hin : LRAT.check centerIn (groupedFormula 143 4 28 [(72, true)]))
    (hout : LRAT.check centerOut (groupedFormula 143 4 29 [(72, false)]))
    (A : Finset ℕ) (ha : A ⊆ Icc 1 143) (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    (hs : IsSymmetric 143 A) : A.card ≤ 56 :=
  reflection_bound_143_of_unsat (LRAT.check_sound centerIn _ hin)
    (LRAT.check_sound centerOut _ hout) A ha hf hs

end Erdos142Upper

namespace Erdos142Upper

open Finset Std.Tactic.BVDecide

theorem exact_reflection_143_of_unsat
    (hin : (groupedFormula 143 4 28 [(72, true)]).Unsat)
    (hout : (groupedFormula 143 4 29 [(72, false)]).Unsat) :
    IsGreatest {s : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 143 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      IsSymmetric 143 A ∧ A.card = s} 56 := by
  obtain ⟨A,ha,hc,hf,hs⟩ := Erdos142Four.reflected56_exists
  refine ⟨⟨A,ha,hf,?_,hc⟩,?_⟩
  · intro x hx
    obtain ⟨_,hxm⟩ := mem_Icc.mp hx
    change 144-x ∈ A ↔ x ∈ A
    refine ⟨fun hm => ?_, hs x⟩
    have h := hs (144-x) hm
    rwa [show 144-(144-x)=x by omega] at h
  · rintro s ⟨B,hB,hfree,hsym,rfl⟩
    exact reflection_bound_143_of_unsat hin hout B hB hfree hsym

theorem exact_reflection_143_of_checks
    (centerIn centerOut : Array LRAT.IntAction)
    (hin : LRAT.check centerIn (groupedFormula 143 4 28 [(72, true)]))
    (hout : LRAT.check centerOut (groupedFormula 143 4 29 [(72, false)])) :
    IsGreatest {s : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 143 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      IsSymmetric 143 A ∧ A.card = s} 56 :=
  exact_reflection_143_of_unsat (LRAT.check_sound centerIn _ hin) (LRAT.check_sound centerOut _ hout)

end Erdos142Upper

#print axioms Erdos142Upper.exact_reflection_143_of_checks

namespace Erdos142Upper

open Finset Std.Tactic.BVDecide Erdos142Chunk

theorem exact_reflection_143_of_chunk_checks (centerIn centerOut : List (Array LRAT.IntAction))
    (hin : accepted (centerIn.foldl push (.more (LRAT.Internal.CNF.convertLRAT
      (groupedFormula 143 4 28 [(72, true)])))))
    (hout : accepted (centerOut.foldl push (.more (LRAT.Internal.CNF.convertLRAT
      (groupedFormula 143 4 29 [(72, false)]))))) :
    IsGreatest {s : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 143 ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      IsSymmetric 143 A ∧ A.card = s} 56 :=
  exact_reflection_143_of_unsat (chunks_sound _ _ hin) (chunks_sound _ _ hout)

end Erdos142Upper
#print axioms Erdos142Upper.exact_reflection_143_of_chunk_checks

namespace Erdos142Upper
open Finset

/-- The number of selected points whose reflected partner is absent. -/
def unpaired (N : ℕ) (A : Finset ℕ) := A.filter fun x => reflectPoint N x ∉ A

theorem unpaired_143_of_unsat
    (hin : (groupedFormula 143 4 28 [(72, true)]).Unsat)
    (hout : (groupedFormula 143 4 29 [(72, false)]).Unsat)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 143) (hf : (A : Set ℕ).IsAPOfLengthFree 4) :
    A.card + (if 72 ∈ A then 1 else 0) ≤ (unpaired 143 A).card + 56 := by
  let B := A.filter fun x => reflectPoint 143 x ∈ A
  have hB : B ⊆ A := filter_subset _ _
  have hbnd : B ⊆ Icc 1 143 := hB.trans ha
  have hfree : (B : Set ℕ).IsAPOfLengthFree 4 :=
    fun t ht hap => hf t (Set.Subset.trans ht (show (B : Set ℕ) ⊆ A from hB)) hap
  have symmB : IsSymmetric 143 B := by
    intro x hx
    have hxle := (mem_Icc.mp hx).2
    have hinvol : reflectPoint 143 (reflectPoint 143 x) = x := by unfold reflectPoint; omega
    simp [B,hinvol,and_comm]
  have hsum : B.card + (unpaired 143 A).card = A.card := by
    simpa [B,unpaired] using card_filter_add_card_filter_not (s := A) (p := fun x => reflectPoint 143 x ∈ A)
  by_cases hc : 72 ∈ A
  · have hbcenter : 72 ∈ B := by exact mem_filter.mpr ⟨hc, (show reflectPoint 143 72 ∈ A from hc)⟩
    have hhalf := upper_symmetric (N := 143) (k := 4) (s := 28) (by decide) B hbnd hfree symmB
        [(72, true)] (by simpa using hbcenter) hin
    have hcard := card_le_pairs 143 B hbnd symmB
    have hcenter : centerCount 143 B = 1 := by simpa [centerCount] using hbcenter
    simp only [if_pos hc]
    omega
  · have hb := reflection_bound_143_of_unsat hin hout B hbnd hfree symmB
    simp only [if_neg hc]
    omega

end Erdos142Upper
#print axioms Erdos142Upper.unpaired_143_of_unsat

namespace Erdos142Upper
open Finset

private lemma image_translate_free {k : ℕ} (hk : 0 < k) (A : Finset ℕ)
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (u v : ℕ) (hv : ∀ x ∈ A, v ≤ x+u) :
    ((A.image (fun x => x+u-v) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  let B := A.image (fun x => x+u-v)
  let back := fun y : ℕ => y+v-u
  have eqn (y : ℕ) (hy : y ∈ B) : back y + u = y + v ∧ back y ∈ A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h := hv x hx
    have hback : back (x+u-v) = x := by dsimp [back]; omega
    rw [hback]
    exact ⟨by omega,hx⟩
  intro T hs hT
  obtain ⟨a,d,hcard,hrepr⟩ := hT
  have ha : a ∈ B := by
    apply hs
    rw [hrepr]
    exact ⟨0, by exact_mod_cast hk, by simp⟩
  have hshift (j : ℕ) (hj : (j : ℕ∞) < k) : back (a+j*d) = back a + j*d := by
    have hm : a+j*d ∈ B := by apply hs; rw [hrepr]; exact ⟨j,hj,by simp⟩
    have he := (eqn _ hm).1
    have he' := (eqn _ ha).1
    omega
  have hinj : Set.InjOn back T := by
    intro x hx y hy heq
    have h₁ := (eqn _ (hs hx)).1
    have h₂ := (eqn _ (hs hy)).1
    omega
  apply hf (back '' T) (by rintro z ⟨y,hy,rfl⟩; exact (eqn _ (hs hy)).2)
  refine ⟨back a,d,?_,?_⟩
  · change (back '' T).encard = (k : ℕ∞)
    exact hinj.encard_image.trans hcard
  · rw [hrepr]
    ext z
    constructor
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
      exact ⟨j,hj,by simpa using (hshift j hj).symm⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨a+j*d,⟨j,hj,by simp⟩,by simpa using hshift j hj⟩

/-- A four-term-progression-free set in [1,143] reflected about any integral
center can be translated to the canonical center 72. -/
theorem any_integral_center_bound_143
    (hin : (groupedFormula 143 4 28 [(72, true)]).Unsat)
    (hout : (groupedFormula 143 4 29 [(72, false)]).Unsat)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 143) (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    (c : ℕ) (hs : ∀ x ∈ A, ∃ y ∈ A, x+y=2*c) :
    A.card + (if c ∈ A then 1 else 0) ≤ 56 := by
  let tr := fun x : ℕ => x+72-c
  let B := A.image tr
  have align (x : ℕ) (hx : x ∈ A) : tr x + c = x+72 ∧ tr x ∈ Icc 1 143 := by
    obtain ⟨y,hy,he⟩ := hs x hx
    have hxI := mem_Icc.mp (ha hx)
    have hyI := mem_Icc.mp (ha hy)
    dsimp [tr]
    rw [mem_Icc]
    omega
  have hb : B ⊆ Icc 1 143 := by rintro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact (align x hx).2
  have hbcard : B.card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have h₁ := (align x hx).1
    have h₂ := (align y hy).1
    omega
  have hfree : (B : Set ℕ).IsAPOfLengthFree 4 :=
    image_translate_free (by decide) A hf 72 c (by intro x hx; have h := (align x hx).1; omega)
  have partner (z : ℕ) (hz : z ∈ B) : reflectPoint 143 z ∈ B := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := hs x hx
    have h₁ := (align x hx).1
    have h₂ := (align y hy).1
    exact mem_image.mpr ⟨y,hy,by unfold reflectPoint; omega⟩
  have hun : unpaired 143 B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_filter.mp hx).2 (partner x (mem_filter.mp hx).1)
  have hcenter : 72 ∈ B ↔ c ∈ A := by
    constructor
    · intro hc
      obtain ⟨x,hx,hxv⟩ := mem_image.mp hc
      have he := (align x hx).1
      rwa [show c=x by omega]
    · intro hc
      exact mem_image.mpr ⟨c,hc,by dsimp [tr]; omega⟩
  have h := unpaired_143_of_unsat hin hout B hb hfree
  simpa [hun,hbcard,hcenter] using h

end Erdos142Upper
#print axioms Erdos142Upper.any_integral_center_bound_143


namespace Erdos142Upper
open Finset

theorem odd_interval_bound {N : ℕ} (ho : Odd N) (hl : N ≤ 143)
    (hin : (groupedFormula 143 4 28 [(72, true)]).Unsat)
    (hout : (groupedFormula 143 4 29 [(72, false)]).Unsat)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 N) (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    (hs : IsSymmetric N A) : A.card + (if N/2+1 ∈ A then 1 else 0) ≤ 56 := by
  obtain ⟨j,hj⟩ := ho
  have hA : A ⊆ Icc 1 143 := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (ha hx)).1,(mem_Icc.mp (ha hx)).2.trans hl⟩
  apply any_integral_center_bound_143 hin hout A hA hf (N/2+1)
  intro x hx
  refine ⟨reflectPoint N x,(hs x (ha hx)).2 hx,?_⟩
  have hxle := (mem_Icc.mp (ha hx)).2
  unfold reflectPoint
  omega

end Erdos142Upper

#print axioms Erdos142Four.lower_4_144
#print axioms Erdos142Four.lower_4_147
#print axioms Erdos142Four.lower_4_151
#print axioms Erdos142Four.witness_139_55
#print axioms Erdos142Four.witness_139_56
#print axioms Erdos142Upper.odd_interval_bound
