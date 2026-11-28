import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-!
# Finite bounds for arithmetic-progression-free subsets

The table of Fausto A. C. Cariboni gives r₅(115)=67:
https://oeis.org/A003004/b003004.txt .  A bit-mask witness gives the
unconditional lower bound r₅(116)≥68.  Deleting 116 gives the matching
upper bound from the published entry. This file records that dependency
as an explicit hypothesis of the equality. The earlier event result at 116
was reported by MacChan1203 (board note 173775). The independently found
mask here confirms that value. The four-term witness is from our counting
subagent. The bounds at the other new indices make no assumption about
values beyond the published tables.
-/

namespace Erdos142Finite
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

theorem endpoint_bound (k N : ℕ) : Set.IsAPOfLengthFree.maxCard k (N+1) ≤ Set.IsAPOfLengthFree.maxCard k N + 1 := by
  unfold Set.IsAPOfLengthFree.maxCard at ⊢
  apply csSup_le'
  rintro _ ⟨A,hA,hfree,rfl⟩
  let B := A.erase (N+1)
  have hs : B⊆Icc 1 N := by
    intro x hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    have hh := mem_Icc.mp (hA hm)
    exact mem_Icc.mpr ⟨hh.1,by omega⟩
  have hf : (B:Set ℕ).IsAPOfLengthFree k :=
    fun t ht hap => hfree t (Set.Subset.trans ht (show (B:Set ℕ)⊆(A:Set ℕ) from fun _ h => (mem_erase.mp h).2)) hap
  have bound := card_le_r B hs hf
  by_cases h : N+1∈A
  · have he : B.card+1=A.card := card_erase_add_one h
    exact he ▸ Nat.succ_le_succ bound
  · dsimp only [B] at bound
    rw [erase_eq_of_notMem h] at bound
    exact bound.trans (Nat.le_succ _)

def witness5 : ℕ := 158195649281413828631279292770974686

set_option maxRecDepth 5000 in
theorem lower_5_116 : 68 ≤ Set.IsAPOfLengthFree.maxCard 5 116 := by
  have checks : ∀ d : Fin 117, d.val≠0 → common witness5 d.val 4=0 := by decide
  have hs := certified_free 116 witness5 5 (by decide) checks
  have hcard : (maskSet 116 witness5).card=68 := by decide
  exact hcard ▸ card_le_r (maskSet 116 witness5) (filter_subset _ _) hs

theorem exact_5_116 (published : Set.IsAPOfLengthFree.maxCard 5 115≤67) : Set.IsAPOfLengthFree.maxCard 5 116=68 := by
  have hi : Set.IsAPOfLengthFree.maxCard 5 116 ≤ Set.IsAPOfLengthFree.maxCard 5 115+1 := endpoint_bound 5 115
  have lo := lower_5_116
  omega

def witness4_144 : ℕ := 40311589994825245209700676007752235270194030

set_option maxRecDepth 5000 in
theorem lower_4_144 : 59 ≤ Set.IsAPOfLengthFree.maxCard 4 144 := by
  have checks : ∀ d : Fin 145, d.val≠0 → common witness4_144 d.val 3=0 := by decide
  have hs := certified_free 144 witness4_144 4 (by decide) checks
  have hcard : (maskSet 144 witness4_144).card=59 := by decide
  exact hcard ▸ card_le_r (maskSet 144 witness4_144) (filter_subset _ _) hs

theorem next_4_59 (published : Set.IsAPOfLengthFree.maxCard 4 142 ≤ 58) :
    Set.IsAPOfLengthFree.maxCard 4 143 = 59 ∨
      Set.IsAPOfLengthFree.maxCard 4 144 = 59 := by
  have h₁ : Set.IsAPOfLengthFree.maxCard 4 143 ≤ Set.IsAPOfLengthFree.maxCard 4 142 + 1 :=
    endpoint_bound 4 142
  have h₂ : Set.IsAPOfLengthFree.maxCard 4 144 ≤ Set.IsAPOfLengthFree.maxCard 4 143 + 1 :=
    endpoint_bound 4 143
  have h₃ := lower_4_144
  omega

def witness_5_118 : ℕ := 632781369084264153640320061850790878

set_option maxRecDepth 5000 in
theorem lower_5_118 : 69 ≤ Set.IsAPOfLengthFree.maxCard 5 118 := by
  have checks : ∀ d : Fin 119, d.val≠0 → common witness_5_118 d.val 4=0 := by decide
  have hs := certified_free 118 witness_5_118 5 (by decide) checks
  have hcard : (maskSet 118 witness_5_118).card=69 := by decide
  exact hcard ▸ card_le_r (maskSet 118 witness_5_118) (filter_subset _ _) hs

theorem first_5_69 (published : Set.IsAPOfLengthFree.maxCard 5 116 ≤ 68) :
    Set.IsAPOfLengthFree.maxCard 5 117 = 69 ∨ Set.IsAPOfLengthFree.maxCard 5 118 = 69 := by
  have step117 : Set.IsAPOfLengthFree.maxCard 5 117 ≤ Set.IsAPOfLengthFree.maxCard 5 116 + 1 := endpoint_bound 5 116
  have step118 : Set.IsAPOfLengthFree.maxCard 5 118 ≤ Set.IsAPOfLengthFree.maxCard 5 117 + 1 := endpoint_bound 5 117
  have lo := lower_5_118
  omega

def witness_6_150 : ℕ := 2670332511368934162036917896306106229683895790

set_option maxRecDepth 5000 in
theorem lower_6_150 : 96 ≤ Set.IsAPOfLengthFree.maxCard 6 150 := by
  have checks : ∀ d : Fin 151, d.val≠0 → common witness_6_150 d.val 5=0 := by decide
  have hs := certified_free 150 witness_6_150 6 (by decide) checks
  have hcard : (maskSet 150 witness_6_150).card=96 := by decide
  exact hcard ▸ card_le_r (maskSet 150 witness_6_150) (filter_subset _ _) hs

theorem first_6_96 (published : Set.IsAPOfLengthFree.maxCard 6 147 ≤ 95) :
    Set.IsAPOfLengthFree.maxCard 6 148 = 96 ∨ Set.IsAPOfLengthFree.maxCard 6 149 = 96 ∨ Set.IsAPOfLengthFree.maxCard 6 150 = 96 := by
  have step148 : Set.IsAPOfLengthFree.maxCard 6 148 ≤ Set.IsAPOfLengthFree.maxCard 6 147 + 1 := endpoint_bound 6 147
  have step149 : Set.IsAPOfLengthFree.maxCard 6 149 ≤ Set.IsAPOfLengthFree.maxCard 6 148 + 1 := endpoint_bound 6 148
  have step150 : Set.IsAPOfLengthFree.maxCard 6 150 ≤ Set.IsAPOfLengthFree.maxCard 6 149 + 1 := endpoint_bound 6 149
  have lo := lower_6_150
  omega

def witness4_147 : ℕ := 219788976763960750840486293008625178652052942

set_option maxRecDepth 5000 in
theorem lower_4_147 : 60 ≤ Set.IsAPOfLengthFree.maxCard 4 147 := by
  have checks : ∀ d : Fin 148, d.val≠0 → common witness4_147 d.val 3=0 := by decide
  have hs := certified_free 147 witness4_147 4 (by decide) checks
  have hcard : (maskSet 147 witness4_147).card=60 := by decide
  exact hcard ▸ card_le_r (maskSet 147 witness4_147) (filter_subset _ _) hs


def witness5_121 : ℕ := 5144696414268571926489092026685409146

set_option maxRecDepth 5000 in
theorem lower_5_121 : 70 ≤ Set.IsAPOfLengthFree.maxCard 5 121 := by
  have checks : ∀ d : Fin 122, d.val≠0 → common witness5_121 d.val 4=0 := by decide
  have hs := certified_free 121 witness5_121 5 (by decide) checks
  have hcard : (maskSet 121 witness5_121).card=70 := by decide
  exact hcard ▸ card_le_r (maskSet 121 witness5_121) (filter_subset _ _) hs

end Erdos142Finite

#print axioms Erdos142Finite.lower_5_116
#print axioms Erdos142Finite.exact_5_116

#print axioms Erdos142Finite.lower_4_144
#print axioms Erdos142Finite.next_4_59
#print axioms Erdos142Finite.lower_5_118
#print axioms Erdos142Finite.first_5_69
#print axioms Erdos142Finite.lower_6_150
#print axioms Erdos142Finite.first_6_96

#print axioms Erdos142Finite.lower_4_147
#print axioms Erdos142Finite.lower_5_121
