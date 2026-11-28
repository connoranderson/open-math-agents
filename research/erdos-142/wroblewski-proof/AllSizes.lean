import EventBoundCore
import Finite
import TailRows

namespace Erdos142Nroot

/-- Wróblewski's bound in diameter form, for every positive cardinality. -/
theorem wroblewski_all (n : ℕ) (hn : 0<n) : RootBound n := by
  by_cases small : n≤7000000
  · obtain ⟨L,hc,hw⟩ := through_seven_million n hn small
    exact rootBound_of_roth hn hc hw
  · exact sphere_tail n (by omega)

/-- Wróblewski's conjecture in its original interval convention. -/
theorem wroblewski (n : ℕ) (hn : 0<n) :
    ∃ A : Finset ℕ, A.card=n ∧ (∀ x∈A, 1≤x ∧ x^2≤n^3) ∧ ThreeAPFree (A : Set ℕ) :=
  (wroblewski_all n hn).one_based

/-- A uniform lower bound on the three-term progression-free extremal function. -/
theorem uniform_roth (N n : ℕ) (hn : n^3≤N^2) : n≤rothNumberNat N := by
  by_cases hz : n=0
  · simp [hz]
  · exact (wroblewski_all n (by omega)).in_interval hn

/-- The same explicit all-scale bound for the exact extremal function in Erdős 142. -/
theorem uniform_erdos142 (k N n : ℕ) (hk : 3≤k) (hn : n^3≤N^2) :
    n≤Set.IsAPOfLengthFree.maxCard k N := by
  by_cases hz : n=0
  · simp [hz]
  · exact (wroblewski_all n (by omega)).event_lower hk hn

end Erdos142Nroot

#print axioms Erdos142Nroot.wroblewski
#print axioms Erdos142Nroot.uniform_roth
#print axioms Erdos142Nroot.uniform_erdos142
