import SobolevWitness
import ExteriorOrder

namespace ExteriorWholeSpace
open OMA.S_mo_117478 ExteriorOrder MeasureTheory

lemma admissibleAt_isClosed (q : WithTop ℕ∞) (s : Set Space) : IsClosed (admissibleAt q s) := by
  unfold admissibleAt
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.mul_const _))

theorem exists_least_admissibleAt {q : WithTop ℕ∞} (hq : 1 ≤ q) :
    ∃ c : ℝ, IsLeast (admissibleAt q (Set.univ : Set Space)) c := by
  refine ⟨_, (admissibleAt_isClosed _ _).isLeast_csInf ?_ ⟨0, fun _ h => h.1⟩⟩
  refine ⟨(sobolevConstant : ℝ)^3, by positivity, fun u hu hc => ?_⟩
  simpa only [Measure.restrict_univ] using compact_bound (hu.of_le hq) hc

end ExteriorWholeSpace
#print axioms ExteriorWholeSpace.exists_least_admissibleAt
