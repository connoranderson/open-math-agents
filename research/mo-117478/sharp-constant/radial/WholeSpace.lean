import SobolevWitness

namespace ExteriorWholeSpace
open MeasureTheory OMA.S_mo_117478

lemma admissible_isClosed (s : Set Space) : IsClosed (admissible s) := by
  unfold admissible
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.mul_const _))

theorem exists_least_admissible : ∃ c : ℝ, IsLeast (admissible (Set.univ : Set Space)) c := by
  refine ⟨_, (admissible_isClosed _).isLeast_csInf ?_ ⟨0, fun _ h => h.1⟩⟩
  refine ⟨(sobolevConstant : ℝ)^3, by positivity, fun u hu hc => ?_⟩
  simpa only [Measure.restrict_univ] using compact_bound (hu.of_le (by norm_cast)) hc

/-- A bump equal to one at the origin rules out the zero whole-space constant. -/
theorem admissible_pos {C : ℝ} (hC : C ∈ admissible (Set.univ : Set Space)) : 0 < C := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hs : HasCompactSupport (fun x => (b x)^4) :=
    b.hasCompactSupport.comp_left (g := fun t : ℝ => t^4) (by norm_num)
  have pos : 0 < ∫ x, (b x)^4 :=
    ((b.contDiff (n := ⊤)).continuous.pow 4).integral_pos_of_hasCompactSupport_nonneg_nonzero hs
      (fun x => by positivity) (x := 0) (by simp [h0])
  refine lt_of_le_of_ne hC.1 fun eq => ?_
  have h := hC.2 b b.contDiff b.hasCompactSupport
  simp only [← eq, zero_mul, Measure.restrict_univ] at h
  exact (not_lt_of_ge h) pos

end ExteriorWholeSpace

#print axioms ExteriorWholeSpace.exists_least_admissible
#print axioms ExteriorWholeSpace.admissible_pos
