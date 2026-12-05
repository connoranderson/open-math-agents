import OMAStatements.S_mo_117478

namespace ExteriorRescaling
open MeasureTheory OMA.S_mo_117478

/-- A compact positive density in the half-space handles every negative lower test ratio. -/
theorem negative_test {C r : ℝ} (hC : 0 ≤ C) (hr : r < 0) :
    ∃ f m e : Space → ℝ,
      Integrable f ∧ Integrable m ∧ Integrable e ∧
      0 < den (∫ x in half, m x) (∫ x in half, e x) ∧
      (2*r)*den (∫ x in half, m x) (∫ x in half, e x) < (∫ x in half, f x) ∧
      ∀ n : ℕ, (∫ x in cap n, f x) ≤ C*den (∫ x in cap n, m x) (∫ x in cap n, e x) := by
  classical
  let p : Space := EuclideanSpace.single 0 1
  have po : p∈half := by simp [p,half]
  have op : IsOpen half := by
    apply isOpen_lt (f:=fun _:Space=> (0:ℝ)) continuous_const
    fun_prop
  obtain ⟨ε,hε,inside⟩ := Metric.isOpen_iff.mp op p po
  let S := Metric.closedBall p (ε/2)
  have sub : S⊆half := (Metric.closedBall_subset_ball (by linarith : ε/2<ε)).trans inside
  have meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have fin : volume S ≠ ⊤ := (isCompact_closedBall p (ε/2)).measure_lt_top.ne
  have pos : 0 < volume S := Metric.measure_closedBall_pos volume p (by linarith : 0<ε/2)
  let m : Space→ℝ := S.indicator (fun _=>1)
  have intM : Integrable m := (integrable_indicator_iff meas).mpr (integrableOn_const fin)
  have I : 0 < ∫ x in half, m x := by
    change 0 < ∫ x in half, S.indicator (fun _=> (1:ℝ)) x
    rw [integral_indicator_const _ meas,measureReal_restrict_apply meas,Set.inter_eq_left.mpr sub,
      smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos pos.ne' fin
  have dpos : 0 < den (∫ x in half, m x) (∫ x in half, m x) := by
    unfold den; positivity
  refine ⟨0,m,m,?_,intM,intM,dpos,?_,?_⟩
  · simp
  · simpa using mul_neg_of_neg_of_pos (by linarith : 2*r<0) dpos
  · intro n
    simp only [Pi.zero_apply,integral_zero]
    exact mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3))

end ExteriorRescaling

#print axioms ExteriorRescaling.negative_test
