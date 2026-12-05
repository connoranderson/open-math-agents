import ExteriorOrder

namespace ExteriorSmoothFold
open MeasureTheory OMA.S_mo_117478
open scoped Topology

/-- Replace the normal coordinate by a smooth approximation to its absolute value. -/
noncomputable def fold (e : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => if i=0 then Real.sqrt ((x 0)^2+e) else x i)

lemma coord (e : ℝ) (x : Space) (i : Fin 3) :
    fold e x i = if i=0 then Real.sqrt ((x 0)^2+e) else x i := rfl

theorem fold_contDiff {q : WithTop ℕ∞} {e : ℝ} (he : 0<e) : ContDiff ℝ q (fold e) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [coord]
  by_cases hi : i=0
  · simp only [hi,if_true]
    apply ContDiff.sqrt _ (fun x => ne_of_gt (by positivity))
    exact ((contDiff_piLp_apply (p:=2) (i:=0)).pow 2).add contDiff_const
  · simp only [hi,if_false]
    exact contDiff_piLp_apply (p:=2)

lemma radial {e : ℝ} (he : 0≤e) (x : Space) : ‖x‖ ≤ ‖fold e x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=0
  · simpa [coord,hi,Real.sq_sqrt (by positivity : 0≤(x 0)^2+e)]
  · simp [coord,hi]

private lemma scalar_contraction {e : ℝ} (he : 0≤e) (a b : ℝ) :
    dist (Real.sqrt (a^2+e)) (Real.sqrt (b^2+e))^2 ≤ dist a b^2 := by
  let A := Real.sqrt (a^2+e)
  let B := Real.sqrt (b^2+e)
  have hA : A^2=a^2+e := Real.sq_sqrt (by positivity)
  have hB : B^2=b^2+e := Real.sq_sqrt (by positivity)
  have nn : 0≤A*B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have p : 0≤(A*B)^2-(a*b+e)^2 := by
    calc 0 ≤ e*(a-b)^2 := mul_nonneg he (sq_nonneg _)
      _ = _ := by rw [mul_pow,hA,hB]; ring
  have lower : a*b+e≤A*B := by
    by_contra! h
    have := (sq_lt_sq₀ nn (nn.trans h.le)).mpr h
    linarith
  simp only [Real.dist_eq,sq_abs]
  change (A-B)^2 ≤ (a-b)^2
  nlinarith

theorem fold_lipschitz {e : ℝ} (he : 0≤e) : LipschitzWith 1 (fold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [EuclideanSpace.dist_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=0
  · simpa [coord,hi] using scalar_contraction he (x 0) (y 0)
  · simp [coord,hi]

theorem energy_le {q : WithTop ℕ∞} (hq : 1≤q) {e : ℝ} (he : 0<e)
    (u : Space→ℝ) (hu : ContDiff ℝ q u) (x : Space) :
    ‖fderiv ℝ (u ∘ fold e) x‖ ≤ ‖fderiv ℝ u (fold e x)‖ := by
  have hq' : q≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  rw [fderiv_comp x (hu.differentiable hq' _) ((fold_contDiff (q:=q) he).differentiable hq' _)]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact norm_fderiv_le_of_lipschitz ℝ (fold_lipschitz he.le)

lemma support_subset {f : Space → ℝ} {R e : ℝ} (he : 0≤e)
    (hR : tsupport f ⊆ Metric.closedBall 0 R) :
    Function.support (f ∘ fold e) ⊆ Metric.closedBall 0 R := by
  intro x hx
  have m := hR (subset_tsupport f (show fold e x ∈ Function.support f from hx))
  simpa using (radial he x).trans (by simpa using m : ‖fold e x‖ ≤ R)

theorem compact_fold {f : Space→ℝ} (hc : HasCompactSupport f) {e : ℝ} (he : 0≤e) :
    HasCompactSupport (f ∘ fold e) := by
  obtain ⟨R,hr⟩ := hc.isBounded.subset_closedBall (0 : Space)
  exact (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (support_subset he hr) Metric.isClosed_closedBall)

end ExteriorSmoothFold
#print axioms ExteriorSmoothFold.fold_lipschitz
#print axioms ExteriorSmoothFold.fold_contDiff
#print axioms ExteriorSmoothFold.compact_fold
#print axioms ExteriorSmoothFold.energy_le
