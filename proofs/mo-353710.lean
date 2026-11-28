import OMAStatements.S_mo_353710

namespace OMA.S_mo_353710
open MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (hu : IsUniform μ)

include hu in
private lemma sphere_integrable {f : E d → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h : ∀ᵐ x ∂μ, x ∈ Metric.sphere (0 : E d) 1 := by simpa using hu.1
  have hk := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_sphere (0 : E d) 1)
  simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem h] using hk

private noncomputable def ip4 (v : E d) : ℝ := ∫ x, ⟪v,x⟫_ℝ ^4 ∂μ

include hu

omit [IsProbabilityMeasure μ] in
private lemma ip4_congr {v w : E d} (h : ‖v‖=‖w‖) : ip4 μ v = ip4 μ w := by
  let e := (ℝ ∙ (v-w))ᗮ.reflection
  have he : e v = w := Submodule.reflection_sub h
  have H := (hu.2 e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => ⟪w,x⟫_ℝ ^4)
  change (∫ x, ⟪v,x⟫_ℝ ^4 ∂μ) = _
  simpa only [ip4,← he,e.inner_map_map] using H

omit [IsProbabilityMeasure μ] in
private lemma ip4_eq (u : E d) (hu0 : ‖u‖=1) (v : E d) :
    ip4 μ v = ‖v‖^4 * ip4 μ u := by
  rw [ip4_congr μ hu (v := v) (w := ‖v‖ • u) (by simp [norm_smul,hu0])]
  simp [ip4, real_inner_smul_left,mul_pow,integral_const_mul]

private lemma ip_mixed (u : E d) (hu0 : ‖u‖=1) (v w : E d) :
    3*(∫ x, ⟪v,x⟫_ℝ ^2 * ⟪w,x⟫_ℝ ^2 ∂μ) =
      ip4 μ u * (‖v‖^2*‖w‖^2 + 2*⟪v,w⟫_ℝ ^2) := by
  have he (x : E d) : ⟪v+w,x⟫_ℝ^4+⟪v-w,x⟫_ℝ^4 =
      2*⟪v,x⟫_ℝ^4 + 2*⟪w,x⟫_ℝ^4 + 12*(⟪v,x⟫_ℝ^2*⟪w,x⟫_ℝ^2) := by
    rw [inner_add_left,inner_sub_left]
    ring
  have hh := congrArg (fun f : E d → ℝ => ∫ x, f x ∂μ) (funext he)
  have hV (a : E d) : Integrable (fun x => ⟪a,x⟫_ℝ^4) μ :=
    sphere_integrable μ hu (by fun_prop)
  have hM : Integrable (fun x => ⟪v,x⟫_ℝ^2 * ⟪w,x⟫_ℝ^2) μ :=
    sphere_integrable μ hu (by fun_prop)
  change (∫ x, ⟪v+w,x⟫_ℝ^4+⟪v-w,x⟫_ℝ^4 ∂μ) =
      ∫ x, 2*⟪v,x⟫_ℝ^4 + 2*⟪w,x⟫_ℝ^4 + 12*(⟪v,x⟫_ℝ^2*⟪w,x⟫_ℝ^2) ∂μ at hh
  rw [integral_add (hV _) (hV _),
    integral_add (f := fun x => 2*⟪v,x⟫_ℝ^4+2*⟪w,x⟫_ℝ^4)
      (sphere_integrable μ hu (by fun_prop)) (hM.const_mul 12),
    integral_add ((hV v).const_mul 2) ((hV w).const_mul 2)] at hh
  simp only [integral_const_mul] at hh
  change ip4 μ (v+w) + ip4 μ (v-w) = 2*ip4 μ v + 2*ip4 μ w + _ at hh
  rw [ip4_eq μ hu u hu0 (v+w),ip4_eq μ hu u hu0 (v-w),ip4_eq μ hu u hu0 v,ip4_eq μ hu u hu0 w] at hh
  simp only [show (4:ℕ) = 2*2 by decide,pow_mul,
    norm_add_sq_real,norm_sub_sq_real] at hh
  linear_combination hh / -4

private lemma weighted_sphere (u : E d) (hu0 : ‖u‖=1)
    (b : OrthonormalBasis (Fin d) ℝ (E d)) (a : Fin d → ℝ) :
    3*(∫ x, (∑ i, a i * ⟪b i,x⟫_ℝ^2)^2 ∂μ) =
      ip4 μ u * ((∑ i, a i)^2 + 2*∑ i, (a i)^2) := by
  classical
  let p (i : Fin d) (x : E d) := ⟪b i,x⟫_ℝ^2
  have he (x : E d) : (∑ i, a i * ⟪b i,x⟫_ℝ^2)^2 =
      ∑ i, ∑ j, (a i*a j)*(p i x * p j x) := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum,p]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (i j : Fin d) : Integrable (fun x => (a i*a j)*(p i x * p j x)) μ := by
    apply sphere_integrable μ hu
    dsimp [p]; fun_prop
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),integral_const_mul]
  have hx (i j : Fin d) :
      3*(∫ x, p i x * p j x ∂μ) = ip4 μ u * (1+2*(if i=j then 1 else 0)) := by
    simpa [p,b.orthonormal.norm_eq_one,orthonormal_iff_ite.mp b.orthonormal,apply_ite] using
      ip_mixed μ hu u hu0 (b i) (b j)
  simp_rw [Finset.mul_sum]
  simp_rw [show ∀ i j : Fin d,
    3*((a i*a j)*(∫ x, p i x*p j x ∂μ)) =
      (a i*a j)*(ip4 μ u*(1+2*(if i=j then 1 else 0))) by
      intro i j; rw [←hx]; ring]
  simp_rw [mul_add,mul_one,mul_ite,mul_zero,Finset.sum_add_distrib]
  simp [sq,Finset.mul_sum,Finset.sum_mul]
  ring_nf
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma weighted_normalized (hd : 0<d) (b : OrthonormalBasis (Fin d) ℝ (E d))
    (a : Fin d → ℝ) :
    (d:ℝ)*((d:ℝ)+2)*(∫ x, (∑ i, a i * ⟪b i,x⟫_ℝ^2)^2 ∂μ) =
      (∑ i, a i)^2 + 2*∑ i, (a i)^2 := by
  let u := b ⟨0,hd⟩
  have hnu : ‖u‖=1 := b.orthonormal.norm_eq_one _
  have hm := weighted_sphere μ hu u hnu b (fun _ => 1)
  have hunit : (∫ x, (∑ i, (1:ℝ)*⟪b i,x⟫_ℝ^2)^2 ∂μ) = 1 := by
    calc
      _ = ∫ _ : E d, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hu.1] with x hx
        simp [b.sum_sq_inner_right,hx]
      _ = _ := by simp
  rw [hunit] at hm
  simp at hm
  have HH := weighted_sphere μ hu u hnu b a
  linear_combination ((d:ℝ)*((d:ℝ)+2)/3)*HH -
    ((∑ i, a i)^2+2*∑ i, (a i)^2)/3*hm

end OMA.S_mo_353710

namespace OMA.S_mo_353710

open MeasureTheory
open scoped InnerProductSpace

private lemma q_eigenbasis {d : ℕ} (C : Mat d) (hc : C.IsHermitian) (x : E d) :
    q C x = ∑ i, hc.eigenvalues i * ⟪hc.eigenvectorBasis i,x⟫_ℝ ^ 2 := by
  rw [q, ← hc.eigenvectorBasis.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  have he : C.toEuclideanLin (hc.eigenvectorBasis i) =
      hc.eigenvalues i • hc.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact hc.mulVec_eigenvectorBasis i
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hc) (hc.eigenvectorBasis i) x,
    he,real_inner_smul_left,real_inner_comm x]
  ring

private lemma trace_square_eigenbasis {d : ℕ} (C : Mat d) (hc : C.IsHermitian) :
    (C*C).trace = ∑ i, (hc.eigenvalues i)^2 := by
  let U := Unitary.conjStarAlgAut ℝ _ hc.eigenvectorUnitary
  let D : Mat d := Matrix.diagonal (RCLike.ofReal ∘ hc.eigenvalues)
  have hd : C = U D := hc.spectral_theorem
  conv_lhs => rw [hd, ← map_mul]
  change (Unitary.conjStarAlgAut ℝ _ hc.eigenvectorUnitary (D*D)).trace = _
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, pow_two]

lemma matrix_moment_of_weighted {d : ℕ} (μ : Measure (E d))
    (hw : ∀ (b : OrthonormalBasis (Fin d) ℝ (E d)) (a : Fin d → ℝ),
      (d:ℝ)*((d:ℝ)+2)*(∫ x, (∑ i, a i * ⟪b i,x⟫_ℝ ^ 2)^2 ∂μ) =
        (∑ i, a i)^2 + 2*(∑ i, (a i)^2))
    (C : Mat d) (hc : C.IsHermitian) :
    (d:ℝ)*((d:ℝ)+2)*(∫ x, (q C x)^2 ∂μ) = C.trace^2 + 2*(C*C).trace := by
  rw [hc.trace_eq_sum_eigenvalues, trace_square_eigenbasis C hc]
  simp only [q_eigenbasis C hc]
  exact hw hc.eigenvectorBasis hc.eigenvalues

end OMA.S_mo_353710

namespace OMA.S_mo_353710

open MeasureTheory Metric
open scoped RealInnerProductSpace

variable {d : ℕ}

private theorem q_nonneg {A : Mat d} (hA : A.PosSemidef) (x : E d) : 0 ≤ q A x := by
  rw [q,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  change 0 ≤ star x.ofLp ⬝ᵥ A.mulVec x.ofLp
  exact hA.dotProduct_mulVec_nonneg _

private theorem q_cont (A : Mat d) : Continuous (q A) := by
  exact continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional

private theorem q_le_op (A : Mat d) {x : E d} (hx : ‖x‖=1) : q A x ≤ op A := by
  have hu := (Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d) A).le_opNorm x
  calc
    q A x ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := real_inner_le_norm _ _
    _ ≤ op A := by
      change ‖x‖ * ‖((Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) A : E d →ₗ[ℝ] E d)) x‖ ≤ op A
      simpa [op,hx] using hu

private theorem bound_integral (μ : Measure (E d)) [IsProbabilityMeasure μ] (hu : IsUniform μ)
    (A B : Mat d) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∫ x, (q (A-B) x)^2 ∂μ) ≤ (Real.sqrt (op A)+Real.sqrt (op B))^2*squared μ A B := by
  have hcont : Continuous (fun x => (Real.sqrt (q A x)-Real.sqrt (q B x))^2) :=
    (((q_cont A).sqrt).sub (q_cont B).sqrt).pow 2
  unfold squared
  rw [← integral_const_mul]
  refine integral_mono_ae (sphere_integrable μ hu ((q_cont _).pow 2))
    (sphere_integrable μ hu (continuous_const.mul hcont)) ?_
  filter_upwards [hu.1] with x hx
  have hsub : q (A-B) x = q A x - q B x := by simp [q,inner_sub_right]
  have ha := Real.sq_sqrt (q_nonneg hA x)
  have hb := Real.sq_sqrt (q_nonneg hB x)
  have he : q (A-B) x = (Real.sqrt (q A x)+Real.sqrt (q B x))*(Real.sqrt (q A x)-Real.sqrt (q B x)) := by
    rw [hsub]; nlinarith
  rw [he,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add (Real.sqrt_le_sqrt (q_le_op A hx)) (Real.sqrt_le_sqrt (q_le_op B hx))) 2

private theorem scalar_squared (μ : Measure (E d)) [IsProbabilityMeasure μ] (hu : IsUniform μ)
    (a b : ℝ) : squared μ (a • (1:Mat d)) (b • (1:Mat d)) = (Real.sqrt a-Real.sqrt b)^2 := by
  have hh (c : ℝ) (x : E d) (hx : ‖x‖=1) : q (c • (1:Mat d)) x = c := by
    simp [q,real_inner_smul_right,hx]
  unfold squared
  calc
    _ = ∫ _ : E d, (Real.sqrt a-Real.sqrt b)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu.1] with x hx
      rw [hh a x hx,hh b x hx]
    _ = _ := by simp

private theorem zero_of_trace_sq {C : Mat d} (hc : C.IsHermitian)
    (h : C.trace^2 + 2*(C*C).trace ≤ 0) : C = 0 := by
  have hsym (i j : Fin d) : C j i = C i j := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun D : Mat d => D i j) hc.eq
  have ht : (C*C).trace = ∑ i, ∑ j, (C i j)^2 := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym i j,pow_two]
  rw [ht] at h
  ext i j
  have hn (k : Fin d) : 0 ≤ ∑ l, (C k l)^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have h1 := Finset.single_le_sum (f:=fun l => (C i l)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f:=fun k => ∑ l, (C k l)^2) (fun k _ => hn k) (Finset.mem_univ i)
  change C i j = 0
  nlinarith [sq_nonneg C.trace]

end OMA.S_mo_353710

open OMA.S_mo_353710 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_353710.main := by
  intro d hd μ _ hu
  have hb (A B : Mat d) (hA : A.PosSemidef) (hB : B.PosSemidef) :
      (A-B).trace^2 + 2*((A-B)*(A-B)).trace ≤
        (d:ℝ)*((d:ℝ)+2)*(Real.sqrt (op A)+Real.sqrt (op B))^2*squared μ A B := by
    rw [← matrix_moment_of_weighted μ (weighted_normalized μ hu hd) (A-B) (hA.isHermitian.sub hB.isHermitian),mul_assoc _ ((Real.sqrt (op A)+Real.sqrt (op B))^2)]
    exact mul_le_mul_of_nonneg_left (bound_integral μ hu A B hA hB) (by positivity)
  refine ⟨hb,?_,fun a b _ _ => scalar_squared μ hu a b⟩
  intro A B hA hB
  constructor
  · intro h
    have hh := hb A B hA hB
    rw [h,mul_zero] at hh
    exact sub_eq_zero.mp (zero_of_trace_sq (hA.isHermitian.sub hB.isHermitian) hh)
  · rintro rfl
    simp [squared]
