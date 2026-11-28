import OMAStatements.S_mo_332533

/-!
For each fixed positive constraint, the choice u(t)=1+c+cos t, v(t)=a sin t allows the energy to be prescribed arbitrarily by adjusting c. Both functions are smooth and periodic. We verify their weak derivatives by integration by parts.
-/

namespace OMA.S_mo_332533
open Set MeasureTheory Real

private lemma smooth_sobolev {n : ℕ} (f : Space n → ℝ) (df : Space n → Space n)
    (hf : ContDiff ℝ ⊤ f) (hdf : ∀ i x, fderiv ℝ f x (Pi.single i 1) = df x i) :
    sobolev f df := by
  have hl (g : Space n → ℝ) (hg : Continuous g) : locallyL2 g :=
    ⟨hg.aestronglyMeasurable, (hg.pow 2).locallyIntegrable⟩
  refine ⟨hl f hf.continuous, fun i => ?_⟩
  let e : Space n := Pi.single i 1
  have hcont (g : Space n → ℝ) (hg : ContDiff ℝ ⊤ g) :
      Continuous (fun x => fderiv ℝ g x e) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have he (x : Space n) : fderiv ℝ f x e = df x i := hdf i x
  constructor
  · simp_rw [← he]
    exact hl _ (hcont _ hf)
  · intro φ hφ hcompact
    simp_rw [← he]
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact ((hcont _ hf).mul hφ.continuous).integrable_of_hasCompactSupport hcompact.mul_left
    · exact (hf.continuous.mul (hcont _ hφ)).integrable_of_hasCompactSupport
        (hcompact.fderiv_apply ℝ e).mul_left
    · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcompact.mul_left
    · exact fun x _ => hf.differentiable (by simp) x
    · exact fun x _ => hφ.differentiable (by simp) x

private noncomputable def profile (c : ℝ) (x : Space 0) : ℝ := 1+c+cos (x 0)
private noncomputable def velocity (a : ℝ) (x : Space 0) : ℝ := a*sin (x 0)
private noncomputable def dprofile (x : Space 0) (_ : Fin 1) : ℝ := -sin (x 0)
private noncomputable def dvelocity (a : ℝ) (x : Space 0) (_ : Fin 1) : ℝ := a*cos (x 0)

private lemma profile_regular (c : ℝ) : sobolev (profile c) dprofile := by
  apply smooth_sobolev
  · unfold profile
    fun_prop
  · intro i x
    have h := ((hasFDerivAt_apply 0 x).cos).const_add (1+c)
    rw [show fderiv ℝ (profile c) x = _ from h.fderiv]
    have hi : i=0 := by apply Fin.ext; have := i.isLt; omega
    subst i
    simp [dprofile]

private lemma velocity_regular (a : ℝ) : sobolev (velocity a) (dvelocity a) := by
  apply smooth_sobolev
  · unfold velocity
    fun_prop
  · intro i x
    have h := ((hasFDerivAt_apply 0 x).sin).const_mul a
    rw [show fderiv ℝ (velocity a) x = _ from h.fderiv]
    have hi : i=0 := by apply Fin.ext; have := i.isLt; omega
    subst i
    simp [dvelocity]

private lemma box_one (f : ℝ → ℝ) :
    (∫ x in Icc (0:Space 0) (fun _ => 2*π), f (x 0)) = ∫ t in (0:ℝ)..2*π, f t := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hset : Icc (0:Space 0) (fun _ => 2*π) = e ⁻¹' Icc (0:ℝ) (2*π) := by
    ext x
    change ( (∀ i, 0≤x i) ∧ (∀ i, x i≤2*π)) ↔ 0≤x 0 ∧ x 0≤2*π
    simp [Fin.forall_fin_one]
  rw [hset, intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]
  exact (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).setIntegral_preimage_emb
    e.measurableEmbedding f _

end OMA.S_mo_332533


namespace OMA.S_mo_332533
open Real MeasureTheory intervalIntegral

lemma constraint_formula (a c : ℝ) :
    (∫ t in (0:ℝ)..2*π, a*cos t*(1+c+cos t-1)) = a*π := by
  have h (t:ℝ) : a*cos t*(1+c+cos t-1) = (a*c)*cos t+a*(cos t)^2 := by ring
  simp only [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
  simp

lemma energy_formula (a c : ℝ) :
    (∫ t in (0:ℝ)..2*π, (-sin t)^2/2 + (a*cos t)/sqrt 2*(1+c+cos t-1)^2)
      = π/2 + (a/sqrt 2)*(2*c*π) := by
  have h (t : ℝ) : (-sin t)^2/2 + (a*cos t)/sqrt 2*(1+c+cos t-1)^2 =
      (1/2:ℝ)*(sin t)^2 + (a/sqrt 2*c^2)*cos t +
        (a/sqrt 2*(2*c))*((cos t)^2) + (a/sqrt 2)*((cos t)^3) := by ring
  simp only [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_cos, integral_sin_sq,
    integral_cos_sq, integral_cos_pow_three, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  ring

end OMA.S_mo_332533
namespace OMA.S_mo_332533
open Set MeasureTheory Real

lemma prescribed_energy (ε E : ℝ) (hε : 0<ε) :
    ∃ (u v : Space 0 → ℝ) (du dv : Space 0 → Space 0),
      periodic (2*π) u ∧ periodic (2*π) v ∧ sobolev u du ∧ sobolev v dv ∧
      constraint (2*π) u dv = ε ∧ ∀ full, energy full (2*π) u du dv = E := by
  let a := ε/π
  let c := (E-π/2)*sqrt 2/(2*ε)
  refine ⟨profile c, velocity a, dprofile, dvelocity a, ?_, ?_,
    profile_regular c, velocity_regular a, ?_, ?_⟩
  · intro x
    simp [profile]
  · intro x
    simp [velocity]
  · change (∫ x in Icc (0:Space 0) (fun _ => 2*π),
      a*cos (x 0)*(1+c+cos (x 0)-1)) = ε
    rw [box_one (fun t => a*cos t*(1+c+cos t-1)), constraint_formula]
    exact div_mul_cancel₀ _ pi_ne_zero
  · intro full
    have hs (x : Space 0) : (∑ i : Fin (0+1), (dprofile x i)^2) = (-sin (x 0))^2 := by
      change (∑ i : Fin 1, (-sin (x 0))^2) = _
      simp
    unfold energy
    simp_rw [hs]
    simp only [dprofile, dvelocity, profile, ite_self]
    rw [box_one (fun t => (-sin t)^2/2 + a*cos t/sqrt 2*(1+c+cos t-1)^2), energy_formula]
    dsimp [a,c]
    field_simp [hε.ne', pi_ne_zero, show sqrt 2 ≠ 0 by positivity]
    ring

private lemma not_positive (full : Bool) : ¬ positiveForSmall full := by
  intro hpos
  obtain ⟨δ,hδ,h⟩ := hpos 0 (2*π) (by positivity)
  have he : 0<δ/2 := by linarith
  obtain ⟨u,v,du,dv,hu,hv,hsu,hsv,hc,hE⟩ := prescribed_energy (δ/2) (-1) he
  have hh := h (δ/2) he (by linarith) u v du dv hu hv hsu hsv hc
  rw [hE full] at hh
  linarith

end OMA.S_mo_332533

open OMA.S_mo_332533 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332533.main) := by
  rintro (h|h)
  · exact not_positive false h
  · exact not_positive true h
