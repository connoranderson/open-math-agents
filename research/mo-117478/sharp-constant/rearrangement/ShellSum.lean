import AmbientShell

open Set MeasureTheory Filter OMA.S_mo_117478
open scoped Topology
namespace ExteriorSmoothShell

private lemma norm_ae_ne (r : ℝ) : ∀ᵐ x : Space, ‖x‖ ≠ r := by
  rw [ae_iff]
  simpa [Metric.sphere,dist_zero_right] using Measure.addHaar_sphere (volume : Measure Space) 0 r

private lemma gradient_off {f : Space → ℝ} {a b : ℝ}
    (inner : ∀ x, ‖x‖≤a → f x=1) (outer : ∀ x, b≤‖x‖ → f x=0)
    {x : Space} (h : ‖x‖<a ∨ b<‖x‖) : fderiv ℝ f x=0 := by
  rcases h with lo|hi
  · have e : f =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const lo] with y hy using inner y hy.le
    rw [e.fderiv_eq]; simp
  · have e : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hi] with y hy using outer y hy.le
    rw [e.fderiv_eq]; simp

/-- The energy is additive across any finite family of nonoverlapping radial
transition shells. The bounds on the values allow atoms at either endpoint. -/
theorem finite_shells {ι : Type*} [Fintype ι] (a b w : ι → ℝ) {K : ℝ}
    (ha : ∀ i, 0<a i) (ab : ∀ i, a i<b i) (hw : ∀ i, 0≤w i) (hK : 1<K)
    (separate : ∀ i j, i≠j → b i ≤ a j ∨ b j ≤ a i) :
    ∃ F : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ x y : Space, ‖x‖≤‖y‖ → 0≤F y ∧ F y≤F x) ∧
      (∀ x, (∑ i, if ‖x‖≤a i then w i else 0) ≤ F x ∧
        F x ≤ ∑ i, if ‖x‖<b i then w i else 0) ∧
      (∫ x in half, ‖fderiv ℝ F x‖^2) ≤
        ∑ i, (w i)^2*((2*Real.pi)*K^2/((a i)⁻¹-(b i)⁻¹)) := by
  classical
  choose f smooth compact core out dec energy using fun i => ambient_condenser (ha i) (ab i) hK
  let g (i : ι) : Space → ℝ := fun x => w i * f i x
  let F : Space → ℝ := fun x => ∑ i, g i x
  have gs (i) : ContDiff ℝ (⊤ : ℕ∞) (g i) := contDiff_const.mul (smooth i)
  have gc (i) : HasCompactSupport (g i) := (compact i).comp_left (g:=fun v => w i*v) (mul_zero _)
  have fc : HasCompactSupport F := by
    have eq : F = ∑ i, g i := funext fun x => (Finset.sum_apply x Finset.univ g).symm
    rw [eq]
    exact HasCompactSupport.finset_sum (fun i _ => gc i)
  have df (i) (x : Space) : fderiv ℝ (g i) x = w i • fderiv ℝ (f i) x :=
    fderiv_const_mul ((smooth i).differentiable (by simp) x) _
  have point (i) (x : Space) : 0 ≤ f i x ∧ f i x ≤ 1 := by
    have h := dec i 0 x (by simp)
    simpa [core i 0 (by simpa using (ha i).le)] using h
  refine ⟨F,ContDiff.sum (fun i _ => gs i),fc,?_,?_,?_⟩
  · intro x y h
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (point i y).1,
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (dec i x y h).2 (hw i)⟩
  · intro x
    constructor
    · apply Finset.sum_le_sum
      intro i _
      by_cases h : ‖x‖≤a i
      · simp [g,h,core i x h]
      · simp [g,h,mul_nonneg (hw i) (point i x).1]
    · apply Finset.sum_le_sum
      intro i _
      by_cases h : ‖x‖<b i
      · simpa [g,h] using mul_le_of_le_one_right (hw i) (point i x).2
      · simp [g,h,out i x (not_lt.mp h)]
  · have good : ∀ᵐ x : Space, ∀ i, ‖x‖≠a i ∧ ‖x‖≠b i :=
      ae_all_iff.mpr fun i => (norm_ae_ne _).and (norm_ae_ne _)
    have dis (x : Space) (hx : ∀ i, ‖x‖≠a i ∧ ‖x‖≠b i) (i : ι)
        (nz : fderiv ℝ (g i) x≠0) : a i<‖x‖ ∧ ‖x‖<b i := by
      by_contra! h
      have alt : ‖x‖<a i ∨ b i<‖x‖ := by
        by_cases h1 : a i<‖x‖
        · exact Or.inr (lt_of_le_of_ne (h h1) (hx i).2.symm)
        · exact Or.inl (lt_of_le_of_ne (not_lt.mp h1) (hx i).1)
      exact nz (by simp [df,gradient_off (core i) (out i) alt])
    have ae : ∀ᵐ x : Space, ‖fderiv ℝ F x‖^2 = ∑ i, ‖fderiv ℝ (g i) x‖^2 := by
      filter_upwards [good] with x hx
      dsimp only [F]
      rw [fderiv_fun_sum (fun i _ => (gs i).differentiable (by simp) x)]
      by_cases allz : ∀ i, fderiv ℝ (g i) x=0
      · simp [allz]
      · push Not at allz
        obtain ⟨i,hi⟩ := allz
        have only (j) (ji : j≠i) : fderiv ℝ (g j) x=0 := by
          by_contra hj
          have u := dis x hx i hi
          have v := dis x hx j hj
          rcases separate j i ji with h|h <;> linarith
        have A := Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ ji => only j ji)
        have B := Finset.sum_eq_single_of_mem (f:=fun j => ‖fderiv ℝ (g j) x‖^2) i (Finset.mem_univ i) (fun j _ ji => by simp [only j ji])
        rw [A,B]
    rw [integral_congr_ae (ae_restrict_of_ae ae),integral_finsetSum _ (fun i _ =>
      (ExteriorOrder.test_integrable (by simp) (g i) (gs i) (gc i)).2.2.integrableOn)]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = (w i)^2*∫ x in half, ‖fderiv ℝ (f i) x‖^2 := by
        simp only [df,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (energy i) (sq_nonneg _)
end ExteriorSmoothShell
#print axioms ExteriorSmoothShell.finite_shells
