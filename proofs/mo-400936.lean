import OMAStatements.S_mo_400936
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace OMA.S_mo_400936
private lemma unit_prod {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by simpa using ha.2)⟩

private lemma unit_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable f μ := by
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]
  exact (hu x).2

private lemma same_direction (ν : Measure S) [IsProbabilityMeasure ν] {f g : S → ℝ}
    (hf : Antitone f) (hg : Antitone g) (hfu : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (hgu : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂ν)*(∫ x, g x ∂ν) ≤ ∫ x, f x*g x ∂ν := by
  have hfi := unit_int (μ := ν) hf.measurable hfu
  have hgi := unit_int (μ := ν) hg.measurable hgu
  have hfg : Integrable (fun x => f x * g x) ν := unit_int (μ := ν) (hf.measurable.mul hg.measurable) (fun x => unit_prod (hfu x) (hgu x))
  have point (x y : S) : f x*g y + f y*g x ≤ f x*g x + f y*g y := by
    rcases le_total x y with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
  have stage (x : S) : f x * (∫ y, g y ∂ν) + (∫ y, f y ∂ν)*g x ≤ f x*g x + ∫ y, f y*g y ∂ν := by
    have hh := integral_mono ((hgi.const_mul (f x)).add (hfi.mul_const (g x)))
      ((integrable_const (f x*g x)).add hfg) (point x)
    simpa only [Pi.add_apply,integral_add (hgi.const_mul _) (hfi.mul_const _),
      integral_add (integrable_const _) hfg, integral_const_mul,integral_mul_const,
      integral_const,probReal_univ,one_smul] using hh
  have hh := integral_mono ((hfi.mul_const (∫ x, g x ∂ν)).add (hgi.const_mul (∫ x, f x ∂ν)))
    (hfg.add (integrable_const (∫ x, f x*g x ∂ν))) stage
  simp only [Pi.add_apply,integral_add (hfi.mul_const _) (hgi.const_mul _),
    integral_add hfg (integrable_const _),integral_const_mul,integral_mul_const,integral_const,
    probReal_univ,one_smul] at hh
  linarith

private lemma kernel_iff (μ : Measure Pair) [IsProbabilityMeasure μ] (K : S → S → ℝ)
    (hK : Continuous (Function.uncurry K)) (hKU : ∀ x a, K x a ∈ Icc (0:ℝ) 1)
    (hKa : ∀ a, Antitone (fun x => K x a)) :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) K) ↔
      ∀ x, 0 ≤ pairCov μ (K x) (K x) := by
  let A := fun (z : Triple) => K z.1 z.2.1
  let B := fun (z : Triple) => K z.1 z.2.2
  let E := fun (x : S) => ∫ z : Pair, K x z.1 ∂μ
  let F := fun (x : S) => ∫ z : Pair, K x z.2 ∂μ
  let J := fun (x : S) => ∫ z : Pair, K x z.1*K x z.2 ∂μ
  have ma : Measurable A := hK.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have mb : Measurable B := hK.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have fub (ν : Measure S) [IsProbabilityMeasure ν] :
      sharedCov (ν.prod μ) K = (∫ x, J x ∂ν) - (∫ x, E x ∂ν)*(∫ x, F x ∂ν) := by
    change (∫ z, A z*B z ∂ν.prod μ) - (∫ z, A z ∂ν.prod μ)*(∫ z, B z ∂ν.prod μ) = _
    rw [integral_prod (fun z => A z * B z) (unit_int (ma.mul mb) (fun z => unit_prod (hKU z.1 z.2.1) (hKU z.1 z.2.2))),
      integral_prod _ (unit_int ma (fun z => hKU z.1 z.2.1)),
      integral_prod _ (unit_int mb (fun z => hKU z.1 z.2.2))]
  constructor
  · intro H x
    have hh := H (Measure.dirac x)
    rw [fub] at hh
    simpa [E,F,J,pairCov,cov] using hh
  intro H ν _
  have intOne (Y : Pair → S) (hY : Measurable Y) (x : S) :
      Integrable (fun z => K x (Y z)) μ :=
    unit_int (hK.measurable.comp (measurable_const.prodMk hY)) (fun z => hKU x (Y z))
  have anti (Y : Pair → S) (hY : Measurable Y) : Antitone (fun x => ∫ z, K x (Y z) ∂μ) :=
    fun x y hxy => integral_mono (intOne _ hY y) (intOne _ hY x) (fun z => hKa (Y z) hxy)
  have unit (Y : Pair → S) (hY : Measurable Y) (x : S) :
      (∫ z, K x (Y z) ∂μ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun z => (hKU x (Y z)).1),?_⟩
    simpa using integral_mono (intOne Y hY x) (integrable_const (1:ℝ)) (fun z => (hKU x (Y z)).2)
  have he : Antitone E := anti _ measurable_fst
  have hf : Antitone F := anti _ measurable_snd
  have heu : ∀ x, E x ∈ Icc (0:ℝ) 1 := unit _ measurable_fst
  have hfu : ∀ x, F x ∈ Icc (0:ℝ) 1 := unit _ measurable_snd
  have hi := unit_int (μ := ν) (he.measurable.mul hf.measurable) (fun x => unit_prod (heu x) (hfu x))
  have hj : Integrable J ν := (unit_int (μ := ν.prod μ) (ma.mul mb)
      (fun z => unit_prod (hKU z.1 z.2.1) (hKU z.1 z.2.2))).integral_prod_left
  rw [fub,sub_nonneg]
  exact (same_direction ν he hf heu hfu).trans (integral_mono hi hj (fun x => sub_nonneg.mp (H x)))
private lemma mul_test (μ : Measure Pair) [IsProbabilityMeasure μ] :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) lap) ↔
      ∀ x, 0 ≤ pairCov μ (lap x) (lap x) := by
  apply kernel_iff
  · unfold Function.uncurry lap; fun_prop
  · intro x a
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr x.2) a.2)⟩
  · intro a x y hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (show (x:ℝ) ≤ y from hxy)) a.2

private lemma add_factor (μ : Measure Pair) (x : S) :
    pairCov μ (addExp x) (addExp x) =
      Real.exp (-(x:ℝ))^2 * pairCov μ (lap 1) (lap 1) := by
  let d := Real.exp (-(x:ℝ))
  have H (a : S) : addExp x a = d * lap 1 a := by simp [d,addExp,lap,sub_eq_add_neg,Real.exp_add]
  unfold pairCov cov
  simp_rw [H]
  simp_rw [show ∀ a b : S, d*lap 1 a*(d*lap 1 b) = d^2*(lap 1 a*lap 1 b) by intros; ring]
  rw [integral_const_mul,integral_const_mul,integral_const_mul]
  dsimp [d]
  ring

private lemma add_test (μ : Measure Pair) [IsProbabilityMeasure μ] :
    (∀ (ν : Measure S) [IsProbabilityMeasure ν], 0 ≤ sharedCov (ν.prod μ) addExp) ↔
      0 ≤ pairCov μ (lap 1) (lap 1) := by
  have he := kernel_iff μ addExp (by unfold Function.uncurry addExp; fun_prop)
    (fun x a => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [x.2,a.2])⟩)
    (fun a x y hxy => Real.exp_le_exp.mpr (by gcongr))
  rw [he]
  constructor
  · intro h
    simpa [add_factor] using h 0
  · intro h x
    rw [add_factor]
    exact mul_nonneg (sq_nonneg _) h
private noncomputable def empirical {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (z : Fin (n+1) → Ω) :
    Measure Ω := ((n+1 : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (z i)

private lemma empirical_prob {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (z : Fin (n+1) → Ω) :
    IsProbabilityMeasure (empirical z) := by
  constructor
  simp [empirical,Measure.finsetSum_apply,ENNReal.inv_mul_cancel]

private lemma empirical_int {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {n : ℕ} (z : Fin (n+1) → Ω) (f : Ω → ℝ) :
    (∫ x, f x ∂empirical z) = ((∑ i, f (z i))/(n+1:ℝ)) := by
  simp [empirical,integral_smul_measure,integral_finsetSum_measure
    (f := f) (fun i _ => integrable_dirac (a := z i) (by simp)), div_eq_inv_mul, ENNReal.toReal_add]

private noncomputable def points : Fin 9 → Pair :=
  ![(0,0),(0,2),(0,2),(1,1),(1,0),(1,0),(2,2),(2,1),(2,1)]

private lemma skew_diagonal (f : S → ℝ) : pairCov (empirical points) f f = 0 := by
  simp only [pairCov,cov,empirical_int,points,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num
  ring

private lemma skew_nondep : ¬ PQD (empirical points) := by
  intro H
  have he := H 0 1
  simp only [pairCov,cov,empirical_int,Fin.sum_univ_succ,points, Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty] at he
  norm_num [lowerEvent] at he

private noncomputable def two : Fin 2 → Triple := ![(5/2,(1,1)),(1,(2,3))]

private lemma two_cov (f g : Triple → ℝ) :
    cov (empirical two) f g =
      (f (two 0)-f (two 1))*(g (two 0)-g (two 1))/4 := by
  simp [cov,empirical_int,Fin.sum_univ_succ]
  ring

private lemma two_perfect : 0 < cov (empirical two) firstValue firstValue ∧
    0 < cov (empirical two) secondValue secondValue ∧ pearson (empirical two) = 1 := by
  simp only [pearson,two_cov]
  norm_num [two,firstValue,secondValue,Real.sqrt_eq_iff_eq_sq]

private lemma two_negative (K : S → S → ℝ) (hA : K (5/2) 1 < K 1 2)
    (hB : K 1 3 < K (5/2) 1) : sharedCov (empirical two) K < 0 := by
  unfold sharedCov
  rw [two_cov]
  change (K (5/2) 1 - K 1 2)*(K (5/2) 1-K 1 3)/4 < 0
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hA) (sub_pos.mpr hB)) (by norm_num)

private lemma negative_both : sharedCov (empirical two) lap < 0 ∧
    sharedCov (empirical two) addExp < 0 := by
  constructor <;> apply two_negative <;>
    first | (apply Real.exp_lt_exp.mpr; norm_num)
private lemma attenuates {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a-b| := by
  have H {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v-u := by
    have he : Real.exp (-v) = Real.exp (-u) * Real.exp (u-v) := by
      rw [← Real.exp_add]; congr 1; ring
    have h₁ := Real.add_one_le_exp (u-v)
    have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    rw [he]
    nlinarith [mul_nonneg (Real.exp_pos (-u)).le (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr huv)]
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [H ha h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [H hb h]

private lemma variance_bound (ρ : Measure Triple) [IsProbabilityMeasure ρ]
    (K : S → S → ℝ) (slope : S → ℝ) (hK : Continuous (Function.uncurry K))
    (hKU : ∀ x a, K x a ∈ Icc (0:ℝ) 1) (hs : Continuous slope) (hn : ∀ x, 0 ≤ slope x)
    (hl : ∀ x a b, |K x a - K x b| ≤ slope x * |(a:ℝ)-b|) :
    covarianceLower ρ K slope ≤ 2*sharedCov ρ K := by
  let f := fun z : Triple => K z.1 z.2.1
  let g := fun z : Triple => K z.1 z.2.2
  let D := fun z : Triple => min 1 (slope z.1 * |firstValue z-secondValue z|)
  have mf : Measurable f := hK.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have mg : Measurable g := hK.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hD : Continuous D := by dsimp [D,firstValue,secondValue]; fun_prop
  have hDU (z : Triple) : D z ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg (hn _) (abs_nonneg _)),min_le_left ..⟩
  have hf (z) : f z ∈ Icc (0:ℝ) 1 := hKU .. 
  have hg (z) : g z ∈ Icc (0:ℝ) 1 := hKU ..
  have hdiff (z : Triple) : |f z-g z| ≤ D z := by
    refine le_min (abs_le.mpr ⟨?_,?_⟩) (hl z.1 z.2.1 z.2.2)
    · linarith [(hf z).1,(hg z).2]
    · linarith [(hf z).2,(hg z).1]
  have FF : Integrable (fun z => f z*f z) ρ := unit_int (mf.mul mf) (fun z => unit_prod (hf z) (hf z))
  have GG : Integrable (fun z => g z*g z) ρ := unit_int (mg.mul mg) (fun z => unit_prod (hg z) (hg z))
  have FG : Integrable (fun z => f z*g z) ρ := unit_int (mf.mul mg) (fun z => unit_prod (hf z) (hg z))
  have DD : Integrable (fun z => D z^2) ρ := unit_int (hD.measurable.pow_const _) (fun z =>
    ⟨sq_nonneg _,pow_le_one₀ (hDU z).1 (hDU z).2⟩)
  have hp (z) : f z*f z+g z*g z-2*(f z*g z) ≤ D z^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hdiff z) 2
    rw [sq_abs] at hh; linarith
  have H := integral_mono ((FF.add GG).sub (FG.const_mul 2)) DD hp
  change (∫ z, f z*f z+g z*g z-2*(f z*g z) ∂ρ) ≤ ∫ z, D z^2 ∂ρ at H
  rw [integral_sub (f := fun z => f z*f z+g z*g z) (g := fun z => 2*(f z*g z))
    (FF.add GG) (FG.const_mul 2),integral_add FF GG,integral_const_mul] at H
  change ((∫ z, f z*f z ∂ρ) - (∫ z, f z ∂ρ)*(∫ z, f z ∂ρ)) +
    ((∫ z, g z*g z ∂ρ) - (∫ z, g z ∂ρ)*(∫ z, g z ∂ρ)) - (∫ z, D z^2 ∂ρ) ≤
    2*((∫ z, f z*g z ∂ρ) - (∫ z, f z ∂ρ)*(∫ z, g z ∂ρ))
  nlinarith [sq_nonneg ((∫ z, f z ∂ρ)-(∫ z, g z ∂ρ))]

private lemma both_bounds (ρ : Measure Triple) [IsProbabilityMeasure ρ] :
    covarianceLower ρ lap (fun x => (x:ℝ)) ≤ 2*sharedCov ρ lap ∧
    covarianceLower ρ addExp (fun _ => 1) ≤ 2*sharedCov ρ addExp := by
  constructor
  · apply variance_bound ρ lap (fun x => (x:ℝ)) (by unfold Function.uncurry lap; fun_prop)
      (fun x a => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr x.2) a.2)⟩)
      (by fun_prop) (fun x => x.2)
    intro x a b
    calc
      _ = |Real.exp (-((x:ℝ)*a)) - Real.exp (-((x:ℝ)*b))| := by simp only [lap,neg_mul]
      _ ≤ |(x:ℝ)*a - (x:ℝ)*b| := attenuates (mul_nonneg x.2 a.2) (mul_nonneg x.2 b.2)
      _ = _ := by rw [← mul_sub,abs_mul,NNReal.abs_eq]
  · apply variance_bound ρ addExp (fun _ => 1) (by unfold Function.uncurry addExp; fun_prop)
      (fun x a => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [x.2,a.2])⟩)
      continuous_const (fun _ => zero_le_one)
    intro x a b
    calc
      _ = |Real.exp (-((x:ℝ)+a)) - Real.exp (-((x:ℝ)+b))| := by
        simp only [addExp,neg_add_rev,sub_eq_add_neg,add_comm]
      _ ≤ |((x:ℝ)+a)-((x:ℝ)+b)| := attenuates (add_nonneg x.2 a.2) (add_nonneg x.2 b.2)
      _ = _ := by simp

end OMA.S_mo_400936

open OMA.S_mo_400936

theorem OMA.solution : type_of% @OMA.S_mo_400936.main := by
  exact ⟨fun μ _ => ⟨mul_test μ,add_test μ⟩,
    ⟨empirical points,empirical_prob _,skew_nondep,fun t => skew_diagonal (lap t)⟩,both_bounds,
    ⟨empirical two,empirical_prob _,two_perfect.1,two_perfect.2.1,two_perfect.2.2,negative_both⟩⟩
