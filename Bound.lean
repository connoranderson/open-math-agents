import Mathlib
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal NNReal
namespace OMA.Orientation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem two_tail {X : Ω → ℝ} {v : ℝ≥0} (hX : HasSubgaussianMGF X v μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t^2/(2 * v)) := by
  have he : {ω | t ≤ |X ω|} = {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, le_abs]
  rw [he]
  exact (measureReal_union_le _ _).trans (by linarith [hX.measure_ge_le ht,hX.neg.measure_ge_le ht])

theorem sum_tail {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ)
    (hI : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i, (X i ω - ∫ w, X i w ∂μ)|} ≤ 2 * exp (-t^2/((n:ℝ)/2)) := by
  classical
  by_cases hzero : IsEmpty ι
  · let := hzero
    simp [not_le.mpr ht, Real.exp_nonneg]
  have : Nonempty ι := not_isEmpty_iff.mp hzero
  let Y (i : ι) (ω : Ω) := X i ω - ∫ w, X i w ∂μ
  have hi : iIndepFun Y μ :=
    hI.comp (fun i x => x - ∫ w, X i w ∂μ) (fun _ => measurable_id.sub_const _)
  have hY (i : ι) : HasSubgaussianMGF (Y i) (1/4) μ := by
    convert hasSubgaussianMGF_of_mem_Icc (hm i) (hb i) using 1
    norm_num
  have hS := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ) (fun i _ => hY i)
  refine (two_tail hS ht.le).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := lt_of_lt_of_le hcard hc
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hc)]
end OMA.Orientation
