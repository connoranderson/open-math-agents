import OMAStatements.S_mo_319396

namespace OMA.S_mo_319396

open MeasureTheory Set Filter Finset
open scoped ENNReal

private def ker (j : ℕ) (x : I) : ℝ := x.val^2*(1-x.val^2)^j

private lemma sq_le (x : I) : x.val^2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-x.val by linarith [x.property.2])
    (show 0 ≤ 1+x.val by linarith [x.property.1])]

private lemma ker_nonneg (j : ℕ) (x : I) : 0 ≤ ker j x :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr (sq_le x)) _)

private lemma expansion (j : ℕ) (x : I) : ker j x =
    ∑ i ∈ range (j+1), ((-1:ℝ)^i*(j.choose i : ℝ)) * x.val^(2*i+2) := by
  rw [ker,show 1-x.val^2=(-(1:ℝ)*x.val^2)+1 by ring,add_pow,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,pow_add,pow_mul]
  simp
  ring

private lemma integral_ker (μ : Measure I) (hm : ∀ n : ℕ, 0<n → Integrable (fun x:I => x.val^n) μ)
    (j : ℕ) : Integrable (ker j) μ ∧ (∫ x, ker j x ∂μ) = term (moment μ) j := by
  have he := funext (expansion j)
  have hi (i : ℕ) : Integrable (fun x:I => ((-1:ℝ)^i*(j.choose i : ℝ))*x.val^(2*i+2)) μ :=
    (hm _ (by omega)).const_mul _
  constructor
  · rw [he]
    exact integrable_finsetSum _ (fun i _ => hi i)
  · rw [he,integral_finsetSum _ (fun i _ => hi i)]
    simp only [term,moment,integral_const_mul]

private lemma point_sum (x : I) : ∑' j : ℕ, ENNReal.ofReal (ker j x) =
    ({origin}ᶜ : Set I).indicator (fun _ => (1:ℝ≥0∞)) x := by
  by_cases hx : x=origin
  · subst x; simp [ker,origin]
  have h0 : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hy : |1-x.val^2| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (sq_le x))]
    linarith [sq_pos_of_ne_zero h0]
  have hseries : Summable (fun j : ℕ => ker j x) :=
    (summable_geometric_of_abs_lt_one hy).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => ker_nonneg j x) hseries]
  simp only [ker,tsum_mul_left,tsum_geometric_of_abs_lt_one hy,sub_sub_cancel]
  simp [h0,hx]

private lemma mass (μ : Measure I) (hm : ∀ n : ℕ, 0<n → Integrable (fun x:I => x.val^n) μ) :
    μ univ = μ {origin} + ∑' j : ℕ, ENNReal.ofReal (term (moment μ) j) := by
  rw [← measure_add_measure_compl (μ := μ) (measurableSet_singleton origin)]
  congr 1
  calc
    _ = ∫⁻ x, ({origin}ᶜ : Set I).indicator (fun _ => (1:ℝ≥0∞)) x ∂μ := by
      simp [lintegral_indicator (measurableSet_singleton origin).compl]
    _ = ∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (ker j x) ∂μ := by simp_rw [point_sum]
    _ = ∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (ker j x) ∂μ := by
      apply lintegral_tsum
      intro j
      have hc : Continuous (ker j) := by unfold ker; fun_prop
      exact (ENNReal.continuous_ofReal.comp hc).aemeasurable
    _ = _ := by
      apply tsum_congr
      intro j
      obtain ⟨hi,he⟩ := integral_ker μ hm j
      rw [← he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (ker_nonneg j))]

private lemma same_moments : ∃ μ ν : Measure I, μ univ = 1 ∧ ν univ = ⊤ ∧ ∀ n : ℕ, 0<n →
    Integrable (fun x:I => x.val^n) μ ∧ Integrable (fun x:I => x.val^n) ν ∧
    moment μ n = moment ν n := by
  let one : I := ⟨1,by norm_num [Set.mem_Icc]⟩
  let μ := Measure.dirac one
  let ν₀ : Measure I := (⊤:ℝ≥0∞) • Measure.dirac origin
  refine ⟨μ,μ+ν₀,by simp [μ],by simp [μ,ν₀],?_⟩
  intro n hn
  have hz : (fun x:I => x.val^n) =ᵐ[ν₀] (fun _ => 0) := by
    simp [ν₀,Filter.EventuallyEq,Filter.eventually_pure,origin,hn.ne']
  have hi : Integrable (fun x:I => x.val^n) μ := integrable_dirac (by simp)
  have hi₀ : Integrable (fun x:I => x.val^n) ν₀ := (integrable_zero I ℝ ν₀).congr hz.symm
  refine ⟨hi,hi.add_measure hi₀,?_⟩
  rw [moment,moment,integral_add_measure hi hi₀,integral_congr_ae hz]
  simp

end OMA.S_mo_319396

theorem OMA.solution : type_of% @OMA.S_mo_319396.main :=
  ⟨OMA.S_mo_319396.mass,OMA.S_mo_319396.same_moments⟩
