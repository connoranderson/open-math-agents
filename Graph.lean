import Bound
import Cylinder
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal NNReal
namespace OMA.Orientation
theorem pattern_tail {B I K : Type*} [Fintype B] [Fintype I] [Fintype K]
    (coord : I × K → B) (want : I × K → Bool) (hinj : Function.Injective coord)
    {n : ℕ} (hn : Fintype.card I ≤ n) {t : ℝ} (ht : 0 < t) :
    (coins B).real {ω | t ≤ |(∑ i, if (∀ j, ω (coord (i,j)) = want (i,j)) then (1:ℝ) else 0) -
      (Fintype.card I : ℝ)/(2 ^ Fintype.card K)|} ≤ 2 * exp (-t^2/((n:ℝ)/2)) := by
  classical
  let X (i : I) := (cylinder coord want i).indicator (fun _ => (1 : ℝ))
  have hm (i) : Measurable (X i) := measurable_const.indicator (cylinders_measurable _ _ _)
  have hb (i) : ∀ᵐ ω ∂coins B, X i ω ∈ Icc (0 : ℝ) 1 := by
    apply ae_of_all
    intro ω
    by_cases h : ω ∈ cylinder coord want i <;> simp [X,h]
  have hI : iIndepFun X (coins B) := (cylinders_indep coord want hinj).iIndepFun_indicator
  have he (i : I) : (∫ ω, X i ω ∂coins B) = ((2:ℝ)⁻¹ ^ Fintype.card K) := by
    change (∫ ω, (cylinder coord want i).indicator (1 : (B → Bool) → ℝ) ω ∂coins B) = _
    rw [integral_indicator_one (cylinders_measurable coord want i)]
    simp [Measure.real,cylinders_mass coord want hinj]
  convert sum_tail X hI (fun i => (hm i).aemeasurable) hb hn ht using 2
  ext ω
  simp only [Set.mem_ofPred_eq, sum_sub_distrib, he, sum_const, card_univ, nsmul_eq_mul]
  have hvalue (i) : X i ω = if ∀ j, ω (coord (i,j)) = want (i,j) then (1:ℝ) else 0 := by
    simp [X,Set.indicator,cylinder]
  simp [hvalue,div_eq_mul_inv]
end OMA.Orientation
