import FluxLimit
import VariationBudget
import PerimeterInputs
import ExteriorIntegrationByParts

open MeasureTheory Set Filter OMA.S_mo_117478 ExteriorIntegrationByParts
open scoped ENNReal Topology
namespace ExteriorDistribution

/-- The exterior coarea inequality for nonnegative compact C¹ functions,
proved from the variational perimeter with no regular-value assumptions. -/
theorem relative_coarea : RelativeCoarea := by
  intro w dw cw wn
  have hi := variation_integrable dw cw
  apply (le_trans _ (derivative_variation_budget hi))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (variation_mono hi).ae_differentiableAt,
    ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t dt pos
  apply iSup_le
  intro X
  apply ENNReal.ofReal_le_ofReal
  have bands (d : ℝ) (dp : 0<d) : (∫ x in {y | t<w y ∧ w y≤t+d}, ‖fderiv ℝ w x‖ ∂μ) =
      variation w (t+d)-variation w t := by
    simpa only [abs_of_nonneg (wn _)] using variation_band dw.continuous hi (show t≤t+d by linarith)
  have bound := flux_threshold dw cw (le_of_lt pos) dt bands
    (trace_integrable_exterior X.property.1 X.property.2.1)
    (fun U du cu => exterior_integral_mul_trace_le du cu X.property.1 X.property.2.1 X.property.2.2.1 X.property.2.2.2)
  have sm : MeasurableSet {x | t<w x} := measurableSet_lt measurable_const dw.continuous.measurable
  rw [inter_eq_left.mpr (show exterior ∩ {x | t<w x} ⊆ exterior from inter_subset_left)]
  simpa only [μ,Measure.restrict_restrict sm,inter_comm] using bound

end ExteriorDistribution
#print axioms ExteriorDistribution.relative_coarea
