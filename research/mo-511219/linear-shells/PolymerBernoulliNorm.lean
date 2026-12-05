import PolymerBernoulliMajorant
import LinearDeletionTelescope

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar LinearShell
noncomputable section
namespace PolygonPolymer
open _root_.PolygonPolymer.Bernoulli

theorem bernoulli_deletion_norm {n} (hn : 3≤n) (T : Tri n) (M : ℕ) (U : Finset (Diag n))
    (sub : U⊆T.val) (x : Diag n) (xu : x∈U) :
    mass (1/56) M (↑(partitionUnit (by omega) T U*(partitionUnit (by omega) T (U.erase x))⁻¹)-1)≤delta := by
  classical
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    have tel (B : Finset (Diag n)) (inc : B⊆U.erase x) :
        mass sharpRadius M (↑(partitionUnit (by omega) T B*(partitionUnit (by omega) T (U.erase x))⁻¹))≤
          factor^((U.erase x)\B).card := by
      apply deletion_telescope (partitionUnit (by omega) T) (δ:=delta) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) M inc
      intro A ae a aa
      exact ih A (lt_of_le_of_lt ae (erase_ssubset xu)) (ae.trans ((erase_subset ..).trans sub)) a aa
    rw [quotient_terms hn T U sub x]
    apply (mass_sum _ _ M).trans
    apply majorant T U sub x xu
    intro C hc
    obtain ⟨cu,xc,con⟩:=mem_filter.mp hc
    have ct:=(mem_powerset.mp cu).trans sub
    obtain ⟨inc,lost⟩:=neighborhood_loss T U C ct xc con
    have ratio:=(tel _ inc).trans (pow_le_pow_right₀ (by norm_num : 1≤factor) lost)
    have act:=weighted_sharp hn T C ct con sharpRadius (by norm_num) (by norm_num) M
    apply (mass_mul_le (by norm_num) M _ _).trans
    exact mul_le_mul act ratio (mass_nonneg (by norm_num) _ _) (by positivity)

end PolygonPolymer
#print axioms PolygonPolymer.bernoulli_deletion_norm
