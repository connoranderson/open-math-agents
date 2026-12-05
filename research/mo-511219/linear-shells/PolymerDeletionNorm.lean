import PolymerQuotient
import LinearDeletionTelescope

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar LinearShell
noncomputable section
namespace PolygonPolymer

theorem deletion_norm {n} (hn : 3≤n) (T : Tri n) (M : ℕ) (U : Finset (Diag n))
    (sub : U⊆T.val) (x : Diag n) (xu : x∈U) :
    mass radius M (↑(partitionUnit (by omega) T U*(partitionUnit (by omega) T (U.erase x))⁻¹)-1)≤delta := by
  classical
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    have tel (B : Finset (Diag n)) (inc : B⊆U.erase x) :
        mass radius M (↑(partitionUnit (by omega) T B*(partitionUnit (by omega) T (U.erase x))⁻¹))≤
          factor^((U.erase x)\B).card := by
      apply deletion_telescope (partitionUnit (by omega) T) (δ:=delta) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) M inc
      intro A ae a aa
      exact ih A (lt_of_le_of_lt ae (erase_ssubset xu)) (ae.trans ((erase_subset ..).trans sub)) a aa
    rw [quotient_terms hn T U sub x]
    apply (mass_finset_sum _ _ M).trans
    apply anchored_majorant T U sub x
    intro C hc
    exact normalized_term hn T U C sub x hc M tel

end PolygonPolymer
#print axioms PolygonPolymer.deletion_norm
