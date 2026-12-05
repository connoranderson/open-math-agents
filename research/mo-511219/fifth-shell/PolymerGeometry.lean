import FourthQuarticLower
import GlobalShellSums

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell
noncomputable section
namespace PolygonPolymer
private instance (n : ℕ) : Finite (Tri n) := by unfold Tri; infer_instance
private noncomputable instance triFintype (n : ℕ) : Fintype (Tri n) := Fintype.ofFinite _

def targets {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : Finset (Tri n) := by
  classical
  exact univ.filter (fun V => (assoc n).Reachable T V ∧ T.val\V.val=S)

def activity {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : Polynomial ℕ :=
  ∑ V∈targets T S, Polynomial.X ^ (assoc n).dist T V

def partition {n : ℕ} (T : Tri n) (U : Finset (Diag n)) : Polynomial ℕ :=
  ∑ S∈U.powerset,activity T S

theorem coeff_activity {n} (T : Tri n) (S) (k) :
    (activity T S).coeff k=residual T S k := by
  classical
  have sets : {V : Tri n | residualProp T S k V} =
      (((targets T S).filter (fun V=>k=(assoc n).dist T V)):Set (Tri n)) := by
    ext V
    simp only [targets, mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,residualProp]
    tauto
  rw [activity,Polynomial.finsetSum_coeff,AssocCuts.residual,sets,Set.ncard_coe_finset,Finset.card_filter]
  simp only [Polynomial.coeff_X_pow]

theorem activity_series {n} (T : Tri n) (S) :
    (activity T S : PowerSeries ℕ)=profile T S := by
  apply PowerSeries.ext
  intro k
  simp only [Polynomial.coeff_coe,coeff_activity,profile,PowerSeries.coeff_mk]

@[simp] theorem activity_empty {n} (T : Tri n) : activity T ∅=1 := by
  apply Polynomial.coe_injective ℕ
  simpa only [activity_series,Polynomial.coe_one] using profile_empty T

theorem coeff_partition_all {n} (T : Tri n) (k) : (partition T T.val).coeff k=s n T k := by
  classical
  let Y:=(univ : Finset (Tri n)).filter (fun V=>(assoc n).Reachable T V ∧ (assoc n).dist T V=k)
  have setY : {V : Tri n | (assoc n).Reachable T V ∧ (assoc n).dist T V=k}=(Y:Set (Tri n)) := by
    ext; simp [Y]
  have fits (V) (_ : V∈Y) : T.val\V.val∈T.val.powerset := mem_powerset.mpr sdiff_subset
  rw [partition,Polynomial.finsetSum_coeff,s,setY,Set.ncard_coe_finset,
    card_eq_sum_card_fiberwise (f:=fun V : Tri n=>T.val\V.val) fits]
  apply sum_congr rfl
  intro S _
  have eq : {V : Tri n | residualProp T S k V}= ((Y.filter (fun V=>T.val\V.val=S)):Set (Tri n)) := by
    ext; simp [Y,residualProp]
  rw [coeff_activity,AssocCuts.residual,eq,Set.ncard_coe_finset]

end PolygonPolymer
#print axioms PolygonPolymer.coeff_activity
#print axioms PolygonPolymer.coeff_partition_all
