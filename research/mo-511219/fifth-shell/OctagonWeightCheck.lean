import OctagonMinimum
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Octagon

private def weight_cert (i : Fin 132) : Prop := connectedWeight i ≤ (if pairWeight i=4 then 14 else 0)+(if pairWeight i=6 then 2 else 0)
private instance (i : Fin 132) : Decidable (weight_cert i) := by unfold weight_cert;infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b0 : ∀j : Fin 12,weight_cert (block 0 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b1 : ∀j : Fin 12,weight_cert (block 1 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b2 : ∀j : Fin 12,weight_cert (block 2 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b3 : ∀j : Fin 12,weight_cert (block 3 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b4 : ∀j : Fin 12,weight_cert (block 4 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b5 : ∀j : Fin 12,weight_cert (block 5 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b6 : ∀j : Fin 12,weight_cert (block 6 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b7 : ∀j : Fin 12,weight_cert (block 7 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b8 : ∀j : Fin 12,weight_cert (block 8 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b9 : ∀j : Fin 12,weight_cert (block 9 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b10 : ∀j : Fin 12,weight_cert (block 10 j) := by decide +kernel
set_option maxRecDepth 30000 in
theorem weight_cert_all (i : Fin 132) : connectedWeight i ≤ (if pairWeight i=4 then 14 else 0)+(if pairWeight i=6 then 2 else 0) := by
  apply cover weight_cert _ i
  intro t
  fin_cases t
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
end PolygonShell.Octagon
#print axioms PolygonShell.Octagon.weight_cert_all
