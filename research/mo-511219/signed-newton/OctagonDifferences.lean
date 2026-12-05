import OctagonBlocks
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Octagon

private def diff_cert (i : Fin 132) : Prop := ∀j:Fin 132,row i \ row j=(bits (mask i j)).map (labels i)
private instance (i : Fin 132) : Decidable (diff_cert i) := by unfold diff_cert;infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b0 : ∀j : Fin 12,diff_cert (block 0 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b1 : ∀j : Fin 12,diff_cert (block 1 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b2 : ∀j : Fin 12,diff_cert (block 2 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b3 : ∀j : Fin 12,diff_cert (block 3 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b4 : ∀j : Fin 12,diff_cert (block 4 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b5 : ∀j : Fin 12,diff_cert (block 5 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b6 : ∀j : Fin 12,diff_cert (block 6 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b7 : ∀j : Fin 12,diff_cert (block 7 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b8 : ∀j : Fin 12,diff_cert (block 8 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b9 : ∀j : Fin 12,diff_cert (block 9 j) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem b10 : ∀j : Fin 12,diff_cert (block 10 j) := by decide +kernel
set_option maxRecDepth 30000 in
theorem diff_cert_all (i : Fin 132) : ∀j:Fin 132,row i \ row j=(bits (mask i j)).map (labels i) := by
  apply cover diff_cert _ i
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
#print axioms PolygonShell.Octagon.diff_cert_all
