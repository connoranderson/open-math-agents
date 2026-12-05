import Flip10Complete
import SmallFlipCheck
open Finset OMA.S_mo_511219 PolygonShell.FiniteCheck
namespace PolygonShell.Finite10
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
theorem all_layers (T : Tri 10) : ∃r : Fin 82,∀k,s 10 T k=layer r k := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  have edges:=catalog.complete_neighbors (by decide) near (fun j=>(row_ok j).2.2.1) (fun j=>(row_ok j).2.2.2.1)
  have rotS:=catalog.shell_permute near edges rotate (fun j=>by rw [Finset.map_eq_image];exact (row_ok j).2.2.2.2.2.2.2.1)
  have refS:=catalog.shell_permute near edges reflect (fun j=>by rw [Finset.map_eq_image];exact (row_ok j).2.2.2.2.2.2.2.2.1)
  let r := (tag i).1
  have shift:=orbit_shell catalog rot ref rotS refS (rep r) i (tag i).2.1 (tag i).2.2 (row_ok i).2.2.2.2.2.2.2.2.2
  have good : metricProp r := by
    have h:=all_metricCase r
    simpa only [metricCase,zero_add,Nat.mod_eq_of_lt r.isLt] using h
  have metric:=catalog.single_metric near edges (rep r) (dist r) good.1
    (fun j=>good.2.1 j (mem_univ _)) (fun j=>good.2.2.1 j (mem_univ _))
  exact ⟨r,fun k=>(shift k).trans (catalog.shell_at (rep r) (dist r) metric k)⟩
def strictRow (u : ℕ) := ∀k : Fin 16,
  let r : Fin 82 := ⟨u%82,Nat.mod_lt _ (by decide)⟩
  0<k.val → 0<layer r k.val → layer r (k.val-1)*layer r (k.val+1)<(layer r k.val)^2
instance (u : ℕ) : Decidable (strictRow u) := by unfold strictRow; infer_instance

end PolygonShell.Finite10
