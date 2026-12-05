import OctagonTransfer
import SmallFlipCheck
open Finset OMA.S_mo_511219 PolygonShell.FiniteCheck
namespace PolygonShell.Octagon
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
def layer (r : Fin 132) (k : ℕ) := (univ.filter (fun i=>dist r i=k)).card
theorem all_layers (T : Tri 8) : ∃r : Fin 132,∀k,s 8 T k=layer r k := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  refine ⟨i,fun k=>?_⟩
  apply catalog.count_at
  intro j
  obtain ⟨reach,hd⟩:=metric i j
  exact ⟨fun h=>hd.symm.trans h.2,fun h=>⟨reach,hd.trans h⟩⟩
def strictRow (u : ℕ) := ∀k : Fin 8,
  let r : Fin 132 := ⟨u%132,Nat.mod_lt _ (by decide)⟩
  0<k.val → 0<layer r k.val → layer r (k.val-1)*layer r (k.val+1)<(layer r k.val)^2
instance (u : ℕ) : Decidable (strictRow u) := by unfold strictRow; infer_instance

end PolygonShell.Octagon
