import OctagonBlocks
open Finset
namespace PolygonShell.Octagon
def metricTest (i : Fin 132) : Prop := dist i i=0 ∧ ∀j:Fin 132,
    ((neighbors j).filter (fun v=>dist i j+1<dist i v)).card=0 ∧
    (i=j ∨ 0<((neighbors j).filter (fun v=>dist i v<dist i j)).card)
instance (i : Fin 132) : Decidable (metricTest i) := by unfold metricTest;infer_instance
end PolygonShell.Octagon
