import OctagonMinimum
open Finset
namespace PolygonShell.Octagon
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
abbrev Profile := ℤ × ℕ × ℕ × ℕ × ℤ
def fullCount (i : Fin 132) (k : ℕ) := (univ.filter (fun j : Fin 132=>byte i j=31+32*k)).card
def numerical (i : Fin 132) : Profile := (pairWeight i,fullCount i 5,fullCount i 6,fullCount i 7,connectedWeight i)
def classes : Array Profile := #[(4,16,21,5,1),(4,20,18,4,2),(4,20,20,2,2),(4,25,15,2,4),(4,28,14,0,5),(4,42,0,0,14),(5,14,15,4,-1),(5,16,14,2,-1),(5,18,14,0,-1),(5,19,14,0,-2),(6,12,12,2,2)]
def classId : Array (Fin 11) := #[5,4,2,2,4,5,9,3,0,1,4,7,1,0,2,9,3,2,5,4,8,7,6,6,9,7,4,2,3,6,2,0,4,1,7,8,7,7,6,4,1,2,0,4,5,9,2,3,9,6,6,7,8,10,9,7,7,10,9,6,9,6,7,7,8,7,9,5,4,3,2,1,4,6,0,2,3,2,4,7,9,5,8,7,7,0,2,6,1,4,4,1,0,3,9,6,2,2,6,7,4,6,8,7,7,7,9,10,8,5,9,7,7,6,9,10,6,9,2,0,1,7,6,4,7,7,8,2,3,9,4,5]
def populations : Array ℕ := #[8,8,16,8,16,8,16,24,8,16,4]
theorem population_check : ∀t:Fin 11,(univ.filter (fun i : Fin 132=>classId[i.val]! =t)).card=populations[t.val]! := by decide
theorem unique_class : ∀a b : Fin 11,classes[a.val]! = classes[b.val]! → a=b := by decide
end PolygonShell.Octagon
