import LocalShellStats
/-! Native finite verification of the local tables in qingzhumengxiao,
“Strict log-concavity at the third flip-distance shell of every polygon triangulation”,
IsItSolved 2612.00723, December 2, 2026. -/
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.HexagonChart
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
def faces : Array (Finset (Diag 6)) := #[∅,{(0, 2)},{(0, 3)},{(0, 2),(0, 3)},{(0, 4)},{(0, 2),(0, 4)},{(0, 3),(0, 4)},{(0, 2),(0, 3),(0, 4)},{(1, 3)},{(0, 3),(1, 3)},{(0, 4),(1, 3)},{(0, 3),(0, 4),(1, 3)},{(1, 4)},{(0, 4),(1, 4)},{(1, 3),(1, 4)},{(0, 4),(1, 3),(1, 4)},{(1, 5)},{(1, 3),(1, 5)},{(1, 4),(1, 5)},{(1, 3),(1, 4),(1, 5)},{(2, 4)},{(0, 2),(2, 4)},{(0, 4),(2, 4)},{(0, 2),(0, 4),(2, 4)},{(1, 4),(2, 4)},{(0, 4),(1, 4),(2, 4)},{(1, 5),(2, 4)},{(1, 4),(1, 5),(2, 4)},{(2, 5)},{(0, 2),(2, 5)},{(1, 5),(2, 5)},{(2, 4),(2, 5)},{(0, 2),(2, 4),(2, 5)},{(1, 5),(2, 4),(2, 5)},{(3, 5)},{(0, 2),(3, 5)},{(0, 3),(3, 5)},{(0, 2),(0, 3),(3, 5)},{(1, 3),(3, 5)},{(0, 3),(1, 3),(3, 5)},{(1, 5),(3, 5)},{(1, 3),(1, 5),(3, 5)},{(2, 5),(3, 5)},{(0, 2),(2, 5),(3, 5)},{(1, 5),(2, 5),(3, 5)}]
def face (u : Fin 45) := faces[u.val]!
def centers : Array (Fin 45) := #[7,11,15,19,23,25,27,32,33,37,39,41,43,44]
def center (i : Fin 14) := centers[i.val]!
def row (i : Fin 14) := face (center i)
def key (s : Finset (Diag 6)) : ℕ := ∑d∈s,2^(d.1.val*6+d.2.val)
theorem face_inj : Function.Injective face := by
  have ord : StrictMono (fun u : Fin 45=>key (face u)) := Fin.strictMono_iff_lt_succ.mpr (by decide)
  exact fun a b he=>ord.injective (congrArg key he)
theorem row_inj : Function.Injective row := by
  have ord : StrictMono center := Fin.strictMono_iff_lt_succ.mpr (by decide)
  exact face_inj.comp ord.injective
def diagonals : Finset (Diag 6) := {(0, 2),(0, 3),(0, 4),(1, 3),(1, 4),(1, 5),(2, 4),(2, 5),(3, 5)}
theorem legal : ∀d,d∈diagonals ↔ IsDiag 6 d := by decide
theorem tested : ∀i, valid diagonals (row i) := by decide
def catalog : Catalog 6 14 where
  row := row
  tri := fun i=>Catalog.from_test legal (tested i)
  separate := row_inj
  size_eq := by rw [show Nat.card (Tri 6)=catalan 4 from AssocEnum.triangulation_count 4,catalan_eq_centralBinom_div];decide
def lostData : Array (Array (Fin 45)) := #[#[0,1,3,7,2,3,7,6,7,4,5,7,6,7],#[8,0,2,6,9,9,11,11,11,10,4,6,11,11],#[14,12,0,4,14,8,10,15,15,15,13,13,15,15],#[19,18,16,0,19,17,8,19,14,19,18,12,19,14],#[20,21,21,23,0,1,5,4,5,22,23,23,22,23],#[24,24,20,22,12,0,4,13,13,25,25,25,25,25],#[27,27,26,20,18,16,0,18,12,27,27,24,27,24],#[31,32,32,32,28,29,29,0,1,31,32,32,20,21],#[33,33,33,31,30,30,28,16,0,33,33,31,26,20],#[34,35,37,37,36,37,37,36,37,0,1,3,2,3],#[38,34,36,36,39,39,39,39,39,8,0,2,9,9],#[41,40,40,34,41,41,38,41,38,17,16,0,17,8],#[42,43,43,43,42,43,43,34,35,28,29,29,0,1],#[44,44,44,42,44,44,42,40,34,30,30,28,16,0]]
def lost (i j : Fin 14) := (lostData[i.val]!)[j.val]!
def distanceData : Array (Array (ℕ)) := #[#[0,1,2,3,1,2,3,2,3,1,2,3,2,3],#[1,0,1,2,2,2,3,3,4,2,1,2,3,3],#[2,1,0,1,2,1,2,3,3,3,2,2,4,3],#[3,2,1,0,3,2,1,3,2,3,2,1,3,2],#[1,2,2,3,0,1,2,1,2,2,3,4,2,3],#[2,2,1,2,1,0,1,2,2,3,3,3,3,3],#[3,3,2,1,2,1,0,2,1,4,3,2,3,2],#[2,3,3,3,1,2,2,0,1,2,3,3,1,2],#[3,4,3,2,2,2,1,1,0,3,3,2,2,1],#[1,2,3,3,2,3,4,2,3,0,1,2,1,2],#[2,1,2,2,3,3,3,3,3,1,0,1,2,2],#[3,2,2,1,4,3,2,3,2,2,1,0,2,1],#[2,3,4,3,2,3,3,1,2,1,2,2,0,1],#[3,3,3,2,3,3,2,2,1,2,2,1,1,0]]
def distance (i j : Fin 14) := (distanceData[i.val]!)[j.val]!
def neighborsData : Array (Finset (Fin 14)) := #[{1,4,9},{0,2,10},{1,3,5},{2,6,11},{0,5,7},{2,4,6},{3,5,8},{4,8,12},{6,7,13},{0,10,12},{1,9,11},{3,10,13},{7,9,13},{8,11,12}]
def neighbors (i : Fin 14) := neighborsData[i.val]!
def pairsData : Array (Finset (Fin 45)) := #[{3,5,6},{6,9,10},{10,13,14},{14,17,18},{5,21,22},{13,22,24},{18,24,26},{21,29,31},{26,30,31},{3,35,36},{9,36,38},{17,38,40},{29,35,42},{30,40,42}]
def pairs (i : Fin 14) := pairsData[i.val]!
def edgesData : Array (Finset (Fin 45)) := #[{3,6},{6,9},{13,14},{14,18},{5,21,22},{13,24},{18,24},{29,31},{30,31},{3,36},{9,36},{17,38,40},{29,42},{30,42}]
def edges (i : Fin 14) := edgesData[i.val]!
def triplesData : Array (Finset (Fin 45)) := #[{7},{11},{15},{19},{23},{25},{27},{32},{33},{37},{39},{41},{43},{44}]
def triples (i : Fin 14) := triplesData[i.val]!
theorem diff : ∀i j,row i \ row j=face (lost i j) := by decide
theorem near : ∀i j,(row i \ row j).card=1 ↔ j∈neighbors i := by decide
theorem zero : ∀i,distance i i=0 := by decide
theorem lip : ∀i j,∀l∈neighbors j,distance i l≤distance i j+1 := by decide
theorem desc : ∀i j,i≠j → ∃l∈neighbors j,distance i l<distance i j := by decide
theorem pairs_check : ∀i,(row i).powersetCard 2=(pairs i).image face := by decide
theorem edges_check : ∀i,edges i=(pairs i).filter (fun u=>(univ.filter (fun j=>lost i j=u)).card=2) := by decide
theorem triples_check : ∀i,(row i).powersetCard 3=(triples i).image face := by decide
def chart : Chart 6 14 45 where
  toCatalog := catalog
  face := face
  inj := face_inj
  center := center
  at_center := fun _=>rfl
  lost := lost
  diff := diff
  D := distance
  verified := catalog.calculate_dist (by decide) distance zero (fun i j l h=> lip i j l ((near j l).mp h)) (by
    intro i j h;obtain ⟨l,m,lt⟩:=desc i j h;exact ⟨l,(near j l).mpr m,lt⟩)
  pairs := pairs
  all_pairs := pairs_check
  edges := edges
  correct := edges_check
  triples := triples
  all_triples := triples_check
end PolygonShell.HexagonChart
