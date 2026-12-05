import OctagonDifferences
import OctagonNeighbors
import OctagonMetric
import OctagonCountCheck
import OctagonWeightCheck
import FifthLow
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Octagon
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem adj_iff (i j : Fin 132) : (catalog.row i \ catalog.row j).card=1 ↔ j∈neighbors i := by
  change (row i \ row j).card=1 ↔ _
  rw [diff_cert_all,card_map]
  exact near_cert_all i j

theorem metric (i j : Fin 132) : (assoc 8).Reachable (catalog.vertex i) (catalog.vertex j) ∧
    (assoc 8).dist (catalog.vertex i) (catalog.vertex j)=dist i j := by
  apply catalog.calculate_dist (by decide)
  · exact fun x=>(metric_cert_all x).1
  · exact fun x y v adj=>(metric_cert_all x).2.1 y v ((adj_iff y v).mp adj)
  · intro x y ne
    obtain ⟨v,adj,lt⟩:=(metric_cert_all x).2.2 y ne
    exact ⟨v,(adj_iff y v).mpr adj,lt⟩

theorem min_eq (i : Fin 132) (P : Finset (Fin 5)) :
    minimum (catalog.vertex i) (P.map (labels i))=fast i (encode P) := by
  rw [count_cert_all]
  apply catalog.count_at
  intro j
  obtain ⟨reach,dt⟩:=metric i j
  change ( ((assoc 8).Reachable _ _ ∧ (assoc 8).dist _ _=(P.map (labels i)).card) ∧
      row i \ row j=P.map (labels i)) ↔ byte i j=_
  rw [dt,card_map,diff_cert_all,Finset.map_inj,bits_encode]
  have mk : bits (mask i j)=P ↔ mask i j=encode P :=
    ⟨fun e=>by rw [←e,encode_bits],fun e=>by rw [e,bits_encode]⟩
  rw [mk,Fin.ext_iff]
  change (_ ∧ byte i j/32=P.card) ∧ byte i j%32=(encode P).val ↔ _
  have small:=(encode P).isLt
  constructor
  · intro e
    obtain ⟨⟨_,d⟩,m⟩:=e
    omega
  · intro e
    exact ⟨⟨reach,by omega⟩,by omega⟩

theorem weight_eq (i : Fin 132) (P : Finset (Fin 5)) :
    Fifth.minWeight (catalog.vertex i) (P.map (labels i))=weight i P := by
  unfold Fifth.minWeight weight
  rw [BooleanDiff.diff_map]
  apply BooleanDiff.congr_on
  intro A _
  rw [min_eq]

theorem h_eq (i : Fin 132) : (h (catalog.vertex i) (row i):ℤ)=pairWeight i := by
  rw [←Fifth.sum_two (by decide) _ _ (show row i ⊆ (catalog.vertex i).val from fun _ x=>x)]
  simp only [row,powersetCard_map,sum_map,pairWeight]
  apply sum_congr rfl
  intro P _
  exact weight_eq _ _

theorem quintic_eq (i : Fin 132) : Fifth.quintic (catalog.vertex i) (row i)=connectedWeight i := by
  simp only [Fifth.quintic,Fifth.mixed,row,powersetCard_map,sum_map,connectedWeight,weight_eq]
  congr 1
  apply sum_congr rfl
  intro P _
  change Fifth.minWeight _ (P.map (labels i)) * Fifth.minWeight _ ((univ.map (labels i)) \ (P.map (labels i)))=_
  simp only [←Finset.map_sdiff,weight_eq]

theorem upper (T : Tri 8) : Fifth.quintic T T.val ≤
    (if h T T.val=4 then 14 else 0)+(if h T T.val=6 then 2 else 0) := by
  classical
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change Fifth.quintic _ (row i)≤(if h _ (row i)=4 then 14 else 0)+(if h _ (row i)=6 then 2 else 0)
  have h4 : pairWeight i=4 ↔ h (catalog.vertex i) (row i)=4 := by rw [←h_eq];omega
  have h6 : pairWeight i=6 ↔ h (catalog.vertex i) (row i)=6 := by rw [←h_eq];omega
  simpa only [quintic_eq,h4,h6] using weight_cert_all i

end PolygonShell.Octagon
#print axioms PolygonShell.Octagon.upper
