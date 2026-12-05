import HeptagonChart
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Heptagon
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
abbrev Profile := ℕ × ℕ × ℕ × ℕ × ℤ
noncomputable def profile (T : Tri 7) : Profile :=
  (h T T.val,residual T T.val 4,residual T T.val 5,matching T T.val,totalCorrection T T.val)
open HeptagonChart
def numerical (i : Fin 42) : Profile :=
  (chart.edgeCount i (center i),chart.count i (center i) 4,chart.count i (center i) 5,chart.matchingCount i (center i),chart.correctionSum i)
theorem profile_eq (i : Fin 42) : profile (chart.vertex i)=numerical i := by
  change (h _ (chart.face (chart.center i)),residual _ (chart.face (chart.center i)) 4,residual _ (chart.face (chart.center i)) 5,matching _ (chart.face (chart.center i)),totalCorrection _ (chart.row i))=_
  rw [chart.h_eq (by decide),chart.residual_eq,chart.residual_eq,chart.matching_eq (by decide),chart.correction_eq (by decide)]
  rfl
def table : Array Profile := #[(3, 14, 0, 1, 4),(3, 10, 4, 1, 3),(3, 8, 6, 1, 2),(4, 7, 4, 1, 2)]
def classes : Array ℕ := #[0,1,2,1,0,3,1,2,1,3,1,2,0,1,3,3,3,3,3,0,1,1,2,1,0,3,2,1,1,2,1,3,3,0,3,3,3,2,1,3,1,0]
def typeOf (i : Fin 42) := classes[i.val]!
theorem verified : ∀ i : Fin 42,numerical i=table[typeOf i]! := by decide
theorem rows (T : Tri 7) : profile T=(3, 14, 0, 1, 4) ∨ profile T=(3, 10, 4, 1, 3) ∨ profile T=(3, 8, 6, 1, 2) ∨ profile T=(4, 7, 4, 1, 2) := by
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 T
  rw [profile_eq,verified]
  exact (by decide : ∀i : Fin 42,table[typeOf i]! = (3, 14, 0, 1, 4) ∨ table[typeOf i]! = (3, 10, 4, 1, 3) ∨ table[typeOf i]! = (3, 8, 6, 1, 2) ∨ table[typeOf i]! = (4, 7, 4, 1, 2)) i
theorem population (v : Profile) : Set.ncard {T : Tri 7 | profile T=v}=if v=(3, 14, 0, 1, 4) then 7 else if v=(3, 10, 4, 1, 3) then 14 else if v=(3, 8, 6, 1, 2) then 7 else if v=(4, 7, 4, 1, 2) then 14 else 0 := by
  rw [chart.toCatalog.count_at (fun i=>table[typeOf i]! = v) (fun i=>by rw [profile_eq,verified])]
  by_cases hv0 : v=(3, 14, 0, 1, 4)
  · subst v;decide
  by_cases hv1 : v=(3, 10, 4, 1, 3)
  · subst v;decide
  by_cases hv2 : v=(3, 8, 6, 1, 2)
  · subst v;decide
  by_cases hv3 : v=(4, 7, 4, 1, 2)
  · subst v;decide
  simp only [if_neg hv0, if_neg hv1, if_neg hv2, if_neg hv3]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i _ hv
  have entry := (by decide : ∀i : Fin 42,table[typeOf i]! = (3, 14, 0, 1, 4) ∨ table[typeOf i]! = (3, 10, 4, 1, 3) ∨ table[typeOf i]! = (3, 8, 6, 1, 2) ∨ table[typeOf i]! = (4, 7, 4, 1, 2)) i
  grind
theorem supported (T : Tri 7) (k : ℕ) (lo : k≠4) (hi : k≠5) : residual T T.val k=0 := by
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 T
  change residual _ (chart.face (chart.center i)) k=_
  rw [chart.residual_eq]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro j _ ⟨del,rfl⟩
  exact (by decide : ∀i j : Fin 42,lost i j=center i → distance i j=4 ∨ distance i j=5) i j del |>.elim lo hi
#print axioms rows
#print axioms population
#print axioms supported
end PolygonShell.Heptagon
