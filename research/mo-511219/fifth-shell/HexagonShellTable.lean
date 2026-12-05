import HexagonChart
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Hexagon
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
abbrev Profile := ℕ × ℕ × ℕ
noncomputable def profile (T : Tri 6) : Profile :=
  (h T T.val,residual T T.val 3,residual T T.val 4)
open HexagonChart
def numerical (i : Fin 14) : Profile :=
  (chart.edgeCount i (center i),chart.count i (center i) 3,chart.count i (center i) 4)
theorem profile_eq (i : Fin 14) : profile (chart.vertex i)=numerical i := by
  change (h _ (chart.face (chart.center i)),residual _ (chart.face (chart.center i)) 3,residual _ (chart.face (chart.center i)) 4)=_
  rw [chart.h_eq (by decide),chart.residual_eq,chart.residual_eq]
  rfl
def table : Array Profile := #[(2, 5, 0),(2, 4, 1),(3, 3, 1)]
def classes : Array ℕ := #[0,1,1,0,2,0,1,0,1,1,0,2,1,0]
def typeOf (i : Fin 14) := classes[i.val]!
theorem verified : ∀ i : Fin 14,numerical i=table[typeOf i]! := by decide
theorem rows (T : Tri 6) : profile T=(2, 5, 0) ∨ profile T=(2, 4, 1) ∨ profile T=(3, 3, 1) := by
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 T
  rw [profile_eq,verified]
  exact (by decide : ∀i : Fin 14,table[typeOf i]! = (2, 5, 0) ∨ table[typeOf i]! = (2, 4, 1) ∨ table[typeOf i]! = (3, 3, 1)) i
theorem population (v : Profile) : Set.ncard {T : Tri 6 | profile T=v}=if v=(2, 5, 0) then 6 else if v=(2, 4, 1) then 6 else if v=(3, 3, 1) then 2 else 0 := by
  rw [chart.toCatalog.count_at (fun i=>table[typeOf i]! = v) (fun i=>by rw [profile_eq,verified])]
  by_cases hv0 : v=(2, 5, 0)
  · subst v;decide
  by_cases hv1 : v=(2, 4, 1)
  · subst v;decide
  by_cases hv2 : v=(3, 3, 1)
  · subst v;decide
  simp only [if_neg hv0, if_neg hv1, if_neg hv2]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i _ hv
  have entry := (by decide : ∀i : Fin 14,table[typeOf i]! = (2, 5, 0) ∨ table[typeOf i]! = (2, 4, 1) ∨ table[typeOf i]! = (3, 3, 1)) i
  grind
theorem supported (T : Tri 6) (k : ℕ) (lo : k≠3) (hi : k≠4) : residual T T.val k=0 := by
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 T
  change residual _ (chart.face (chart.center i)) k=_
  rw [chart.residual_eq]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro j _ ⟨del,rfl⟩
  exact (by decide : ∀i j : Fin 14,lost i j=center i → distance i j=3 ∨ distance i j=4) i j del |>.elim lo hi
#print axioms rows
#print axioms population
#print axioms supported
end PolygonShell.Hexagon
