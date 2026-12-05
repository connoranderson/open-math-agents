import FourthSmallPolygons
import SecondShellAll

open Finset OMA.S_mo_511219
namespace PolygonShell

/-- A shortest flip sequence visits each smaller distance from its root. -/
theorem shell_pos_downward {n j k : ℕ} (T : Tri n) (le : j≤k) (pos : 0<s n T k) :
    0<s n T j := by
  classical
  unfold s at pos ⊢
  obtain ⟨U,reach,dist⟩:=Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨p,hp⟩:=reach.exists_walk_length_eq_dist
  have sub:=SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take j)
  rw [p.take_length,inf_eq_left.mpr (by omega : j≤p.length)] at sub
  let _ : Finite (Tri n) := by unfold Tri;infer_instance
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  exact ⟨p.getVert j,(p.take j).reachable,sub.symm⟩

theorem fourth_empty_small {n : ℕ} (hn : 3≤n) (hi : n≤5) (T : Tri n) :
    s n T 4=0 := by
  have rank:=AssocEnum.size_tri (by omega : 2≤n) T
  have third:=AssocFar.third_shell_bound (by omega : 2≤n) T
  rw [powersetCard_eq_empty.mpr (by omega : T.val.card<3)] at third
  simp only [sum_empty] at third
  by_contra! pos
  have := shell_pos_downward T (by decide : 3≤4) (by omega)
  omega

/-- A fan has a polygon vertex incident to every one of its internal diagonals. -/
def IsFanRoot {n : ℕ} (T : Tri n) : Prop :=
  ∃v : Fin n,∀d∈T.val,d.1=v ∨ d.2=v

theorem hexagon_fourth_equality (T : Tri 6) :
    s 6 T 3*s 6 T 5=(s 6 T 4)^2 ↔ IsFanRoot T := by
  obtain ⟨i,rfl⟩:=HexagonChart.chart.vertex_bijective.2 T
  simp only [HexagonChart.chart.shell_eq]
  exact (by decide : ∀ j : Fin 14,
    HexagonChart.chart.shellCount j 3 * HexagonChart.chart.shellCount j 5 =
      (HexagonChart.chart.shellCount j 4)^2 ↔
    ∃v : Fin 6,∀d∈HexagonChart.row j,d.1=v ∨ d.2=v) i

theorem hexagon_fan_count :
    Set.ncard {T : Tri 6 | IsFanRoot T}=6 := by
  classical
  let A:=HexagonChart.chart
  let F : Finset (Fin 14) := univ.filter (fun i=>∃v : Fin 6,∀d∈HexagonChart.row i,d.1=v ∨ d.2=v)
  have cnt : F.card=6 := by
    change (univ.filter (fun i=>∃v : Fin 6,∀d∈HexagonChart.row i,d.1=v ∨ d.2=v)).card=6
    decide
  have bij := A.vertex_bijective
  have eq : {T : Tri 6 | IsFanRoot T}=A.vertex '' (↑F:Set (Fin 14)) := by
    ext T
    obtain ⟨i,rfl⟩:=bij.2 T
    rw [Set.mem_image]
    change IsFanRoot (A.vertex i) ↔ ∃j∈(↑F:Set (Fin 14)),A.vertex j=A.vertex i
    simp only [bij.1.eq_iff,exists_eq_right,Finset.mem_coe,F,mem_filter,mem_univ,true_and]
    rfl
  rw [eq,Set.ncard_image_of_injective _ bij.1,Set.ncard_coe_finset,cnt]

end PolygonShell
#print axioms PolygonShell.hexagon_fourth_equality
#print axioms PolygonShell.hexagon_fan_count
