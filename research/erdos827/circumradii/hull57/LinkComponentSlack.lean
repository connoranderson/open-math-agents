import Mathlib

/-! Loss of one apical partner when a connected radius component meets the cut. -/

open Finset SimpleGraph

namespace HullFiftySeven

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Removing vertices from inside a connected component forces a strict edge
budget for the allowed partners in every link of maximum degree two. -/
theorem component_slack (cap : ∀ v, G.degree v ≤ 2) (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) (path : G.Reachable u v) :
    1 + (G.induce (S : Set V)).edgeFinset.card ≤ S.card := by
  classical
  let X : Set V := ↑S
  let H := G.induce X
  obtain ⟨w⟩ := path
  obtain ⟨d,_,din,dout⟩ := w.exists_boundary_dart X hu hv
  let x : X := ⟨d.fst,din⟩
  have deg (y : X) : H.degree y = (G.neighborFinset y.val ∩ S).card := by
    have eq := congrArg card (G.map_neighborFinset_induce (s:=X) y)
    simp only [card_map, card_neighborFinset_eq_degree] at eq
    convert! eq using 1
    · exact congrArg (fun I : Fintype (H.neighborSet y) => @SimpleGraph.degree _ H y I)
        (Subsingleton.elim _ _)
    · congr 1
      ext z
      simp [X]
  have allCap (y : X) : H.degree y ≤ 2 := by
    rw [deg]
    exact (card_le_card inter_subset_left).trans (by simpa using cap y.val)
  have strict : H.degree x < 2 := by
    rw [deg]
    apply lt_of_lt_of_le _ (by simpa using cap x.val)
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨inter_subset_left,fun eq => dout ?_⟩
    have mem : d.snd ∈ G.neighborFinset x.val := by exact (G.mem_neighborFinset _ _).mpr d.adj
    rw [←eq] at mem
    exact (mem_inter.mp mem).2
  have small := Finset.sum_lt_sum (s:=univ) (g:=fun _ : X => 2)
    (fun y _ => allCap y) ⟨x,mem_univ _,strict⟩
  rw [H.sum_degrees_eq_twice_card_edges] at small
  simp [X] at small
  change 1+H.edgeFinset.card≤S.card
  omega

end HullFiftySeven

#print axioms HullFiftySeven.component_slack
