import DualDegreeCounts
import FifthWeights

open Classical Finset SimpleGraph OMA.S_mo_511219
namespace AssocDual

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeLinked_univ (conn : G.Preconnected) (nonempty : Nonempty G.edgeSet) :
    edgeLinked G (univ : Finset G.edgeSet) := by
  classical
  refine ⟨univ_nonempty_iff.mpr nonempty, ?_⟩
  intro L R cover disjoint lne rne
  by_contra no
  have separate (e) (el : e ∈ L) (f) (fr : f ∈ R) {v : V} (ve : v ∈ e.val) (vf : v ∈ f.val) : False := by
    have ne : e ≠ f := fun eq => Finset.disjoint_left.mp disjoint el (eq ▸ fr)
    exact no ⟨e, el, f, fr, lineGraph_adj_iff_exists.mpr ⟨ne, v, ve, vf⟩⟩
  let marked (v : V) := ∃ e ∈ L, v ∈ e.val
  have step {v w} (edge : G.Adj v w) (mark : marked v) : marked w := by
    let d : G.edgeSet := ⟨s(v,w), G.mem_edgeSet.mpr edge⟩
    have lr : d ∈ L ∪ R := cover ▸ mem_univ d
    rcases mem_union.mp lr with inL | inR
    · exact ⟨d,inL,Sym2.mem_mk_right v w⟩
    · obtain ⟨e,el,ve⟩ := mark
      exact (separate e el d inR ve (Sym2.mem_mk_left v w)).elim
  have propagate {u v : V} (p : G.Walk u v) (mark : marked u) : marked v := by
    induction p with
    | nil => exact mark
    | cons edge tail ih => exact ih (step edge mark)
  obtain ⟨e,el⟩ := lne
  obtain ⟨f,fr⟩ := rne
  let v := e.val.out.1
  let w := f.val.out.1
  obtain ⟨p⟩ := conn v w
  obtain ⟨d,dl,wd⟩ := propagate p ⟨e,el,Sym2.out_fst_mem _⟩
  exact separate d dl f fr wd (Sym2.out_fst_mem _)

theorem linked_all {n : ℕ} (hn : 4 ≤ n) (T : Tri n) : AssocCuts.linked T T.val := by
  classical
  rw [← all_edges T, linked_of_edges]
  apply edgeLinked_univ _ (isTree (by omega) T).connected.preconnected
  exact Fintype.card_pos_iff.mp (by rw [edge_count, AssocEnum.size_tri (by omega)]; omega)

noncomputable def treeClass (k j : ℕ) : Finset (Finset G.edgeSet) :=
  (univ.powersetCard k).filter (fun S => edgeLinked G S ∧ (meetingPairs G S).card = j)

theorem class_eq {n : ℕ} (T : Tri n) (k j : ℕ) :
    PolygonShell.Fifth.connectedClass T k j = (treeClass (graph T) k j).card := by
  classical
  rw [PolygonShell.Fifth.connectedClass, ←all_edges T, powersetCard_map]
  simp only [treeClass, filter_map, card_map]
  apply congrArg Finset.card
  apply filter_congr
  intro S _
  change (AssocCuts.linked T (S.map (back T)) ∧ PolygonShell.h T (S.map (back T)) = j) ↔ _
  rw [linked_of_edges, h_of_edges]

end AssocDual

#print axioms AssocDual.linked_all
#print axioms AssocDual.class_eq
