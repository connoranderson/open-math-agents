import DualLinked
import TreeThreeStars

/-! Degree and branch identities in the native triangulation statistics. -/
open Classical Finset OMA.S_mo_511219 AssocFar AssocThird.Tree
namespace AssocDual
variable {n : ℕ}

theorem native_adjacent (T : Tri n) : (conflictPairs T).card=adjacentPairs (graph T) := by
  rw [all_pairs,meetingPairs_card]

theorem native_stars (hn : 3≤n) (T : Tri n) : PolygonShell.tripleClass T 3=branchCount (graph T) := by
  rw [tripleClass_eq,three_contacts_card (graph T) (isTree hn T) (subcubic T)]

theorem incidence_budget (hn : 4≤n) (T : Tri n) :
    (conflictPairs T).card=T.val.card-1+PolygonShell.tripleClass T 3 ∧
    2*PolygonShell.tripleClass T 3≤T.val.card-1 := by
  have h3 : 3≤n:=by omega
  have : Nontrivial (Face T):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [face_count h3];omega)
  have budget:=degree_counts (graph T) (isTree h3 T) (subcubic T)
  rw [←native_adjacent,←native_stars h3,SimpleGraph.edgeFinset_card,edge_count] at budget
  omega

#print axioms native_adjacent
#print axioms native_stars
#print axioms incidence_budget
end AssocDual
