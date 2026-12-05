import DualLinked
import TreeBudgets
import NativeThirdAll

/-! Combine the metric degree bounds on the triangle dual with counts of its
path and star supports. -/
open Classical Finset OMA.S_mo_511219 AssocFar AssocThird.Tree
namespace PolygonShell
attribute [-instance] crossDec

theorem budget_of_supports {n : ℕ} (hn : 3≤n) (T : Tri n) (rk : 3≤T.val.card)
    (pairCount : (conflictPairs T).card=adjacentPairs (AssocDual.graph T))
    (starCount : tripleClass T 3=branchCount (AssocDual.graph T))
    (tripleCount : 2*tripleClass T 2=totalLayer (AssocDual.graph T) 3)
    (quadCount : 2*fourPaths T=totalLayer (AssocDual.graph T) 4) : TreeBudget T := by
  classical
  let G := AssocDual.graph T
  have tree : G.IsTree := AssocDual.isTree hn T
  have cap : ∀v,G.degree v≤3 := AssocDual.subcubic T
  have edges : G.edgeFinset.card=T.val.card := G.edgeFinset_card.trans (AssocDual.edge_count T)
  have size:=tree.card_edgeFinset
  have nontrivial : 1<Fintype.card (AssocDual.Face T) := by omega
  let : Nontrivial (AssocDual.Face T) := Fintype.one_lt_card_iff_nontrivial.mp nontrivial
  have degrees := degree_counts G tree cap
  have paths := three_edge_paths G tree (by omega) cap
  have t3 := count_three G tree
  have t2 := count_two G tree cap
  have endp := endpoint_bound G tree
  have gen := layer_growth G tree 2 cap (k:=3) (by decide)
  have half (b : branchCount G=0) := layer_growth G tree 1 (cap_two_of_no_branch G cap b) (k:=3) (by decide)
  change (conflictPairs T).card=adjacentPairs G at pairCount
  change tripleClass T 3=branchCount G at starCount
  change 2*tripleClass T 2=totalLayer G 3 at tripleCount
  change 2*fourPaths T=totalLayer G 4 at quadCount
  change totalLayer G 4≤2*totalLayer G 3 at gen
  rw [←t3,←tripleCount] at paths
  push_cast at paths
  refine ⟨by omega,by omega,by omega,?_,by omega,?_⟩
  · rw [edges] at endp
    omega
  · intro zero
    have h := half (by omega)
    change totalLayer G 4≤1*totalLayer G 3 at h
    omega

attribute [instance] crossDec
end PolygonShell
#print axioms PolygonShell.budget_of_supports
