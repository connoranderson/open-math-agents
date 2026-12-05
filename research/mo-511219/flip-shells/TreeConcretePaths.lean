import TreeVertexPaths
import ShapeLookupDefs

open SimpleGraph
namespace AssocThird.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem realizes_three_iff (S : Finset G.edgeSet) :
    realizes G S 3 ↔ ShapeLookup.path3 (family G S) := realizes_three_vertices G S

theorem realizes_four_iff (S : Finset G.edgeSet) :
    realizes G S 4 ↔ ShapeLookup.path4 (family G S) := realizes_four_vertices G S

end AssocThird.Tree

#print axioms AssocThird.Tree.realizes_three_iff
#print axioms AssocThird.Tree.realizes_four_iff
