import SupportCompression
import ShapeLookup
open Finset
namespace ShapeLookup
variable {α : Type*} [DecidableEq α]
theorem three_any (M : Finset (Finset α)) (edges : ∀p∈M,p.card=2) (size : M.card=3) :
    meetCount M=2 ↔ path3 M := by
  by_cases bound : (M.biUnion id).card≤5
  · obtain ⟨N,ne,sz,c,_,p,_⟩:=compressed M edges bound
    rw [←c,←p]
    exact three N ne (sz.trans size)
  · exact ⟨fun h=>(bound (triple_vertices M edges size (by omega))).elim,fun p=>(bound (support3 M p)).elim⟩

theorem four_any (M : Finset (Finset α)) (edges : ∀p∈M,p.card=2) (size : M.card=4) :
    linked M ∧ meetCount M=3 ↔ path4 M := by
  by_cases bound : (M.biUnion id).card≤5
  · obtain ⟨N,ne,sz,c,l,_,p⟩:=compressed M edges bound
    rw [←c,←l,←p]
    exact four N ne (sz.trans size)
  · exact ⟨fun h=>(bound ((linked_vertices M edges h.1).trans (by omega))).elim,fun p=>(bound (support4 M p)).elim⟩

end ShapeLookup
#print axioms ShapeLookup.three_any
#print axioms ShapeLookup.four_any
