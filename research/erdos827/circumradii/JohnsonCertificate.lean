import JohnsonSelection
import JohnsonTetraWeight
import Erdos827Bound.JohnsonCounts
open Finset JohnsonTable
namespace JohnsonNine
theorem finite_shifted {F : Finset (Finset (Fin 9))}
    (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3) (hd : downward F) (hq : 18 ≤ tetrahedra F) :
    108*(84-F.card)+29*(internal F) ≤ 522*F.card := by
  rw [table_card hF,table_internal hF hd]
  exact selection_bound hd (by rwa [← table_tetrahedra hF hd])
end JohnsonNine
