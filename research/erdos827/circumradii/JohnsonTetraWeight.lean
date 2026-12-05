import JohnsonTetraBase
import Erdos827Bound.JohnsonCard

open Finset JohnsonTable
namespace JohnsonNine

theorem table_tetrahedra {F : Finset (Finset (Fin 9))}
    (hF : F ⊆ (univ : Finset (Fin 9)).powersetCard 3) (hd : downward F) :
    tetrahedra F = ∑ i : Fin 84, if tri i∈F then rows[i.val]!.quads else 0 := by
  rw [tetrahedra_as_minimum hF hd]
  change (∑ T∈F, (before T).card) = _
  rw [table_sum hF]
  simp_rw [table_before]


end JohnsonNine
