import Erdos827Bound.JohnsonRows
open Finset JohnsonTable
namespace JohnsonNine

theorem table_sum {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3)
    (g : Finset (Fin 9) → ℕ) :
    (∑ T∈F,g T) = ∑ i : Fin 84, if tri i∈F then g (tri i) else 0 := by
  classical
  have he : (univ.image tri).filter (·∈F)=F := by
    rw [enum_all];ext T;simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hF h
  calc _ = ∑ T∈(univ.image tri).filter (·∈F),g T := by rw [he]
       _ = _ := by rw [sum_filter,sum_image];exact enum_injective.injOn

theorem table_card {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3) :
    F.card = ∑ i : Fin 84, if tri i∈F then 1 else 0 := by simpa using table_sum hF (fun _ => 1)

end JohnsonNine
