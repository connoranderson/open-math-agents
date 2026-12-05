import Mathlib
open Finset
namespace JohnsonNine
def downward (F : Finset (Finset (Fin 9))) : Prop :=
  ∀ T∈F, ∀ i : Fin 8, i.succ∈T → i.castSucc∉T → insert i.castSucc (T.erase i.succ) ∈ F

def internal (F : Finset (Finset (Fin 9))) : ℕ :=
  ∑ T ∈ F, (F.filter (fun U => (T∩U).card=2)).card

def tetrahedra (F : Finset (Finset (Fin 9))) : ℕ :=
  (((univ : Finset (Fin 9)).powersetCard 4).filter (fun Q => Q.powersetCard 3 ⊆ F)).card

end JohnsonNine
