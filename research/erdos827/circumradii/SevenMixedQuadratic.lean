import SevenMixed13
import Erdos827Bound.EvenConic

/-! General-position rectangular-hyperbola transport for sign-sensitive multiplicity bounds. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine GPMagnitude
namespace SharpHyperbola.Mixed

theorem quadratic_of_parameter {n L : ℕ} (bound : ∀ T : Finset ℝ, (∀t∈T,t≠0) →
    NoFourConcyclic (T.image point : Set Plane) → n≤T.card → L≤(distinctFives (T.image point)).card) :
    QuadraticAt n L := by
  classical
  apply quadratic_of_standard_at
  intro S gp sz curve
  let first := fun p : Plane => p 0
  let T := S.image first
  have ident : T.image point=S := by
    ext p
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      rwa [show point (first q)=q from ConicGrowth.point_coord (curve q hq)]
    · intro hp
      rw [←ConicGrowth.point_coord (curve _ hp)]
      exact mem_image_of_mem _ (mem_image_of_mem first hp)
  have pi : Function.Injective point := fun a b eq => congrArg (fun p : Plane => p 0) eq
  have card : T.card=S.card := by rw [←ident,card_image_of_injective _ pi]
  have nz : ∀t∈T,t≠0 := by
    intro t ht eq
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have con := curve q hq
    change q 0=0 at eq
    simp [eq] at con
  have mat := bound T nz (ident.symm ▸ gp.2) (card.symm ▸ sz)
  rwa [ident] at mat

theorem quadratic13 : QuadraticAt 13 16 := quadratic_of_parameter thirteen

end SharpHyperbola.Mixed
