import PaschValues
import PaschClash

/-! Every five labels have two triples with equal circumradius expressions. -/
namespace RectangularCircumradii.Pasch12

set_option maxHeartbeats 0
set_option maxRecDepth 10000
def colorTriple (g : Fin 5 → Fin 6) (i : Fin 10) : Nat :=
  color (g (firstIndex i)) (g (middleIndex i)) (g (lastIndex i))

theorem repeat_triple (x : Fin 6 → ℝ)
    (e1 : F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 5))
    (e2 : F (x 0) (x 1) (x 4) = F (x 1) (x 3) (x 5))
    (e3 : F (x 0) (x 1) (x 4) = F (x 2) (x 3) (x 4))
    (g : Fin 5 → Fin 6) : ∃ i j : Fin 10, i≠j ∧ tripleValue (x ∘ g) i=tripleValue (x ∘ g) j := by
  have neg : ¬ Function.Injective (colorTriple g) := by
    intro inj
    apply clash (g 0) (g 1) (g 2) (g 3) (g 4)
    apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have hk (a : Fin 10) : (tags (g 0) (g 1) (g 2) (g 3) (g 4)).get a = colorTriple g a := by fin_cases a <;> rfl
    exact inj ((hk i).symm.trans (eq.trans (hk j)))
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp neg
  refine ⟨i,j,ne,?_⟩
  change F (x _) (x _) (x _) = F (x _) (x _) (x _)
  rw [color_sound x e1 e2 e3,color_sound x e1 e2 e3]
  exact congrArg (classValue x) e


end RectangularCircumradii.Pasch12
