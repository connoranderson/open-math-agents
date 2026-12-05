import HyperbolaPosition
import GeometryBridge

/-! Equal triangle values in an ordered selection give a geometric obstruction. -/
open Finset Erdos827 EuclideanGeometry
namespace RectangularCircumradii.CounterEight

theorem bad_selection (v : Fin 5 → ℝ) (nz : ∀ i, v i≠0) (vi : Function.Injective v)
    {Y : Finset Plane} (inY : ∀ i,point (v i) ∈ Y)
    {a b : Fin 10} (ne : a≠b)
    (eq : tripleValue (fun i => (v i)^2) a=tripleValue (fun i => (v i)^2) b) :
    ¬ HasDistinctCircumradii Y := by
  classical
  let P : Fin 5 ↪ Plane := ⟨fun i => point (v i),point_injective.comp vi⟩
  let tri (j : Fin 10) := (tripleIndex j).map P
  have sub (j : Fin 10) : tri j ⊆ Y := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact inY i
  have card (j : Fin 10) : (tri j).card=3 := by
    rw [show tri j=(tripleIndex j).map P from rfl,card_map]
    decide +revert
  have inj : Function.Injective tripleIndex := by decide +kernel
  have tri_ne : tri a≠tri b := fun h => ne (inj (map_injective P h))
  have circle (j : Fin 10) :
      OnCircleOfRadius (tri j) (Real.sqrt (tripleValue (fun i => (v i)^2) j / 4)) := by
    let i := firstIndex j
    let k := middleIndex j
    let l := lastIndex j
    have f := four_radiusSq_eq_F (nz i) (nz k) (nz l)
    change OnCircleOfRadius (tri j) (Real.sqrt (F (v i^2) (v k^2) (v l^2)/4))
    rw [← f,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ)≠0)]
    obtain ⟨hi,hk,hl⟩ := three_distances (nz i) (nz k) (nz l)
    refine ⟨center (v i) (v k) (v l),?_⟩
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    change z∈({i,k,l}:Finset (Fin 5)) at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  intro rainbow
  apply rainbow (tri a) (sub a) (tri b) (sub b) (card a) (card b) tri_ne _ (circle a)
  rw [eq]
  exact circle b

end RectangularCircumradii.CounterEight
