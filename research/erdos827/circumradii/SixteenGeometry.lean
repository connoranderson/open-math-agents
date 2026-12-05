import SixteenBridge
import EightCounterValues

/-! Sixteen hyperbola points obstruct a rainbow five when no general-position hypothesis is imposed. -/
open Finset Erdos827 EuclideanGeometry
namespace RectangularCircumradii.CounterEight

abbrev Idx := Fin 8 × Bool

noncomputable def parameter (j : Idx) : ℝ := if j.2 then Real.sqrt (x j.1) else -Real.sqrt (x j.1)

theorem parameter_sq (j : Idx) : parameter j ^ 2=x j.1 := by
  obtain ⟨i,b⟩ := j
  cases b <;> simp [parameter,Real.sq_sqrt (x_positive i).le]

theorem parameter_ne (j : Idx) : parameter j≠0 := by
  have pos := x_positive j.1
  rw [← parameter_sq j] at pos
  exact fun h => by simp [h] at pos

theorem parameter_inj : Function.Injective parameter := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have same := congrArg (·^2) e
  rw [parameter_sq,parameter_sq] at same
  have ij : i=j := proper.2.injective same
  subst j
  have pos := Real.sqrt_pos.mpr (x_positive i)
  cases b <;> cases c
  · rfl
  · change -Real.sqrt (x i)=Real.sqrt (x i) at e
    linarith
  · change Real.sqrt (x i) = -Real.sqrt (x i) at e
    linarith
  · rfl

noncomputable def parameters : Finset ℝ := univ.image parameter
noncomputable def points : Finset Plane := parameters.image point

theorem parameters_card : parameters.card=16 := by
  rw [parameters,card_image_of_injective _ parameter_inj]
  simp [Idx]

theorem points_card : points.card=16 := by
  rw [points,card_image_of_injective _ point_injective,parameters_card]

def Repeats : Prop := ∀ g : Fin 5 → Fin 8, ∃ i j : Fin 10, i≠j ∧
  tripleValue (x ∘ g) i=tripleValue (x ∘ g) j

theorem sixteen_bad_of (obstruction : Repeats) (Y : Finset Plane) (sub : Y⊆points) (size : Y.card=5) : ¬ HasDistinctCircumradii Y := by
  classical
  let eqv := Fintype.equivFinOfCardEq (show Fintype.card {y // y∈Y}=5 by simpa using size)
  let v (i : Fin 5) : Plane := (eqv.symm i).val
  have hv (i : Fin 5) : v i∈Y := (eqv.symm i).property
  have rep (i : Fin 5) : ∃ s : Idx, point (parameter s) = v i := by
    obtain ⟨t,ht,eq⟩ := mem_image.mp (sub (hv i))
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact ⟨j,eq⟩
  choose ix repr using rep
  let t (i : Fin 5) := parameter (ix i)
  have ti : Function.Injective t := by
    intro i j e
    apply eqv.symm.injective
    apply Subtype.ext
    exact (repr i).symm.trans ((congrArg point e).trans (repr j))
  have inY (i : Fin 5) : point (t i)∈Y := (repr i).symm ▸ hv i
  obtain ⟨i,j,ne,eq⟩ := obstruction (fun k => (ix k).1)
  apply bad_selection t (fun i => parameter_ne _) ti inY ne
  have xs : (fun i => (t i)^2)=x ∘ (fun i => (ix i).1) := funext fun i => parameter_sq _
  rwa [xs]

theorem sixteen_witness_of (obstruction : Repeats) : ∃ T : Finset ℝ, T.card=16 ∧ (∀ t∈T,t≠0) ∧
    ∀ Y⊆T.image point,Y.card=5 → ¬ HasDistinctCircumradii Y := by
  refine ⟨parameters,parameters_card,?_,sixteen_bad_of obstruction⟩
  intro t ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  exact parameter_ne j

end RectangularCircumradii.CounterEight
