import HyperbolaGeometry
import FiveCollision
import FormalConjectures.ErdosProblems.«827»

namespace RectangularCircumradii
open Erdos827

def firstIndex : Fin 10 → Fin 5 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]
def middleIndex : Fin 10 → Fin 5 := ![1, 1, 1, 2, 2, 3, 2, 2, 3, 3]
def lastIndex : Fin 10 → Fin 5 := ![2, 3, 4, 3, 4, 4, 3, 4, 4, 4]
def tripleIndex (j : Fin 10) : Finset (Fin 5) := {firstIndex j, middleIndex j, lastIndex j}

private theorem triple_order (j : Fin 10) : firstIndex j < middleIndex j ∧ middleIndex j < lastIndex j := by
  decide +revert

private theorem triple_complete (s : Finset (Fin 5)) (hs : s.card=3) : ∃ i, s=tripleIndex i := by
  decide +revert

noncomputable def tripleValue (x : Fin 5 → ℝ) (i : Fin 10) : ℝ :=
  F (x (firstIndex i)) (x (middleIndex i)) (x (lastIndex i))

theorem injective_tripleValue (x : Fin 5 → ℝ) (h : FiveGood x) : Function.Injective (tripleValue x) := by
  let L : List ℝ := [F (x 0) (x 1) (x 2), F (x 0) (x 1) (x 3), F (x 0) (x 1) (x 4), F (x 0) (x 2) (x 3), F (x 0) (x 2) (x 4), F (x 0) (x 3) (x 4), F (x 1) (x 2) (x 3), F (x 1) (x 2) (x 4), F (x 1) (x 3) (x 4), F (x 2) (x 3) (x 4)]
  have hn : L.Nodup := h
  have he (i : Fin 10) : L.get i = tripleValue x i := by fin_cases i <;> rfl
  intro i j hij
  exact (List.nodup_iff_injective_get.mp hn) ((he i).trans (hij.trans (he j).symm))

theorem squared_parameters_good (t : Fin 5 → ℝ) (nonzero : ∀ i, t i ≠ 0)
    (distinct : Function.Injective t) (good : FiveGood (fun i => t i^2)) :
    Erdos827.HasDistinctCircumradii (Finset.univ.image (fun i => point (t i))) := by
  classical
  let pts (i : Fin 5) := point (t i)
  have pinj : Function.Injective pts := by
    intro i j eq
    exact distinct (congrArg (fun (v : Plane) => v 0) eq)
  have repr (S : Finset Plane) (sub : S ⊆ Finset.univ.image pts) (card : S.card=3) :
      ∃ u, S=(tripleIndex u).image pts := by
    let pre := Finset.univ.filter fun i => pts i ∈ S
    have him : pre.image pts = S := by
      ext v
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hi).2
      · intro hv
        obtain ⟨i,hi,hiv⟩ := Finset.mem_image.mp (sub hv)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,hiv ▸ hv⟩, hiv⟩
    obtain ⟨i,eq⟩ := triple_complete pre (by rw [← Finset.card_image_of_injective pre pinj,him,card])
    exact ⟨i,him.symm.trans (congrArg (Finset.image pts) eq)⟩
  have rad (i : Fin 10) (r : ℝ) (onC : OnCircleOfRadius ((tripleIndex i).image pts) r) :
      4*r^2 = tripleValue (fun j => t j^2) i := by
    obtain ⟨o,ho⟩ := onC
    have ord := triple_order i
    apply radius_sq_eq_F (nonzero _) (nonzero _) (nonzero _) (distinct.ne ord.1.ne)
      (distinct.ne (ord.1.trans ord.2).ne) (distinct.ne ord.2.ne) o
    all_goals apply ho; apply Finset.mem_image_of_mem; simp [tripleIndex]
  intro S hS T hT h3 k3 hne r hs ht
  obtain ⟨i,rfl⟩ := repr S hS h3
  obtain ⟨j,rfl⟩ := repr T hT k3
  have eq := injective_tripleValue _ good ((rad i r hs).symm.trans (rad j r ht))
  exact hne (congrArg (fun k => (tripleIndex k).image pts) eq)

end RectangularCircumradii
#print axioms RectangularCircumradii.squared_parameters_good
