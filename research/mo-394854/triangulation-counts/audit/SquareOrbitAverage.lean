import Mathlib

namespace SquarePyramid

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Number of fixed characters of the reflection `x ↦ t - x`. -/
noncomputable def doubleFiber (t : A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : A => a + a = t)).card

theorem doubleFiber_eq_zeroFiber (b : A) :
    doubleFiber (b + b) = doubleFiber (0 : A) := by
  classical
  unfold doubleFiber
  refine Finset.card_bij' (fun x _ => x - b) (fun x _ => x + b) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    calc
      (x-b)+(x-b) = (x+x)-(b+b) := by abel
      _ = 0 := by rw [hx, sub_self]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    calc
      (x+b)+(x+b) = (x+x)+(b+b) := by abel
      _ = b+b := by rw [hx, zero_add]
  · intro x hx
    exact sub_add_cancel x b
  · intro x hx
    exact add_sub_cancel_right x b

theorem sum_doubleFiber :
    ∑ t : A, doubleFiber t = Fintype.card A := by
  classical
  simpa [doubleFiber] using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset A))
    (f := fun a : A => a+a) (fun x _ => Finset.mem_univ (x+x))).symm

theorem sum_doubleFiber_sq :
    ∑ t : A, doubleFiber t ^ 2 = Fintype.card A * doubleFiber (0 : A) := by
  classical
  calc
    _ = ∑ t : A, doubleFiber t * doubleFiber (0 : A) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : ∃ b : A, b+b=t
      · obtain ⟨b,rfl⟩ := h
        rw [doubleFiber_eq_zeroFiber, pow_two]
      · have he : (Finset.univ.filter (fun a : A => a+a=t))=∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro a _ ha
          exact h ⟨a,ha⟩
        have ht : doubleFiber t=0 := by simp [doubleFiber, he]
        simp [ht]
    _ = _ := by rw [← Finset.sum_mul, sum_doubleFiber]

/-- Eight times the sum of the square-symmetry orbit counts of two characters.
The summand is the total fixed-point count of the eight square symmetries
when the character of the homogeneous base coordinate equals `t`. -/
theorem square_orbit_numerator :
    (∑ t : A, (Fintype.card A + doubleFiber t) * (Fintype.card A + doubleFiber t + 2)) =
      Fintype.card A * (Fintype.card A ^ 2 + 4 * Fintype.card A + 2 + doubleFiber (0 : A)) := by
  classical
  let k := Fintype.card A
  change (∑ t : A, (k+doubleFiber t)*(k+doubleFiber t+2)) = k*(k^2+4*k+2+doubleFiber (0 : A))
  calc
    _ = ∑ t : A, ((k^2+2*k) + (2*k+2)*doubleFiber t + doubleFiber t^2) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_doubleFiber, sum_doubleFiber_sq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [k]
      ring

#print axioms square_orbit_numerator

end SquarePyramid
