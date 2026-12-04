import SquareOrbitAverage

namespace SquarePyramid

variable {A : Type*} [AddCommGroup A] [Fintype A]

noncomputable def mark (a b : A) : ℕ := by
  classical
  exact if a=b then 1 else 0

private noncomputable def agree (a b : A × A) : ℕ := by
  classical
  exact if a=b then 1 else 0

/-- Sum of fixed-point indicators of all eight affine symmetries of a square. -/
noncomputable def fixedIndicators (t x y : A) : ℕ :=
  agree (x,y) (x,y) + agree (t-x,y) (x,y) + agree (x,t-y) (x,y) +
  agree (t-x,t-y) (x,y) + agree (y,x) (x,y) + agree (t-y,x) (x,y) +
  agree (y,t-x) (x,y) + agree (t-y,t-x) (x,y)

omit [Fintype A] in
private theorem fixedIndicators_eq (t x y : A) :
    fixedIndicators t x y = 1 + mark (t-x) x + mark (t-y) y +
      mark (t-x) x * mark (t-y) y + mark y x +
      (2 * mark (t-x) x) * mark y x + mark y (t-x) := by
  classical
  have u : t-y=x ↔ y=t-x := by
    constructor <;> intro h <;> abel_nf at h ⊢ <;> grind
  by_cases eq : y=x
  · subst y
    by_cases hx : t-x=x <;> simp [fixedIndicators, agree, mark, hx, Ne.symm]
  · have nexy : x≠y := Ne.symm eq
    have anti : (t-y=x ∧ t-x=y) ↔ y=t-x := by
      rw [u, (eq_comm : t-x=y ↔ y=t-x), and_self]
    simp only [fixedIndicators, agree, mark, Prod.mk.injEq, and_true,
      true_and, anti, eq, nexy, and_false, false_and, if_false, if_true, Nat.mul_zero, Nat.add_zero]
    by_cases hx : t-x=x <;> by_cases hy : t-y=y <;> simp [hx, hy]

omit [AddCommGroup A] in
private theorem sum_mark (b : A) : ∑ a : A, mark a b = 1 := by
  classical
  simp [mark]

private theorem sum_reflection (t : A) : ∑ a : A, mark (t-a) a = doubleFiber t := by
  classical
  have he (a : A) : t-a=a ↔ a+a=t := by rw [sub_eq_iff_eq_add, eq_comm]
  simp [mark, doubleFiber, he, Finset.sum_boole]

theorem fixedIndicators_at_height (t : A) :
    ∑ x : A, ∑ y : A, fixedIndicators t x y =
      (Fintype.card A + doubleFiber t) * (Fintype.card A + doubleFiber t + 2) := by
  classical
  simp only [fixedIndicators_eq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mark, sum_reflection,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_one, ← Finset.sum_mul]
  norm_cast
  ring

theorem square_fixed_point_total :
    ∑ t : A, ∑ x : A, ∑ y : A, fixedIndicators t x y =
      Fintype.card A*(Fintype.card A^2+4*Fintype.card A+2+doubleFiber (0 : A)) := by
  simp_rw [fixedIndicators_at_height]
  exact square_orbit_numerator

#print axioms square_fixed_point_total

end SquarePyramid
