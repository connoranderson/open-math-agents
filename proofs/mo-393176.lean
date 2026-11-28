import OMAStatements.S_mo_393176

/-! A sum of m products of pairs of linear forms factors through 2m linear coordinates. The sum of n squares has nondegenerate polar form and requires 2m ≥ n. In dimension five its product rank is exactly three. -/

namespace OMA.S_mo_393176
open MvPolynomial Finset

noncomputable def squares (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, (X i)^2

lemma squares_homogeneous (n : ℕ) : (squares n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

/-- The linear factors must together separate points. Indeed, at any vector
where all the factors vanish, every partial derivative of their quadratic
sum vanishes. The gradient of the sum of squares is twice the vector. -/
lemma squares_rank_bound {n m : ℕ} (a : Fin m → Fin 2 → Fin n → ℂ)
    (h : squares n = ∑ t, linear (a t 0)*linear (a t 1)) : n ≤ m*2 := by
  classical
  let T : (Fin n → ℂ) →ₗ[ℂ] ((Fin m × Fin 2) → ℂ) := {
    toFun := fun v s => ∑ i, a s.1 s.2 i*v i
    map_add' := by intro v w; funext s; simp [mul_add, sum_add_distrib]
    map_smul' := by intro c v; funext s; simp [Finset.mul_sum,mul_left_comm] }
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hz (t : Fin m) (j : Fin 2) : eval v (linear (a t j))=0 := by
      simpa [linear,T] using congrFun hv (t,j)
    funext i
    change v i=0
    have hs : pderiv i (squares n)=2*X i := by
      change pderiv i (∑ j : Fin n, (X j)^2 : MvPolynomial (Fin n) ℂ) = _
      rw [map_sum,sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have hh := congrArg (fun P : MvPolynomial (Fin n) ℂ => eval v (pderiv i P)) h
    simp only [hs,map_mul,eval_X,map_ofNat,map_sum,pderiv_mul,map_add,hz,
      zero_mul,mul_zero,add_zero,sum_const_zero] at hh
    linear_combination hh/2
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- Three products suffice for this example, so the rank obstruction is sharp. -/
lemma five_squares_three_products :
    let x := (X : Fin 5 → MvPolynomial (Fin 5) ℂ)
    squares 5 = (x 0 + C Complex.I*x 1)*(x 0-C Complex.I*x 1) +
      (x 2+C Complex.I*x 3)*(x 2-C Complex.I*x 3) + x 4*x 4 := by
  have pair (p q : MvPolynomial (Fin 5) ℂ) : p^2+q^2=(p+C Complex.I*q)*(p-C Complex.I*q) := by
    calc
      _ = p^2-(C Complex.I*q)^2 := by rw [mul_pow,← map_pow,Complex.I_sq]; simp
      _ = _ := by ring
  dsimp only
  rw [← pair,← pair]
  simp [squares,Fin.sum_univ_succ]
  ring

end OMA.S_mo_393176

open OMA.S_mo_393176 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393176.main) := by
  intro h
  obtain ⟨a,ha⟩ := h 5 2 (by decide) (by decide) (squares 5) (squares_homogeneous 5)
  have hdim : count 5 2=2 := by decide
  have h' := squares_rank_bound a (by simpa only [Fin.prod_univ_two] using ha)
  omega
