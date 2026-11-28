import OMAStatements.S_mo_301954

/-!
# An integer specialization for all maximal minors

Assign distinct prime tags to the variables and encode a multi-index by the
product of the corresponding prime powers. For a degree-D index a, multiply
the sum of the first n powers of its code by the product of D!/aᵢ!. The
derivative coefficient (aᵢ+1) cancels the shift of this factorial scale. The
specialized matrix is a product of a Vandermonde matrix in the tags, a
transposed Vandermonde matrix in the column codes, and a diagonal matrix
with positive entries.

Darij Grinberg's comments on the original question give a different approach
using the lexicographically leading monomial.
Source: https://mathoverflow.net/questions/301954
-/

namespace OMA.S_mo_301954

open Finset Matrix MvPolynomial

private noncomputable def tag {n : ℕ} (i : Fin n) := Nat.nth Nat.Prime i.val

private lemma tag_prime {n : ℕ} (i : Fin n) : (tag i).Prime := Nat.prime_nth_prime _
private lemma tag_injective (n : ℕ) : Function.Injective (@tag n) := by
  intro i j h
  exact Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)

private noncomputable def code {n : ℕ} (a : Fin n → ℕ) : ℕ := ∏ i, tag i ^ a i

private lemma code_injective (n : ℕ) : Function.Injective (@code n) := by
  classical
  have retrieve (a : Fin n → ℕ) (i : Fin n) : (code a).factorization (tag i) = a i := by
    unfold code
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (tag_prime j).ne_zero)]
    simp_rw [(tag_prime _).factorization_pow, Finsupp.single_apply, (tag_injective n).eq_iff]
    simp
  intro a b hab
  funext i
  rw [← retrieve a i, ← retrieve b i, hab]

private lemma code_raise {n d : ℕ} (a : MultiIndex n d) (i : Fin n) :
    code (raiseIndex a i).val = tag i * code a.val := by
  classical
  change (∏ j, tag j ^ (a.val j + (if j=i then 1 else 0))) = tag i * code a.val
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  simp [code, apply_ite, mul_comm]

private def columnScale {n : ℕ} (D : ℕ) (a : Fin n → ℕ) : ℕ :=
  ∏ i, D.descFactorial (D - a i)

private lemma columnScale_pos {n : ℕ} (D : ℕ) (a : Fin n → ℕ) : 0 < columnScale D a :=
  Finset.prod_pos fun _ _ => Nat.descFactorial_pos.mpr (Nat.sub_le _ _)

/-- The factorial scale cancels the integer introduced by differentiating. -/
private lemma scale_raise {n d : ℕ} (a : MultiIndex n d) (i : Fin n) :
    (a.val i + 1) * columnScale (d+1) (raiseIndex a i).val =
      columnScale (d+1) a.val := by
  classical
  have hi : a.val i ≤ d := by
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)).trans_eq a.property
  unfold columnScale
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (d+1).descFactorial (d+1-a.val j)) (Finset.mem_univ i),
    ← Nat.mul_assoc]
  congr 1
  · simp only [raiseIndex]
    rw [show d+1-a.val i = (d+1-(a.val i+1))+1 by omega, Nat.descFactorial_succ]
    congr 1
    omega
  · apply Finset.prod_congr rfl
    intro j hj
    simp [raiseIndex, (Finset.mem_erase.mp hj).1]

/-- An integer specialization that works simultaneously for every choice of columns. -/
noncomputable def integerCoefficients {n d : ℕ} (a : MultiIndex n d) : ℤ :=
  (columnScale d a.val : ℤ) * ∑ r : Fin n, (code a.val : ℤ)^r.val

private lemma evaluated_minor {n m : ℕ} (col : Fin n ↪ MultiIndex n (m+1)) :
    (minor col).map (eval integerCoefficients) =
      vandermonde (fun i : Fin n => (tag i : ℤ)) *
      (vandermonde (fun j : Fin n => (code (col j).val : ℤ))).transpose *
      Matrix.diagonal (fun j => (columnScale (m+2) (col j).val : ℤ)) := by
  classical
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [Matrix.map_apply, minor, map_mul, map_natCast, eval_X, integerCoefficients, code_raise,
    Nat.cast_mul, mul_pow, Matrix.mul_apply, vandermonde_apply,
    Matrix.transpose_apply]
  have h : (((col j).val i + 1 : ℕ) : ℤ) * (columnScale (m+2) (raiseIndex (col j) i).val : ℤ) =
      (columnScale (m+2) (col j).val : ℤ) := by exact_mod_cast (scale_raise (col j) i)
  rw [← mul_assoc, h, mul_comm]

theorem minor_integer_witness {n m : ℕ} (col : Fin n ↪ MultiIndex n (m+1)) :
    MvPolynomial.eval integerCoefficients (minor col).det ≠ 0 := by
  classical
  rw [RingHom.map_det, RingHom.mapMatrix_apply, evaluated_minor, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact det_vandermonde_ne_zero_iff.mpr (fun i j h => tag_injective n (by exact_mod_cast h))
    · apply det_vandermonde_ne_zero_iff.mpr
      intro i j hij
      apply col.injective
      apply Subtype.ext
      change (code (col i).val : ℤ) = (code (col j).val : ℤ) at hij
      exact code_injective n (by exact_mod_cast hij)
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast (columnScale_pos (m+2) (col j).val).ne')

end OMA.S_mo_301954

open OMA.S_mo_301954 in
theorem OMA.solution : type_of% @OMA.S_mo_301954.main := by
  intro m n _ col
  have h := minor_integer_witness col
  exact ⟨fun heq => h (by rw [heq, map_zero]), _, h⟩
