import Mathlib

/-! Finite determinant identities for the Schur expansion in Hucht's determinant problem. -/
namespace HuchtAlternant
open Matrix Finset
variable {R : Type*} [CommRing R]

/-- Homogeneous Joukowski alternant with arbitrary row factors. The projective
form is polynomial, so the identity allows zero parameters and repeated nodes. -/
theorem joukowski_alternant {n : ℕ} (x b : Fin n → R) :
    (Matrix.of fun i j : Fin n => b i * ((x i)^j.val * (1+(x i)^2)^j.rev.val)).det =
      (∏ i, b i) * (Matrix.vandermonde x).det *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1-x i*x j) := by
  change (Matrix.of fun i j => b i * Matrix.projVandermonde x (fun i => 1+(x i)^2) i j).det = _
  rw [Matrix.det_mul_column,Matrix.det_projVandermonde,Matrix.det_vandermonde]
  have factor (i j : Fin n) :
      x j * (1 + (x i)^2) - x i * (1 + (x j)^2) = (x j-x i)*(1-x i*x j) := by ring
  simp only [factor,Finset.prod_mul_distrib,mul_assoc]

/-- The signed Plücker coordinate for one row replacement, before reordering. -/
theorem single_replacement {J : Type*} [Fintype J] [DecidableEq J]
    (i : J) (row : J → R) :
    ((1 : Matrix J J R).updateRow i row).det = row i := by
  have combine : (∑ k, row k • (1 : Matrix J J R) k) = row := by
    ext j
    simp [Finset.sum_apply,Matrix.one_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [combine,Matrix.det_one,smul_eq_mul,mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix J J R) i row

/-- In pivot-normalized coordinates, a simultaneous row replacement is the
determinant of its one-row replacements. Holes are indexed by α and untouched
pivot rows by β, using the same order in rows and columns. Moving the appended
rows into increasing partition order contributes the signs in the written proof. -/
theorem minor_of_single_replacements {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (W : α → α ⊕ β → R) :
    (Matrix.fromBlocks (Matrix.of fun i j : α => W i (.inl j))
      (Matrix.of fun (i : α) (j : β) => W i (.inr j))
      (0 : Matrix β α R) (1 : Matrix β β R)).det =
    (Matrix.of fun i j : α =>
      ((1 : Matrix (α ⊕ β) (α ⊕ β) R).updateRow (Sum.inl j) (W i)).det).det := by
  simp [single_replacement]

/-- Complete symmetric functions after the power-sum substitution pₙ = xⁿ-yⁿ,
with the standard Jacobi–Trudi convention in negative degrees. -/
def diffComplete (x y : R) (k : ℤ) : R :=
  if k = 0 then 1 else if 0 < k then (x-y)*x^(k.toNat-1) else 0

/-- Every Jacobi–Trudi determinant having a second row of length at least two
vanishes in one positive and one negative variable. No division by x is used. -/
theorem nonhook_vanishes {n : ℕ} (x y : R) (parts : Fin (n+2) → ℕ)
    (ordered : parts 1 ≤ parts 0) (nonhook : 2 ≤ parts 1) :
    (Matrix.of fun i j : Fin (n+2) =>
      diffComplete x y ((parts i : ℤ) - i.val + j.val)).det = 0 := by
  let M := Matrix.of fun i j : Fin (n+2) =>
    diffComplete x y ((parts i : ℤ) - i.val + j.val)
  let k := parts 0 - parts 1 + 1
  have rows : M 0 = (x^k) • M 1 := by
    funext j
    have v : (1 : Fin (n+2)).val = 1 := by simp
    let a : ℤ := (parts 0 : ℤ) + j.val
    let b : ℤ := (parts 1 : ℤ) - 1 + j.val
    have ab : 0 < a := by dsimp [a]; omega
    have bb : 0 < b := by dsimp [b]; omega
    have power : a.toNat - 1 = k + (b.toNat - 1) := by dsimp [a,b,k]; omega
    simp only [M, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, sub_zero, v, Nat.cast_one,
      Pi.smul_apply, smul_eq_mul]
    change diffComplete x y a = x^k * diffComplete x y b
    rw [diffComplete,if_neg (ne_of_gt ab),if_pos ab,diffComplete,if_neg (ne_of_gt bb),if_pos bb,
      power,pow_add]
    ring
  change M.det = 0
  have nz : (0 : Fin (n+2)) ≠ 1 := by
    intro he
    simpa using congrArg Fin.val he
  calc
    M.det = (M.updateRow 0 (M 0)).det := by rw [Matrix.updateRow_eq_self]
    _ = (M.updateRow 0 (x^k • M 1)).det := congrArg (fun v => (M.updateRow 0 v).det) rows
    _ = 0 := by rw [Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero (M:=M) nz.symm,mul_zero]

end HuchtAlternant
#print axioms HuchtAlternant.joukowski_alternant
#print axioms HuchtAlternant.minor_of_single_replacements
#print axioms HuchtAlternant.nonhook_vanishes
