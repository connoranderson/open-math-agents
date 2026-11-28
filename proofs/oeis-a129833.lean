import OMAStatements.S_oeis_a129833

/-!
# R. J. Mathar's recurrences for the factorial-binomial sum A129833

Pascal's identity links the auxiliary sums in adjacent rows and columns.
After multiplying the first column by a factorial, these identities give a
second-order recurrence. The two conjectures follow by eliminating its
quadratic forcing term.
-/

open Finset OMA.S_oeis_a129833

private def B (n r : ℕ) : ℚ :=
  ∑ j ∈ range (n+1), (n.choose j : ℚ) / ((j+r).factorial : ℚ)

private theorem pascal (n r : ℕ) : B (n+1) r = B n r + B n (r+1) := by
  simpa only [B, div_eq_mul_inv, show ∀ j, j+1+r = j+(r+1) by omega] using
    (Finset.sum_choose_succ_mul (fun j _ => ((j+r).factorial : ℚ)⁻¹) n)

private theorem shifts (n r : ℕ) :
    B n r = r*B n (r+1) + ((n : ℚ)+r+2)*B n (r+2) := by
  induction n generalizing r with
  | zero =>
    simp [B, Nat.factorial_succ, Nat.cast_add]
    field_simp
    ring
  | succ n ih =>
    rw [pascal n r, pascal n (r+1), pascal n (r+2)]
    push_cast
    have h := ih (r+1)
    push_cast at h
    linear_combination ih r + h

private theorem row_rec (n : ℕ) :
    ((n : ℚ)+2) * B (n+2) 0 =
      2*((n : ℚ)+2)*B (n+1) 0 - ((n : ℚ)+1)*B n 0 := by
  rw [pascal (n+1) 0, pascal n 0, pascal n 1]
  have h := shifts n 0
  simp only [Nat.cast_zero, zero_mul, zero_add, add_zero] at h
  linear_combination -h

private def T (n : ℕ) : ℚ := (n.factorial : ℚ)*B n 0

private theorem T_rec (n : ℕ) : T (n+2) =
    2*((n : ℚ)+2)*T (n+1) - ((n : ℚ)+1)^2*T n := by
  unfold T
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination ((n : ℚ)+1) * (n.factorial : ℚ) * row_rec n

private theorem link (n : ℕ) : T (n+1) = ((n : ℚ)+1)*a n+1 := by
  unfold T B
  rw [sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.add_zero]
  rw [mul_add, mul_div_cancel₀ _ (by positivity)]
  congr 1
  unfold a
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hsym : (n+1).choose (n-j+1) = (n+1).choose j := by
    rw [show n-j+1 = n+1-j by omega, Nat.choose_symm (by omega)]
  have hf := Nat.choose_mul_factorial_mul_factorial (n := n) (k := n-j) (by omega)
  rw [show n-(n-j) = j by omega] at hf
  have hq : (n.choose (n-j) : ℚ)*((n-j).factorial : ℚ)*(j.factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast hf
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hsym, Nat.factorial_succ n,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -((n+1).choose j : ℚ)*hq

private theorem baseRec (k : ℕ) :
    ((k : ℚ)+3)*a (k+2)+1 -
      2*((k : ℚ)+3)*(((k : ℚ)+2)*a (k+1)+1) +
      ((k : ℚ)+2)^2*(((k : ℚ)+1)*a k+1) = 0 := by
  have h := T_rec (k+1)
  rw [link (k+2), link (k+1), link k] at h
  push_cast at h
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a129833.main := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    dsimp only
    rw [show k+5-1 = k+4 by omega, show k+5-2 = k+3 by omega,
      show k+5-3 = k+2 by omega, show k+5-4 = k+1 by omega,
      show k+5-5 = k by omega]
    push_cast
    have h3 := baseRec (k+3)
    have h2 := baseRec (k+2)
    have h1 := baseRec (k+1)
    push_cast at h3 h2 h1
    linear_combination h3 - 3*h2 + 3*h1 - baseRec k
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    dsimp only
    rw [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega, show k+3-3 = k by omega]
    push_cast
    have h1 := baseRec (k+1)
    push_cast at h1
    linear_combination (((k : ℚ)+3)^2-4*((k : ℚ)+3)+2)*h1 -
      (((k : ℚ)+3)^2-2*((k : ℚ)+3)-1)*baseRec k
