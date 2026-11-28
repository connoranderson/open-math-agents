import OMAStatements.S_oeis_a001792

/-!
# The shifted recurrence for OEIS A001792

The binomial transform of the interleaving in A098156 simplifies after two
applications of Pascal's identity. The resulting sum is a linear combination
of the zeroth and first moments of the binomial coefficients.
-/

open OMA.S_oeis_a001792

private def transform (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * f k

private theorem transform_succ (n : ℕ) (f : ℕ → ℕ) :
    transform (n + 1) f = transform n (fun k => f k + f (k+1)) := by
  unfold transform
  simpa only [Nat.cast_id, Nat.mul_add, Finset.sum_add_distrib] using
    (Finset.sum_choose_succ_mul (fun k _ => f k) n)

private theorem interleaved_two (k : ℕ) :
    (interleaved k + interleaved (k+1)) +
      (interleaved (k+1) + interleaved (k+2)) = 3*k+5 := by
  unfold interleaved
  split_ifs <;> omega

private theorem transform_linear (n : ℕ) :
    transform n (fun k => 3*k+5) = 3*(n*2^(n-1)) + 5*2^n := by
  unfold transform
  calc
    _ = ∑ k ∈ Finset.range (n+1), (3*(k*n.choose k) + 5*n.choose k) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Nat.sum_range_mul_choose, Nat.sum_range_choose]

private theorem a098156_add_two (n : ℕ) :
    a098156 (n+2) = 3*(n*2^(n-1)) + 5*2^n := by
  change transform ((n+1)+1) interleaved = _
  rw [transform_succ, transform_succ]
  simp only [interleaved_two]
  exact transform_linear n

theorem OMA.solution : type_of% @OMA.S_oeis_a001792.main := by
  intro n
  obtain _ | _ | k := n
  · decide
  · decide
  · rw [show k+1+1+1 = (k+1)+2 by omega, a098156_add_two]
    simp only [preceding, a, Nat.add_sub_cancel, pow_succ]
    ring
