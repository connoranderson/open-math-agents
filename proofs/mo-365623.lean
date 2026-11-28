import OMAStatements.S_mo_365623

/-!
Aaron Meyerowitz observed that all interior binomial coefficients of a prime-power
row share a prime divisor. Robert Israel gave the explicit successful example in
row 35. Both arguments below formalize their MathOverflow answers.
https://mathoverflow.net/questions/365623/partial-sums-of-signed-binomial-coefficients
-/

namespace OMA.S_mo_365623

/-- No subset of the interior of a prime-power row can give one. -/
theorem not_admits_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : ¬ AdmitsOne (p^e) := by
  rintro ⟨S, hS, heq⟩
  have hdiv : (p : ℤ) ∣ signedSum (p^e) S := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp (hS hk)
    have hb : p ∣ (p^e).choose k := hp.dvd_choose_pow (by omega) hk₂.ne
    exact dvd_mul_of_dvd_right (by exact_mod_cast hb) _
  rw [heq] at hdiv
  have h : p ∣ 1 := by exact_mod_cast hdiv
  exact hp.not_dvd_one h

/-- Israel's example shows the answer can be positive at composite odd indices. -/
theorem admits_thirty_five : AdmitsOne 35 := by
  refine ⟨{11, 14, 15, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34}, ?_, ?_⟩
  · decide
  · unfold signedSum
    rw [Nat.choose_eq_fast_choose]
    decide

end OMA.S_mo_365623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365623.main) := by
  intro h
  exact OMA.S_mo_365623.not_admits_prime_pow Nat.prime_three 1 (by simpa using h 3 (by decide))
