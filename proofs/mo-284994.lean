import OMAStatements.S_mo_284994

/-!
# Prime-power congruences at roots of unity

Source: https://mathoverflow.net/questions/284994
Darij Grinberg's comments on the question give an alternative proof using a divisor basis.
This proof uses the integral polynomial obtained by dividing the Frobenius defect by p,
then inducts simultaneously over integer-valued polynomials.
-/

namespace OMA.S_mo_284994

open Polynomial

/-- The defect of Frobenius has coefficients divisible by p. -/
private lemma frobenius_quotient (p : ℕ) (hp : p.Prime) (f : Polynomial ℤ) :
    ∃ g : Polynomial ℤ, expand ℤ p f - f^p = C (p:ℤ)*g := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  let red := Int.castRingHom (ZMod p)
  have he : (expand ℤ p f - f^p).map red = 0 := by
    rw [Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
  change red ((expand ℤ p f - f^p).coeff j) = 0
  rw [← coeff_map, he, coeff_zero]

private lemma integer_aeval {z : ℂ} (hz : IsIntegral ℤ z) (f : Polynomial ℤ) :
    IsIntegral ℤ (aeval z f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa using hf.add hg
  | monomial n a =>
    rw [aeval_monomial]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ)).mul (hz.pow _)

/-- Evaluating the quotient gives a rational algebraic integer. -/
private lemma quotient_sequence (z : ℂ) (hz : IsIntegral ℤ z)
    (p : ℕ) (hp : p.Prime) (f g : Polynomial ℤ)
    (hg : expand ℤ p f - f^p = C (p:ℤ)*g)
    (u : ℕ → ℤ) (hu : ∀ j, aeval (z^j) f = (u j : ℂ)) :
    ∃ v : ℕ → ℤ, (∀ j, aeval (z^j) g = (v j : ℂ)) ∧
      ∀ j, u (j*p) = u j^p + (p:ℤ)*v j := by
  have ev (j : ℕ) : (u (j*p) : ℂ) - (u j : ℂ)^p = (p:ℂ)*aeval (z^j) g := by
    have ek := congrArg (aeval (z^j)) hg
    simpa only [map_sub, expand_aeval, ← pow_mul, map_pow, hu, map_mul, aeval_C,
      map_natCast] using ek
  have hv (j : ℕ) : ∃ a : ℤ, aeval (z^j) g = (a : ℂ) := by
    apply (integer_aeval (hz.pow j) g).exists_int_iff_exists_rat.mp
    refine ⟨((u (j*p) : ℚ)-(u j : ℚ)^p)/(p:ℚ), ?_⟩
    push_cast
    apply (eq_div_iff (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0)).mpr
    linear_combination -(ev j)
  choose v he using hv
  refine ⟨v, he, fun j => ?_⟩
  have ek := ev j
  rw [he j] at ek
  exact_mod_cast (show (u (j*p):ℂ) = (u j : ℂ)^p + (p:ℂ)*(v j:ℂ) by linear_combination ek)

private lemma lift_int_powers (p k : ℕ) (hp : p.Prime) (a b : ℤ)
    (h : (p:ℤ)^(k+1) ∣ a-b) : (p:ℤ)^(k+2) ∣ a^p-b^p := by
  have h₁ : (p:ℤ)^(k+2) ∣ (a-b)^p := by
    apply (pow_dvd_pow (p:ℤ) (show k+2 ≤ (k+1)*p by nlinarith [hp.two_le])).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h p
  have h₂ : (p:ℤ)^(k+2) ∣ (p:ℤ)*(a-b) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ h
  simpa using hp.dvd_add_pow_sub_pow_of_dvd (a-b) b h₁ h₂

private lemma congruences (z : ℂ) (hz : IsIntegral ℤ z) (p : ℕ) (hp : p.Prime) (k : ℕ)
    (f : Polynomial ℤ) (u : ℕ → ℤ) (hu : ∀ j, aeval (z^j) f = (u j : ℂ)) :
    (p:ℤ)^(k+1) ∣ u (p^(k+1)) - u (p^k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction k generalizing f u with
  | zero =>
    obtain ⟨g, hg⟩ := frobenius_quotient p hp f
    obtain ⟨v, _, h⟩ := quotient_sequence z hz p hp f g hg u hu
    have hfermat : (p:ℤ) ∣ (u 1)^p-u 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card, sub_self]
    simp only [zero_add, pow_one, pow_zero]
    have h1 := h 1
    rw [one_mul] at h1
    rw [h1]
    convert! dvd_add hfermat (dvd_mul_right (p:ℤ) (v 1)) using 1 <;> ring
  | succ k ih =>
    obtain ⟨g, hg⟩ := frobenius_quotient p hp f
    obtain ⟨v, hv, h⟩ := quotient_sequence z hz p hp f g hg u hu
    have h1 := lift_int_powers p k hp _ _ (ih f u hu)
    have h2 := mul_dvd_mul_left (p:ℤ) (ih g v hv)
    rw [← pow_succ'] at h2
    convert! dvd_add h1 h2 using 1
    have hx := h (p^(k+1))
    have hy := h (p^k)
    rw [← pow_succ] at hx hy
    linear_combination hx - hy

end OMA.S_mo_284994

open OMA.S_mo_284994 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_284994.main := by
  intro n hn f hf p e hp he
  have hroot : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hall (j : ℕ) : ∃ a : ℤ, aeval (root n ^ j) f = (a : ℂ) := by
    have hm : root n ^ (j%n) = root n ^ j :=
      pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hroot.pow_eq_one
    rw [← hm]
    by_cases h0 : j%n=0
    · simpa [h0, hroot.pow_eq_one] using hf n hn le_rfl
    · exact hf _ (by omega) (Nat.mod_lt j hn).le
  choose u hu using hall
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  refine ⟨u _,u _, hu _, hu _, Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  simpa using congruences (root n) (hroot.isIntegral hn) p hp k f u hu
