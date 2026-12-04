import FourLines

namespace Erdos101Quartic
open Finset

def growthConstant (s : ℕ) := (s.factorial * 2^s)^(2^s)

private theorem small_factor (a s : ℕ) : (a+1)^s≤(s.factorial*2^s)*2^a := by
  calc
    _ ≤ (a+1).ascFactorial s := Nat.pow_succ_le_ascFactorial _ _
    _ = s.factorial*(a+s).choose s := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ s.factorial*2^(a+s) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [pow_add]; ac_rfl

private theorem large_factor {p : ℕ} (a s : ℕ) (hp : 2^s≤p) : (a+1)^s≤p^a := by
  calc
    _ ≤ (2^a)^s := Nat.pow_le_pow_left a.lt_two_pow_self s
    _ = (2^s)^a := by rw [← pow_mul,← pow_mul,Nat.mul_comm a s]
    _ ≤ _ := Nat.pow_le_pow_left hp _

/-- A uniform, elementary version of the divisor bound with an explicit constant. -/
theorem divisor_growth (m s : ℕ) (hs : 0 < s) : m.divisors.card^s≤growthConstant s*m := by
  classical
  by_cases hm : m=0
  · simp [hm,zero_pow hs.ne']
  let D := s.factorial*2^s
  let P := m.primeFactors
  let flag (p : ℕ) := if p<2^s then D else 1
  have hD : 0 < D := Nat.mul_pos s.factorial_pos (by positivity)
  have bound (p : ℕ) (hp : p∈P) : (m.factorization p+1)^s≤flag p*p^(m.factorization p) := by
    by_cases h : p<2^s
    · simp only [flag,if_pos h]
      exact (small_factor _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.prime_of_mem_primeFactors hp).two_le _))
    · simp only [flag,if_neg h,one_mul]
      exact large_factor _ _ (by omega)
  have count : (P.filter (fun p => p<2^s)).card≤2^s := by
    calc
      _ ≤ (range (2^s)).card := card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      _ = _ := card_range _
  have flags : (∏ p∈P, flag p)≤growthConstant s := by
    have eq : (∏ p∈P, flag p)=D^(P.filter (fun p => p<2^s)).card := by
      rw [← Finset.prod_const]
      exact (Finset.prod_filter _ _).symm
    rw [eq]
    exact Nat.pow_le_pow_right hD count
  calc
    m.divisors.card^s = ∏ p∈P, (m.factorization p+1)^s := by rw [Nat.card_divisors hm,Finset.prod_pow]
    _ ≤ ∏ p∈P, (flag p*p^m.factorization p) := Finset.prod_le_prod' bound
    _ = (∏ p∈P, flag p)*m := by rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hm]
    _ ≤ _ := Nat.mul_le_mul_right _ flags

theorem divisorMax_growth (H s : ℕ) (hs : 0 < s) : (divisorMax H)^s≤growthConstant s*H := by
  obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup (range (H+1)) (by simp) (fun n : ℕ => n.divisors.card)
  change ((range (H+1)).sup (fun n : ℕ => n.divisors.card))^s≤_
  rw [e]
  exact (divisor_growth m s hs).trans (Nat.mul_le_mul_left _ (by have := mem_range.mp hm; omega))

/-- For every positive integer s, the s-th power of the line count has
only a quadratic dependence on the height of the integer grid. -/
theorem quartic_power_bound (A B C D : ℝ) (X : Finset ℕ) (H : ℕ) (Q : Finset Quad)
    (inBox : ∀ x∈X, x≤H)
    (valid : ∀ q∈Q, q.ordered ∧ (∀ i : Fin 4, q.pin i∈X) ∧ q.onQuarticLine A B C D)
    (s : ℕ) (hs : 0 < s) :
    (4*Q.card)^s≤X.card^s*growthConstant s*H^2 := by
  calc
    _ ≤ (X.card*divisorMax (H^2))^s := Nat.pow_le_pow_left (quartic_box_lines A B C D X H Q inBox valid) _
    _ = X.card^s*(divisorMax (H^2))^s := mul_pow _ _ _
    _ ≤ X.card^s*(growthConstant s*H^2) := Nat.mul_le_mul_left _ (divisorMax_growth _ s hs)
    _ = _ := by ac_rfl

end Erdos101Quartic

#print axioms Erdos101Quartic.divisor_growth
#print axioms Erdos101Quartic.quartic_power_bound
