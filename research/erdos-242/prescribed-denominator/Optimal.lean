import Mathlib

/-! # The smallest possible first denominator in the Erdős–Straus equation -/
namespace EgyptianOptimal

theorem prime_factor_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ q, Nat.Prime q ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro h
    by_cases he : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,he⟩
    have ha : a % 3 = 2 := by
      rw [Nat.mul_mod] at h
      have h₁ := Nat.mod_lt p (by decide : 0 < 3)
      have h₂ := Nat.mod_lt a (by decide : 0 < 3)
      interval_cases p%3 <;> interval_cases a%3 <;> norm_num at *
    obtain ⟨q,hq,hd,hr⟩ := ih ha
    exact ⟨q,hq,hd.trans (dvd_mul_left _ _),hr⟩

theorem split_iff {m y z : ℕ} (hm : 0 < m) (hy : 0 < y) (hz : 0 < z) :
    (3 / (m : ℚ) = 1/y + 1/z) ↔ 3*y*z = m*(y+z) := by
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem split_factor {m y z : ℕ} (hm : 0 < m) (hy : 0 < y) (hz : 0 < z)
    (h : 3*y*z = m*(y+z)) :
    m < 3*y ∧ m < 3*z ∧ (3*y-m)*(3*z-m) = m^2 := by
  have hl : m < 3*y := by
    by_contra! hn
    have hle := Nat.mul_le_mul_right z hn
    nlinarith [Nat.mul_pos hm hy]
  have hr : m < 3*z := by
    by_contra! hn
    have hle := Nat.mul_le_mul_right y hn
    nlinarith [Nat.mul_pos hm hz]
  refine ⟨hl,hr,?_⟩
  zify [hl.le,hr.le] at h ⊢
  linear_combination 3*h

theorem prime_from_split {m y z : ℕ} (hm : 0 < m) (hy : 0 < y) (hz : 0 < z)
    (hm3 : m % 3 = 1) (h : 3*y*z = m*(y+z)) :
    ∃ q, Nat.Prime q ∧ q ∣ m ∧ q % 3 = 2 := by
  obtain ⟨hl,_,hf⟩ := split_factor hm hy hz h
  obtain ⟨q,hq,hd,hr⟩ := prime_factor_two_mod_three (3*y-m) (by omega)
  refine ⟨q,hq,hq.dvd_of_dvd_pow (hf ▸ hd.trans (dvd_mul_right _ _)),hr⟩

theorem pair_from_factor {m q : ℕ} (hm3 : m % 3 = 1) (hq3 : q % 3 = 2)
    (hd : q ∣ m) (hlt : q < m) :
    ∃ y z : ℕ, m < 3*y ∧ y < z ∧ 3*y*z = m*(y+z) := by
  obtain ⟨k,hk⟩ := hd
  have hkm : k % 3 = 2 := by
    rw [hk, Nat.mul_mod,hq3] at hm3
    have h₂ := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases k%3 <;> norm_num at *
  let v := k*m
  have hv : v % 3 = 2 := by simp [v,Nat.mul_mod,hkm,hm3]
  let y := (m+q)/3
  let z := (m+v)/3
  have hy : 3*y=m+q := by dsimp [y]; omega
  have hz : 3*z=m+v := by dsimp [z]; omega
  have hq : 0 < q := by omega
  have hk' : 1 < k := by
    by_contra! h
    interval_cases k <;> omega
  have hmv : m ≤ v := by simpa [v] using Nat.mul_le_mul_right m (show 1 ≤ k by omega)
  refine ⟨y,z,by omega,by omega,?_⟩
  have hprod : q*v=m*m := by dsimp [v]; rw [← mul_assoc, ← hk]
  nlinarith only [congrArg₂ (·*·) hy hz, hprod, congrArg (m*·) hy, congrArg (m*·) hz]

theorem optimal_iff {p x : ℕ} (hp : Nat.Prime p) (hmod : p % 12 = 1)
    (hx : 4*x = p+3) :
    (∃ y z : ℕ, x < y ∧ y < z ∧ (4/(p:ℚ)) = 1/x+1/y+1/z) ↔
      ∃ q, Nat.Prime q ∧ q ∣ x ∧ q % 3 = 2 := by
  have hp₀ := hp.pos
  have hp₂ := hp.two_le
  have hp₃ : p%3 = 1 := by omega
  have hx₃ : x%3 = 1 := by omega
  have hm : 0 < p*x := Nat.mul_pos hp₀ (by omega)
  have hm₃ : (p*x)%3 = 1 := by simp [Nat.mul_mod,hp₃,hx₃]
  have identity : (4/(p:ℚ)) = 1/x+3/(p*x) := by
    have hx₀ : (x:ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    have hp' : (p:ℚ) ≠ 0 := by positivity
    have hx' : 4*(x:ℚ) = p+3 := by exact_mod_cast hx
    field_simp
    linarith only [hx']
  constructor
  · rintro ⟨y,z,hxy,hyz,eqn⟩
    rw [identity, add_assoc, add_left_cancel_iff] at eqn
    have h' := (split_iff hm (by omega : 0 < y) (by omega : 0 < z)).mp (by exact_mod_cast eqn)
    obtain ⟨q,hq,hd,hr⟩ := prime_from_split hm (by omega) (by omega) hm₃ h'
    refine ⟨q,hq,(hq.dvd_mul.mp hd).resolve_left ?_,hr⟩
    intro hdq
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdq
    omega
  · rintro ⟨q,hq,hd,hr⟩
    have hqle := Nat.le_of_dvd (by omega : 0 < x) hd
    have hxm : x < p*x := by nlinarith only [Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < x)]
    obtain ⟨y,z,hmy,hyz,heq⟩ := pair_from_factor hm₃ hr (hd.trans (dvd_mul_left _ _)) (lt_of_le_of_lt hqle hxm)
    have h3x : 3*x ≤ p*x := Nat.mul_le_mul_right x (by omega : 3 ≤ p)
    refine ⟨y,z,by omega,hyz,?_⟩
    rw [identity,add_assoc]
    congr 1
    have hs := (split_iff hm (by omega : 0 < y) (by omega : 0 < z)).mpr heq
    exact_mod_cast hs

end EgyptianOptimal

#print axioms EgyptianOptimal.optimal_iff
