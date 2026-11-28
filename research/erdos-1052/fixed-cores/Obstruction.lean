import Mathlib

/-! Square divisors outside the fixed core obstruct simple-prime completions. -/

namespace Erdos1052Core
open Finset

private theorem outside_square_total {b u q : ℕ} (S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hq : q.Prime) (hout : ¬q∣2*b) (hd : q^2∣u*(∏ p∈S,(1+p))) :
    u*(∏ p∈S, (1+p)) ≠ (2*b)*(∏ p∈S,p) := by
  intro he
  have hh : q^2 ∣ (2*b)*(∏ p∈S,p) := he ▸ hd
  have hcop := (hq.coprime_iff_not_dvd.mpr hout).pow_left 2
  have hs : Squarefree (∏ p∈S,p) := by
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp r hr hpr => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr hpr))
      (fun p hp => (hS p hp).prime.squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp hs q hq)
    (by simpa [pow_two] using hcop.dvd_of_dvd_mul_left hh)

theorem outside_square {b u q : ℕ} (S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hq : q.Prime) (hout : ¬q∣2*b) (hd : q^2∣u) :
    u*(∏ p∈S, (1+p)) ≠ (2*b)*(∏ p∈S,p) :=
  outside_square_total S hS hq hout (hd.trans (dvd_mul_right _ _))

theorem shifted_square {b p q : ℕ} (hb : b≠0) (hp : p.Prime) (hd : p∣b)
    (hq : q.Prime) (hout : ¬q∣2*b) (hsq : q^2 ∣ 1+p^b.factorization p)
    (S : Finset ℕ) (hS : ∀ r∈S, r.Prime) :
    (∏ r∈b.primeFactors, (1+r^b.factorization r))*(∏ r∈S,(1+r)) ≠
      (2*b)*(∏ r∈S,r) :=
  outside_square S hS hq hout
    (hsq.trans (Finset.dvd_prod_of_mem (fun r => 1+r^b.factorization r)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,hb⟩)))

theorem no_seven_family (a k : ℕ) (S : Finset ℕ) (hS : ∀ r∈S, r.Prime) :
    let b := 2^a * 7^(4*k+2)
    (∏ r∈b.primeFactors, (1+r^b.factorization r))*(∏ r∈S,(1+r)) ≠ (2*b)*(∏ r∈S,r) := by
  let b := 2^a * 7^(4*k+2)
  have hb : b≠0 := by dsimp [b]; positivity
  have hp : Nat.Prime 7 := by decide
  have hq : Nat.Prime 5 := by decide
  have hd : 7∣b := (dvd_pow_self _ (by omega : 4*k+2≠0)).trans (dvd_mul_left _ _)
  have hout : ¬5∣2*b := by
    intro hx
    rcases hq.dvd_mul.mp hx with hh | hh
    · norm_num at hh
    · rcases hq.dvd_mul.mp hh with hx | hx
      · have := hq.dvd_of_dvd_pow hx
        norm_num at this
      · have := hq.dvd_of_dvd_pow hx
        norm_num at this
  have hval : b.factorization 7 = 4*k+2 := by
    dsimp [b]
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.prime_two, hp]
  apply shifted_square hb hp hd hq hout _ S hS
  rw [hval]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_add,pow_mul]
  have hpow : ((7:ZMod (5^2))^4)=1 := by decide
  rw [hpow,one_pow,one_mul]
  decide


theorem forced_simple {b u q : ℕ} (S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (hq : q.Prime) (hout : ¬q∣2*b) (hd : q∣u) (h :
      u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p)) : q∈S := by
  have hu : q∣(2*b)*(∏ p∈S,p) := h ▸ hd.trans (dvd_mul_right _ _)
  have hp := (hq.dvd_mul.mp hu).resolve_left hout
  obtain ⟨p,hp',hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hp
  exact ((Nat.prime_dvd_prime_iff_eq hq (hS _ hp')).mp hqp) ▸ hp'

theorem two_successors {b u p r q : ℕ} (S : Finset ℕ) (hS : ∀ z∈S, z.Prime)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p≠r)
    (hop : ¬p∣2*b) (hor : ¬r∣2*b) (hoq : ¬q∣2*b)
    (hpu : p∣u) (hru : r∣u) (hqp : q∣1+p) (hqr : q∣1+r) :
    u*(∏ z∈S,(1+z))≠(2*b)*(∏ z∈S,z) := by
  intro h
  have hm := forced_simple S hS hp hop hpu h
  have hn := forced_simple S hS hr hor hru h
  have hsub : ({p,r} : Finset ℕ)⊆S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hm
    · simpa [Finset.mem_singleton.mp hz] using hn
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z) hsub
  rw [Finset.prod_insert (by simpa using hpr),Finset.prod_singleton] at hh
  apply outside_square_total S hS hq hoq _ h
  rw [pow_two]
  exact ((Nat.mul_dvd_mul hqp hqr).trans hh).trans (dvd_mul_left _ _)

theorem no_two_children {b u : ℕ} (S : Finset ℕ) (hS : ∀ z∈S, z.Prime)
    (h3 : ¬3∣2*b) (h5 : ¬5∣2*b) (h11 : ¬11∣2*b) (hd : 55∣u) :
    u*(∏ z∈S,(1+z))≠(2*b)*(∏ z∈S,z) :=
  two_successors S hS (by decide : Nat.Prime 5) (by decide : Nat.Prime 11)
    (by decide : Nat.Prime 3) (by decide) h5 h11 h3
    ((by decide : 5∣55).trans hd) ((by decide : 11∣55).trans hd) (by decide) (by decide)

theorem no_109_family (a k : ℕ) (S : Finset ℕ) (hS : ∀ r∈S, r.Prime) :
    let b := 2^a * 109^(2*k+3)
    (∏ r∈b.primeFactors, (1+r^b.factorization r))*(∏ r∈S,(1+r)) ≠ (2*b)*(∏ r∈S,r) := by
  let b := 2^a * 109^(2*k+3)
  have hb : b≠0 := by dsimp [b]; positivity
  have hp : Nat.Prime 109 := by decide
  have hd : 109∣b := (dvd_pow_self _ (by omega : 2*k+3≠0)).trans (dvd_mul_left _ _)
  have hval : b.factorization 109 = 2*k+3 := by
    dsimp [b]
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.prime_two,hp]
  have hout (r : ℕ) (hr : r.Prime) (h2 : ¬r∣2) (h109 : ¬r∣109) : ¬r∣2*b := by
    intro hh
    rcases hr.dvd_mul.mp hh with hx | hx
    · exact h2 hx
    · rcases hr.dvd_mul.mp hx with hx | hx
      · exact h2 (hr.dvd_of_dvd_pow hx)
      · exact h109 (hr.dvd_of_dvd_pow hx)
  apply no_two_children S hS (hout 3 (by decide) (by decide) (by decide))
    (hout 5 (by decide) (by decide) (by decide)) (hout 11 (by decide) (by decide) (by decide))
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r => 1+r^b.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hb⟩))
  rw [hval]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_add,pow_mul,show (109:ZMod 55)^2=1 by decide,one_pow,one_mul]
  decide

end Erdos1052Core
#print axioms Erdos1052Core.outside_square
#print axioms Erdos1052Core.shifted_square
#print axioms Erdos1052Core.no_seven_family

#print axioms Erdos1052Core.two_successors
#print axioms Erdos1052Core.no_two_children

#print axioms Erdos1052Core.no_109_family
