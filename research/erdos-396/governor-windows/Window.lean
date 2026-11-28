import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
# Central binomial coefficients on descending windows

For every finite set of primes the full product condition of Erdős 396 holds
locally on an explicit progression. On a progression absorbing all primes at
most twice the window length, the condition is equivalent to each term
dividing its own central binomial coefficient.

Carl Pomerance's Theorem 4 identifies the large-prime shift equality for
individual terms: https://math.dartmouth.edu/~carlp/catalan4.pdf .
Justin Dehorty developed and formalized the small-prime barrier for witness
searches: https://github.com/jdehorty/erdos396 . The progression bound and the
Lean proofs below are written independently.
-/

namespace Erdos396Window
open Nat

abbrev v (p a : ℕ) := a.factorization p

private theorem val_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    v p (x*y) = v p x+v p y := by
  simp [v,Nat.factorization_mul hx hy]

private theorem val_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a∣b) (p : ℕ) :
    v p a ≤ v p b := (Nat.factorization_le_iff_dvd ha hb).mpr h p

private theorem val_near {p s a d : ℕ} (hp : p.Prime) (ha : a≠0) (hd : 0<d)
    (hs : d<p^s) (h : p^s∣a+d) : v p a < s := by
  by_contra! bad
  have h₁ := (hp.pow_dvd_iff_le_factorization ha).2 bad
  have h₂ := (Nat.dvd_add_iff_right h₁).mpr h
  exact (Nat.not_le_of_lt hs) (Nat.le_of_dvd hd h₂)

private theorem val_step (m p : ℕ) :
    v p (m+1) + v p (centralBinom (m+1)) =
      v p (2*(2*m+1)) + v p (centralBinom m) := by
  have eq := congrArg (v p) (Nat.succ_mul_centralBinom_succ m)
  simpa only [val_mul (Nat.succ_ne_zero m) (Nat.centralBinom_pos _).ne',
    val_mul (show 2*(2*m+1)≠0 by positivity) (Nat.centralBinom_pos _).ne'] using eq

/-- A uniform bound for every prime in any chosen finite set. -/
def radius (k : ℕ) := 4*k+4
def precision (k : ℕ) := (k+2)*radius k

private theorem largePower {p k : ℕ} (hp : p.Prime) : 4*k+3 < p^(radius k) := by
  have h : radius k < 2^(radius k) := Nat.lt_two_pow_self
  exact lt_of_lt_of_le (by dsimp [radius] at *; omega : 4*k+3 < 2^(radius k))
    (Nat.pow_le_pow_left hp.two_le _)

private theorem precision_ge (k : ℕ) : radius k ≤ precision k := by
  unfold precision
  simpa only [one_mul] using Nat.mul_le_mul_right (radius k) (show 1 ≤ k+2 by omega)

private theorem small_local {p k n : ℕ} (hp : p.Prime) (hn : k<n)
    (hprec : p^(precision k)∣n+1) :
    v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ∧
    ∀ i≤k, v p (n-i) ≤ v p (centralBinom (n-i)) := by
  have modp : p^(radius k) ∣ n+1 := (pow_dvd_pow p (precision_ge k)).trans hprec
  have hc : precision k ≤ v p (centralBinom n) :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mp
      (hprec.trans (Nat.succ_dvd_centralBinom n))
  have hpow := largePower (k:=k) hp
  have ht (i : ℕ) (hi : i≤k) : v p (n-i) < radius k := by
    apply val_near hp (by omega) (d:=i+1) (by omega) (by omega)
    convert modp using 1; omega
  have hprod (j : ℕ) (hj : j≤k+1) : v p (n.descFactorial j) ≤ j*radius k := by
    induction j with
    | zero => simp [v]
    | succ j ih =>
      rw [Nat.descFactorial_succ,val_mul (by omega : n-j≠0) ((Nat.descFactorial_pos.mpr (by omega)).ne')]
      have h := ht j (by omega)
      have h' := ih (by omega)
      rw [Nat.succ_mul]
      omega
  refine ⟨(hprod _ le_rfl).trans ((Nat.mul_le_mul_right (radius k) (by omega : k+1≤k+2)).trans hc),?_⟩
  have shift (i : ℕ) (hi : i≤k) :
      v p (centralBinom n) ≤ v p (centralBinom (n-i)) + i*radius k := by
    induction i with
    | zero => simp
    | succ i ih =>
      let m := n-(i+1)
      have hmi : m+1=n-i := by dsimp [m]; omega
      have hstep := val_step m p
      have hfactor : v p (2*(2*m+1)) < radius k := by
        apply val_near hp (by positivity) (d:=4*i+6) (by omega) (by omega)
        rw [show 2*(2*m+1)+(4*i+6)=4*(n+1) by dsimp [m]; omega]
        exact dvd_mul_of_dvd_right modp 4
      have hprevious := ih (by omega)
      rw [←hmi] at hprevious
      change _ ≤ v p (centralBinom m) + (i+1)*radius k
      rw [Nat.succ_mul]
      omega
  intro i hi
  have hshift := shift i hi
  have hit := ht i hi
  have scale := Nat.mul_le_mul_right (radius k) hi
  unfold precision at hc
  rw [Nat.add_mul] at hc
  omega

/-- Prime divisors above twice the window length have unchanged central-binomial
valuation when one moves from their unique block multiple to the endpoint. -/
theorem large_stable {p k t : ℕ} (hp : p.Prime) (hk : 2*k < p) (ht : p∣t) (i : ℕ)
    (hi : i≤k) : v p (centralBinom (t+i)) = v p (centralBinom t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp₂ : ¬p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0<2) h
      omega
    have hl₁ : ¬p ∣ (t+i)+1 := by
      intro h
      rw [Nat.add_assoc] at h
      have := Nat.le_of_dvd (by omega : 0<i+1) ((Nat.dvd_add_iff_right ht).mpr h)
      omega
    have hl₂ : ¬p ∣ 2*(2*(t+i)+1) := by
      intro h
      rcases hp.dvd_mul.mp h with h|h
      · exact hp₂ h
      · have h' : p ∣ 2*t+(2*i+1) := by convert h using 1; omega
        have := Nat.le_of_dvd (by omega : 0<2*i+1)
          ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ht 2)).mpr h')
        omega
    have eq := val_step (t+i) p
    rw [show v p (t+i+1)=0 from Nat.factorization_eq_zero_of_not_dvd hl₁,
      show v p (2*(2*(t+i)+1))=0 from Nat.factorization_eq_zero_of_not_dvd hl₂,
      zero_add,zero_add] at eq
    exact eq.trans (ih (by omega))

private theorem unique_large {n k p i j : ℕ} (hk : k<n) (hp : k<p)
    (hi : i≤k) (hj : j≤k) (h₁ : p∣n-i) (h₂ : p∣n-j) : i=j := by
  have directed (a b : ℕ) (ha : a≤k) (hb : b≤k) (lt : a<b) (h₁ : p∣n-a) (h₂ : p∣n-b) : False := by
    have diff : p∣b-a := by
      convert Nat.dvd_sub h₁ h₂ using 1; omega
    have := Nat.le_of_dvd (by omega : 0<b-a) diff
    omega
  exact le_antisymm (le_of_not_gt (fun h => directed j i hj hi h h₂ h₁))
    (le_of_not_gt (fun h => directed i j hi hj h h₁ h₂))

private theorem val_window {n k : ℕ} (hn : k<n) (p : ℕ) :
    v p (n.descFactorial (k+1)) = ∑ i ∈ Finset.range (k+1), v p (n-i) := by
  simp only [v,Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)]
  simp

private theorem large_target {n k p : ℕ} (hn : k<n) (hp : p.Prime) (hbig : 2*k < p) :
    v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ↔
      ∀ i≤k, v p (n-i) ≤ v p (centralBinom (n-i)) := by
  by_cases h : ∃ i≤k, p∣n-i
  · obtain ⟨i,hi,hpdiv⟩ := h
    have hother (j : ℕ) (hj : j≤k) (hne : j≠i) : v p (n-j)=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hjd => hne (unique_large hn (by omega) hj hi hjd hpdiv))
    have eqw : v p (n.descFactorial (k+1)) = v p (n-i) := by
      rw [val_window hn,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
      intro j hj hne
      exact hother j (by have := Finset.mem_range.mp hj; omega) hne
    have hstable := large_stable hp hbig hpdiv i hi
    rw [Nat.sub_add_cancel (by omega)] at hstable
    rw [eqw,hstable]
    exact ⟨fun h j hj => by by_cases eq : j=i; · simpa [eq] using h
                            · rw [hother j hj eq]; exact Nat.zero_le _, fun h => h i hi⟩
  · have hzero (j : ℕ) (hj : j≤k) : v p (n-j)=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hdiv => h ⟨j,hj,hdiv⟩)
    rw [val_window hn,Finset.sum_eq_zero (fun j hj => hzero j (by have := Finset.mem_range.mp hj; omega))]
    exact ⟨fun _ j hj => by rw [hzero j hj]; exact Nat.zero_le _,fun _ => Nat.zero_le _⟩

/-- On this single progression all primes up to the chosen cutoff automatically
satisfy the full product inequality, and all block members pass locally. -/
def modulus (k B : ℕ) := B.factorial ^ precision k

theorem local_progression {k B n : ℕ} (hn : k<n) (hcong : modulus k B ∣ n+1)
    {p : ℕ} (hp : p.Prime) (hB : p≤B) :
    v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ∧
    ∀ i≤k, v p (n-i) ≤ v p (centralBinom (n-i)) :=
  small_local hp hn ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hB) _).trans hcong)

theorem modulus_pos (k B : ℕ) : 0 < modulus k B := Nat.pow_pos (Nat.factorial_pos B)

theorem finite_prime_window (k : ℕ) (S : Finset ℕ) : ∃ M > 0,
    ∀ n > k, M ∣ n+1 → ∀ p ∈ S, p.Prime →
      v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) := by
  exact ⟨modulus k (S.sup id),modulus_pos _ _,fun _ hn hm _ hmem hp =>
    (local_progression hn hm hp (Finset.le_sup (f:=id) hmem)).1⟩

/-- On an explicit infinite arithmetic progression, testing divisibility of the
whole descending product is equivalent to testing each member against its own
central binomial coefficient. -/
theorem governor_window_on_progression {k n : ℕ} (hn : k<n)
    (hcong : modulus k (2*k)∣n+1) :
    n.descFactorial (k+1) ∣ n.centralBinom ↔
      ∀ i≤k, (n-i) ∣ (n-i).centralBinom := by
  have hpos : n.descFactorial (k+1)≠0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hpwise (p : ℕ) (hp : p.Prime) :
      v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ↔
        ∀ i≤k, v p (n-i) ≤ v p (centralBinom (n-i)) := by
    by_cases small : p≤2*k
    · have both := local_progression hn hcong hp small
      exact ⟨fun _ => both.2,fun _ => both.1⟩
    · exact large_target hn hp (by omega)
  constructor
  · intro h i hi
    apply (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_pos _).ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (hpwise p hp).mp (val_le_of_dvd hpos (Nat.centralBinom_pos _).ne' h p) i hi
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · intro h
    apply (Nat.factorization_le_iff_dvd hpos (Nat.centralBinom_pos _).ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (hpwise p hp).mpr (fun i hi => val_le_of_dvd (by omega) (Nat.centralBinom_pos _).ne' (h i hi) p)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end Erdos396Window
#print axioms Erdos396Window.finite_prime_window
#print axioms Erdos396Window.governor_window_on_progression
