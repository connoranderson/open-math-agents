import OMAReductions.R_Erdos726_erdos_726_R1_H1_R1
import Mathlib

/-! Mertens estimates by @senamakel, via @marcusbuffett and the merged Erdős 297 proof. The prime-band specialization and cutoff bounds were written for this reduction. Project team notes 1319573 and subsequent cutoff notes. -/
section
open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring


end OMALib.Mertens
end

section
open Filter Finset Real Asymptotics
open scoped Topology BigOperators
open OMALib.Mertens
namespace Mass377
noncomputable abbrev S (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p
lemma Cpos : 0 ≤ mertens1Const := by
  exact (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
lemma Gdiff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const+1)*(1/log m-1/log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n+1)-mertensG m| =
        |(mertensG (n+1)-mertensG n)+(mertensG n-mertensG m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring
lemma logTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma natMertens : ∃ b : ℝ, Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, (1:ℝ)/p) -
    log (log n)) atTop (𝓝 b) := by
  have hC : CauchySeq mertensG := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (mertens1Const+1)/log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop logTop
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hε)).exists
    refine ⟨m,fun n hn => ?_⟩
    rw [Real.dist_eq]
    apply (Gdiff m n hm hn).trans_lt
    have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : 0≤(mertens1Const+1)*(1/log n) := mul_nonneg (by linarith [Cpos]) (by positivity [log_pos hn'])
    rw [mul_sub,←div_eq_mul_one_div]
    linarith
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hC
  let R (n : ℕ) := ((∑ p ∈ Nat.primesLE n, log p / p)-log n)/log n
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n : ℕ => mertens1Const/log n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop logTop)
    filter_upwards [logTop.eventually_gt_atTop 0] with n hn
    dsimp only [R]
    rw [Real.norm_eq_abs, abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hn.le
  refine ⟨b,?_⟩
  simpa [R,mertensG] using hb.add hR

end Mass377
end

namespace PrimeBand

open Filter Real
open scoped Topology

lemma root_bounds (k : ℕ) :
    k.sqrt.sqrt ^ 4 ≤ k ∧ k < (k.sqrt.sqrt+1)^4 := by
  have h₁ := Nat.sqrt_le' k
  have h₂ := Nat.sqrt_le' k.sqrt
  have h₃ := Nat.lt_succ_sqrt' k
  have h₄ := Nat.lt_succ_sqrt' k.sqrt
  change k.sqrt < (k.sqrt.sqrt+1)^2 at h₄
  constructor
  · calc
      _ = (k.sqrt.sqrt^2)^2 := by ring
      _ ≤ k.sqrt^2 := Nat.pow_le_pow_left h₂ _
      _ ≤ k := h₁
  · calc
      k < (k.sqrt+1)^2 := h₃
      _ ≤ ((k.sqrt.sqrt+1)^2)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring

lemma root_top : Tendsto (fun k : ℕ => k.sqrt.sqrt) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^4)] with k hk
  apply Nat.le_sqrt'.2
  apply Nat.le_sqrt'.2
  simpa only [← pow_mul] using hk

lemma exponent_le (k : ℕ) : k.sqrt.sqrt^3 ≤ k := by
  rcases k.sqrt.sqrt.eq_zero_or_pos with hr|hr
  · simp [hr]
  · exact (Nat.pow_le_pow_right hr (by decide : 3 ≤ 4)).trans (root_bounds k).1

lemma upper_error (k : ℕ) (hr : 1 ≤ k.sqrt.sqrt) :
    |log (log ((2^(k.sqrt.sqrt^3) : ℕ):ℝ)) - 3/4 * log k| ≤ |log (log 2)| + 3*log 2 := by
  set r := k.sqrt.sqrt
  obtain ⟨hl,hu⟩ := root_bounds k
  change r^4 ≤ k at hl
  change k < (r+1)^4 at hu
  have hhi : k ≤ (2*r)^4 := le_trans hu.le (Nat.pow_le_pow_left (by omega) _)
  have hrl : (0:ℝ) < r := by exact_mod_cast hr
  have hkl : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by omega : 0 < r) 4) hl)
  have low := Real.log_le_log (pow_pos hrl 4) (show (r:ℝ)^4 ≤ k by exact_mod_cast hl)
  have high := Real.log_le_log hkl (show (k:ℝ) ≤ (2*(r:ℝ))^4 by exact_mod_cast hhi)
  rw [Real.log_pow] at low
  rw [Real.log_pow,Real.log_mul (by norm_num) hrl.ne'] at high
  change |log (log ((2^(r^3) : ℕ):ℝ)) - 3/4 * log k| ≤ _
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.log_pos (by norm_num : (1:ℝ)<2)).ne', Nat.cast_pow, Real.log_pow]
  norm_num at low high ⊢
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (log (log 2)), neg_abs_le (log (log 2))]

lemma lower_error (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, |log (log (((k+3)^4:ℕ):ℝ))| ≤ ε * log k := by
  have htop : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := Real.isLittleO_log_id_atTop.bound (show 0 < ε/2 by positivity)
  filter_upwards [htop.eventually ho, htop.eventually_ge_atTop (log 8/(ε/2)),
    htop.eventually_ge_atTop 1, eventually_ge_atTop 3] with k hsmall hconst hlog hk
  change ‖log (log (k:ℝ))‖ ≤ ε/2*‖log (k:ℝ)‖ at hsmall
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k:ℝ)+3 ≤ (k:ℝ)^2 := by nlinarith
  have hpos : 0 < (k:ℝ)+3 := by positivity
  have hpow := Real.log_le_log hpos hkk
  rw [Real.log_pow] at hpow
  norm_num at hpow
  have hlogle := Real.log_le_log (by linarith : (0:ℝ)<k) (show (k:ℝ)≤k+3 by linarith)
  have hll := Real.log_le_log (by linarith : (0:ℝ)<4*log ((k:ℝ)+3))
    (show 4*log ((k:ℝ)+3) ≤ 8*log (k:ℝ) by linarith)
  rw [Real.log_mul (x := 8) (by norm_num) (by linarith)] at hll
  have hc := (div_le_iff₀ (show 0<ε/2 by positivity)).mp hconst
  have hab := (le_abs_self (log (log (k:ℝ)))).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0≤log (k:ℝ))] using hsmall)
  have hhh := Real.log_nonneg (show (1:ℝ) ≤ 4*log ((k:ℝ)+3) by linarith)
  push_cast
  rw [Real.log_pow,abs_of_nonneg (by exact_mod_cast hhh)]
  norm_num at *
  linarith



open Filter Real Finset
open scoped Topology

noncomputable def primeSum (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (1:ℝ)/p

lemma band_sum {B T x : ℕ} (hBT : B ≤ T) (hTx : T ≤ x) :
    (∑ p ∈ (range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T), (1:ℝ)/p) =
      primeSum T - primeSum B := by
  have hs : Nat.primesLE B ⊆ Nat.primesLE T := by
    intro q hq
    simp only [Nat.mem_primesLE] at *
    exact ⟨hq.1.trans hBT,hq.2⟩
  have he : (range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T) =
      Nat.primesLE T \ Nat.primesLE B := by
    apply Finset.ext
    intro q
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨_, hpr, hBp, hpT⟩
      exact ⟨⟨hpT,hpr⟩,fun h => (Nat.not_le_of_gt hBp) h.1⟩
    · rintro ⟨⟨hpT,hpr⟩,hn⟩
      exact ⟨by omega,hpr,lt_of_not_ge (fun h => hn ⟨h,hpr⟩),hpT⟩
  rw [he, primeSum,primeSum, eq_sub_iff_add_eq, sum_sdiff hs]

theorem full_band (hm : ∃ c : ℝ, Tendsto (fun n : ℕ => primeSum n-log (log n)) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ,
      let x := 2^k+j*(k+1)^2
      let B := (k+3)^4
      let T := 2^(k.sqrt.sqrt^3)
      x < 2^(k+1) → |(∑ p ∈ (range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T),
        (1:ℝ)/p)-3/4*log k| ≤ ε*log k := by
  intro ε hε
  obtain ⟨c,hc⟩ := hm
  let B (k : ℕ) := (k+3)^4
  let T (k : ℕ) := 2^(k.sqrt.sqrt^3)
  let C := |log (log 2)|+3*log 2
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Tendsto B atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    exact le_trans (by omega : k ≤ k+3) (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hT : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) root_top
    have hn : k.sqrt.sqrt ≤ k.sqrt.sqrt^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
    exact hn.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hbdd := (Metric.tendsto_nhds.mp hc) 1 (by norm_num)
  have hgood : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ,
      let x := 2^k+j*(k+1)^2
      x<2^(k+1) → |(∑ p ∈ (range (x+1)).filter (fun p : ℕ => p.Prime ∧ B k<p ∧ p≤T k),
        (1:ℝ)/p)-3/4*log k| ≤ ε*log k := by
    filter_upwards [root_top.eventually_ge_atTop 1, hB.eventually hbdd, hT.eventually hbdd,
      lower_error (1/4) (by norm_num), lower_error (ε/2) (by positivity),
      hlog.eventually_gt_atTop (2*C), hlog.eventually_ge_atTop ((2+C)/(ε/2)),
      hT.eventually_ge_atTop 2] with k hr hmassB hmassT hBl hBε hC hCε hT₂
    have hu := upper_error k hr
    change |log (log (T k))-3/4*log k| ≤ C at hu
    change |log (log (B k))| ≤ 1/4*log k at hBl
    change |log (log (B k))| ≤ ε/2*log k at hBε
    rw [Real.dist_eq] at hmassB hmassT
    have hBT : B k ≤ T k := by
      by_contra! hn
      have htpos : 0 < log (T k) := Real.log_pos (by exact_mod_cast (by omega : 1<T k))
      have hle := Real.log_le_log htpos (Real.log_le_log (by positivity) (show (T k:ℝ) ≤ (B k:ℝ) by exact_mod_cast hn.le))
      linarith [(abs_le.mp hu).1,(abs_le.mp hBl).2]
    intro j
    dsimp only
    intro _
    have hTx : T k ≤ 2^k+j*(k+1)^2 :=
      le_trans (Nat.pow_le_pow_right (by decide : 0<2) (exponent_le k)) (Nat.le_add_right _ _)
    rw [band_sum hBT hTx,abs_le]
    have hbudget := (div_le_iff₀ (show 0<ε/2 by positivity)).mp hCε
    have ha := abs_lt.mp hmassB
    have hb := abs_lt.mp hmassT
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    obtain ⟨hl₁,hl₂⟩ := abs_le.mp hBε
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hu₁,hu₂,hl₁,hl₂,hbudget]
  exact eventually_atTop.1 hgood


end PrimeBand

theorem OMA.solution : OMA.R_Erdos726_erdos_726_R1_H1_R1.H2 := by
  exact PrimeBand.full_band Mass377.natMertens
