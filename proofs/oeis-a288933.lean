import OMAStatements.S_oeis_a288933

namespace OMA.S_oeis_a288933

private theorem expand_cons_false (w : List Bool) :
    expand (false :: w) = false :: true :: false :: true :: expand w := rfl

private theorem expand_cons_true (w : List Bool) :
    expand (true :: w) = true :: expand w := rfl

private theorem zeroes_expand (w : List Bool) : (expand w).count false = 2 * w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [expand_cons_false, expand_cons_true, ih]
    omega

private theorem zeroes_word (n : ℕ) : (word n).count false = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, zeroes_expand, ih, pow_succ']

private theorem expand_positions (w : List Bool) (j : ℕ) (hj : j < w.count false) :
    zeroAt (expand w) (2*j) = zeroAt w j + 3*j ∧
    zeroAt (expand w) (2*j+1) = zeroAt w j + 3*j+2 := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b w ih =>
    cases b with
    | false =>
      cases j with
      | zero => simp [expand_cons_false, zeroAt]
      | succ j =>
        simp at hj
        obtain ⟨he, ho⟩ := ih j hj
        simp only [expand_cons_false, Nat.mul_succ, zeroAt, Nat.add_assoc] at *
        omega
    | true =>
      simp at hj
      obtain ⟨he,ho⟩ := ih j hj
      simp only [expand_cons_true, zeroAt, he, ho]
      omega

private theorem digitSum_double (j : ℕ) : (Nat.digits 2 (2*j)).sum = (Nat.digits 2 j).sum := by
  by_cases hj : j = 0
  · simp [hj]
  · rw [Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hj)]
    simp

private theorem digitSum_double_succ (j : ℕ) :
    (Nat.digits 2 (2*j+1)).sum = (Nat.digits 2 j).sum + 1 := by
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < 2*j+1)]
  rw [show (2*j+1)/2=j by omega, show (2*j+1)%2=1 by omega]
  simp [Nat.add_comm]

private theorem word_position (s j : ℕ) (hj : j < 2^s) :
    zeroAt (word s) j + (Nat.digits 2 j).sum = 3*j := by
  induction s generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    rfl
  | succ s ih =>
    let k := j/2
    have hk : k < 2^s := by rw [pow_succ] at hj; dsimp [k]; omega
    obtain ⟨he,ho⟩ := expand_positions (word s) k (by simpa [zeroes_word] using hk)
    have hprev := ih k hk
    change zeroAt (expand (word s)) j + _ = _
    rcases (show j = 2*k ∨ j = 2*k+1 by dsimp [k]; omega) with h | h
    · rw [h, he, digitSum_double]
      omega
    · rw [h, ho, digitSum_double_succ]
      omega

/-- The binary digit-sum identity in Koloskov's comment holds for every positive index. -/
theorem popcount_formula (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = 3*(n : ℤ)-1-((Nat.digits 2 (n-1)).sum : ℤ) := by
  have h := word_position n (n-1) (by have := n.lt_two_pow_self; omega)
  unfold a
  omega

private theorem digitSum_sq_le (j : ℕ) : (Nat.digits 2 j).sum ^ 2 ≤ 3*j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j=0
    · simp [hj]
    let k := j/2
    have hk : k < j := by dsimp [k]; omega
    have hprev := ih k hk
    rcases (show j = 2*k ∨ j=2*k+1 by dsimp [k]; omega) with h | h
    · rw [h, digitSum_double]
      omega
    · rw [h, digitSum_double_succ]
      have haux (d : ℕ) : 2*d ≤ d^2+1 := by
        cases d with
        | zero => decide
        | succ d => nlinarith
      nlinarith only [haux (Nat.digits 2 k).sum, hprev]

/-- The error term given by binary digit sum is sublinear. -/
theorem ratio_limit : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε^2)
  refine ⟨N+1, ?_⟩
  intro n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hscale : 6 / ε^2 < (n : ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
  have hscale' := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hscale
  let d := (Nat.digits 2 (n-1)).sum
  have hd2 : (d:ℝ)^2 ≤ 3*(n-1 : ℕ) := by exact_mod_cast digitSum_sq_le (n-1)
  have hsub : ((n-1 : ℕ) : ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub] at hd2
  have hdnonneg : 0 ≤ (d : ℝ) := by positivity
  have hbound : (1+(d:ℝ))^2 ≤ 6*n := by nlinarith [sq_nonneg ((d:ℝ)-1)]
  have hbig : (1+(d:ℝ))^2 < (ε*(n:ℝ))^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hscale' hpos, hbound]
  have herr : 1+(d:ℝ) < ε*(n:ℝ) := by
    have hεn := mul_pos hε hpos
    nlinarith only [hbig, hεn, hdnonneg]
  have ha : (a n : ℝ) = 3*(n:ℝ)-1-(d:ℝ) := by
    have hz : (a n : ℤ) = 3*(n:ℤ)-1-(d:ℤ) := popcount_formula n (by omega)
    have hr := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at hr
    exact hr
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h := (lt_div_iff₀ hpos).mpr (show (3-ε)*(n:ℝ) < a n by rw [ha]; nlinarith)
    linarith
  · have h := (div_lt_iff₀ hpos).mpr (show (a n : ℝ) < (3+ε)*n by rw [ha]; nlinarith [mul_pos hε hpos])
    linarith

private theorem digitSum_lt (j : ℕ) : (Nat.digits 2 j).sum ≤ j ∧
    (2 ≤ j → (Nat.digits 2 j).sum < j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h0 : j = 0
    · simp [h0]
    let k := j/2
    have h := (ih k (by dsimp [k]; omega)).1
    rcases (show j = 2*k ∨ j=2*k+1 by dsimp [k]; omega) with he | ho
    · rw [he, digitSum_double]
      omega
    · rw [ho, digitSum_double_succ]
      omega

/-- Kimberling's open interval holds for all indices from three onward. -/
theorem corrected_bounds (n : ℕ) (hn : 3 ≤ n) :
    0 < 3 - (a n : ℝ)/n ∧ 3 - (a n : ℝ)/n < 1 := by
  let d := (Nat.digits 2 (n-1)).sum
  have hsmall : (d : ℝ) + 1 < n := by
    exact_mod_cast (show d+1<n by have := (digitSum_lt (n-1)).2 (by omega); dsimp [d]; omega)
  have ha : (a n : ℝ) = 3*(n:ℝ)-1-(d:ℝ) := by
    have hz : (a n : ℤ) = 3*(n:ℤ)-1-(d:ℤ) := popcount_formula n (by omega)
    have hr := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at hr
    exact hr
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : 0 ≤ (d:ℝ) := by positivity
  have h₁ := (div_lt_iff₀ hpos).mpr (show (a n:ℝ) < 3*n by rw [ha]; linarith)
  have h₂ := (lt_div_iff₀ hpos).mpr (show 2*(n:ℝ) < a n by rw [ha]; linarith)
  constructor <;> linarith

end OMA.S_oeis_a288933

open OMA.S_oeis_a288933

/-- The first zero occurs at position two, making the conjectured strict upper bound an equality. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288933.main) := by
  intro h
  have hu := (h.2.1 1 le_rfl).2
  have hfirst : a 1 = 2 := by decide
  norm_num [hfirst] at hu

