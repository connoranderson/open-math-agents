import Mathlib

/-! Uniform lattice-point estimates for translated seven-point cone templates. -/

namespace Rank142.Seven

open Finset

/-- Positive cone coefficients and a positive offset, with total span at most n. -/
def cone (a b n : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ j ∈ range n, (n - a*(i+1) - b*(j+1))

private theorem sum_choose_column (n k : ℕ) : ∑ i ∈ range n, i.choose k = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ]; exact Nat.add_comm _ _

private theorem clip_choose {n m : ℕ} (hn : n ≤ m) (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range m, (n-(i+1)).choose k = n.choose (k+1) := by
  calc
    _ = ∑ i ∈ range n, (n-(i+1)).choose k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hn)
      intro i _ hi
      have hni : n ≤ i := by simpa using hi
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.choose_eq_zero_of_lt hk]
    _ = ∑ i ∈ range n, (n-1-i).choose k := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    _ = _ := (sum_range_reflect (fun i => i.choose k) n).trans (sum_choose_column n k)

private theorem unit_rectangle {n p q : ℕ} (hp : n ≤ p) (hq : n ≤ q) :
    ∑ i ∈ range p, ∑ j ∈ range q, (n-(i+1)-(j+1)) = n.choose 3 := by
  calc
    _ = ∑ i ∈ range p, (n-(i+1)).choose 2 := by
      apply sum_congr rfl
      intro i _
      simpa using clip_choose ((Nat.sub_le n (i+1)).trans hq) 1 (by decide)
    _ = _ := clip_choose hp 2 (by decide)

private theorem sum_blocks (f : ℕ → ℕ) (n d : ℕ) :
    ∑ i ∈ range (n*d), f i = ∑ k ∈ range n, ∑ r ∈ range d, f (k*d+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem block_rectangle (f : ℕ → ℕ → ℕ) (n a b : ℕ) :
    ∑ u ∈ range (n*a), ∑ v ∈ range (n*b), f u v =
      ∑ i ∈ range n, ∑ r ∈ range a, ∑ j ∈ range n, ∑ s ∈ range b, f (i*a+r) (j*b+s) := by
  rw [sum_blocks (fun u => ∑ v ∈ range (n*b), f u v) n a]
  simp_rw [sum_blocks (f _) n b]

/-- Replacing each weighted pair by its a-by-b grid block compares the cone
with integer tetrahedra having side lengths n and n-a-b. -/
theorem cone_sandwich (a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    (n-(a+b)).choose 3 ≤ (a*b)*cone a b n ∧ (a*b)*cone a b n ≤ n.choose 3 := by
  have hx : n ≤ n*a := Nat.le_mul_of_pos_right n ha
  have hy : n ≤ n*b := Nat.le_mul_of_pos_right n hb
  have hscale : (a*b)*cone a b n =
      ∑ i ∈ range n, ∑ _r ∈ range a, ∑ j ∈ range n, ∑ _s ∈ range b,
        (n-a*(i+1)-b*(j+1)) := by
    simp only [cone, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
    ring
  rw [hscale, ← unit_rectangle ((Nat.sub_le n (a+b)).trans hx) ((Nat.sub_le n (a+b)).trans hy),
    ← unit_rectangle hx hy, block_rectangle (fun i j => n-(a+b)-(i+1)-(j+1)),
    block_rectangle (fun i j => n-(i+1)-(j+1))]
  constructor <;>
    apply sum_le_sum <;> intro i _ <;>
    apply sum_le_sum <;> intro r hr <;>
    apply sum_le_sum <;> intro j _ <;>
    apply sum_le_sum <;> intro s hs <;>
    simp only [mem_range] at hr hs <;>
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm a i, Nat.mul_comm b j] <;> omega

private theorem six_choose_three (n : ℕ) :
    6*n.choose 3 = n*(n-1)*(n-2) := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using (Nat.descFactorial_eq_factorial_mul_choose n 3).symm

theorem cone_cubic_bounds (a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    (n-(a+b+2))^3 ≤ 6*((a*b)*cone a b n) ∧
    6*((a*b)*cone a b n) ≤ n^3 := by
  obtain ⟨hl,hu⟩ := cone_sandwich a b n ha hb
  constructor
  · apply le_trans _ (Nat.mul_le_mul_left 6 hl)
    rw [six_choose_three, pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  · apply le_trans (Nat.mul_le_mul_left 6 hu)
    rw [six_choose_three, pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)


theorem cone_real_error (a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    (n:ℝ)^3-3*(a+b+2:ℕ)*(n:ℝ)^2 ≤ 6*((a:ℝ)*b*(cone a b n:ℝ)) ∧
    6*((a:ℝ)*b*(cone a b n:ℝ)) ≤ (n:ℝ)^3 := by
  obtain ⟨hl,hu⟩ := cone_cubic_bounds a b n ha hb
  constructor
  · apply le_trans _ (show ((n-(a+b+2):ℕ):ℝ)^3 ≤ 6*((a:ℝ)*b*(cone a b n:ℝ)) by exact_mod_cast hl)
    by_cases hn : a+b+2 ≤ n
    · rw [Nat.cast_sub hn]
      have hn' : ((a+b+2:ℕ):ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [mul_nonneg (sq_nonneg ((a+b+2:ℕ):ℝ))
        (show 0 ≤ 3*(n:ℝ)-((a+b+2:ℕ):ℝ) by linarith only [hn', Nat.cast_nonneg (α:=ℝ) n])]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_pow (by decide : 3 ≠ 0)]
      have hh : (n:ℝ) ≤ ((a+b+2:ℕ):ℝ) := by exact_mod_cast (show n ≤ a+b+2 by omega)
      nlinarith only [mul_nonneg (sq_nonneg (n:ℝ))
        (show 0 ≤ 3*((a+b+2:ℕ):ℝ)-(n:ℝ) by linarith only [hh, Nat.cast_nonneg (α:=ℝ) n])]
  · exact_mod_cast hu

/-- Number of translates of the positive multiples of a ray of diameter d. -/
def ray (d n : ℕ) : ℕ := ∑ i ∈ range n, (n-d*(i+1))

theorem ray_bound (d n : ℕ) : ray d n ≤ n^2 := by
  calc
    _ ≤ ∑ _i ∈ range n, n := sum_le_sum fun i _ => Nat.sub_le _ _
    _ = _ := by simp [pow_two]

/-- The cone and ray inclusion-exclusion formula for the seven-point catalogue. -/
def sevenSeries (n : ℕ) : ℤ :=
  (cone 2 4 n : ℤ) + cone 2 6 n + 3*(cone 4 4 n:ℤ) + 4*(cone 2 8 n:ℤ) +
  5*(cone 4 6 n:ℤ) + 4*(cone 6 8 n:ℤ) +
  6*(ray 7 n:ℤ) + ray 8 n + 2*(ray 9 n:ℤ) - 3*(ray 10 n:ℤ) + 2*(ray 11 n:ℤ) -
  2*(ray 12 n:ℤ) + 4*(ray 14 n:ℤ) + 2*(ray 16 n:ℤ) + 9*(ray 18 n:ℤ) + 4*(ray 21 n:ℤ) +
  2*(ray 22 n:ℤ) + 2*(ray 23 n:ℤ) + 4*(ray 24 n:ℤ) + 2*(ray 28 n:ℤ)


theorem sevenSeries_error (n : ℕ) :
    |32*(sevenSeries n:ℝ)-5*(n:ℝ)^3| ≤ 1800*(n:ℝ)^2 := by
  have hr (d : ℕ) : 0 ≤ (ray d n:ℝ) ∧ (ray d n:ℝ) ≤ (n:ℝ)^2 :=
    ⟨by positivity, by exact_mod_cast ray_bound d n⟩
  have h0 := cone_real_error 2 4 n (by decide) (by decide)
  have h1 := cone_real_error 2 6 n (by decide) (by decide)
  have h2 := cone_real_error 4 4 n (by decide) (by decide)
  have h3 := cone_real_error 2 8 n (by decide) (by decide)
  have h4 := cone_real_error 4 6 n (by decide) (by decide)
  have h5 := cone_real_error 6 8 n (by decide) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  unfold sevenSeries
  push_cast
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (n:ℝ),
    h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    (hr 7).1, (hr 7).2, (hr 8).1, (hr 8).2, (hr 9).1, (hr 9).2, (hr 10).1, (hr 10).2, (hr 11).1, (hr 11).2, (hr 12).1, (hr 12).2, (hr 14).1, (hr 14).2, (hr 16).1, (hr 16).2, (hr 18).1, (hr 18).2, (hr 21).1, (hr 21).2, (hr 22).1, (hr 22).2, (hr 23).1, (hr 23).2, (hr 24).1, (hr 24).2, (hr 28).1, (hr 28).2]

theorem sevenSeries_limit :
    Filter.Tendsto (fun n : ℕ => (sevenSeries n:ℝ)/(n:ℝ)^3) Filter.atTop (nhds (5/32)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (1800/32:ℝ))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs]
  calc
    _ = |32*(sevenSeries n:ℝ)-5*(n:ℝ)^3|/(32*(n:ℝ)^3) := by
      rw [← abs_of_pos (show 0 < 32*(n:ℝ)^3 by positivity), ←abs_div]
      congr 1
      field_simp
    _ ≤ (1800*(n:ℝ)^2)/(32*(n:ℝ)^3) := by
      apply div_le_div_of_nonneg_right (sevenSeries_error n)
      positivity
    _ = _ := by field_simp

end Rank142.Seven
