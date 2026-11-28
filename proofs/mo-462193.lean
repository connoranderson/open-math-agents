import OMAStatements.S_mo_462193

/-!
The walk stays put or advances one vertex with equal probabilities. The 23-state cyclic counterexample is due to Sushant, https://mathoverflow.net/a/514262. To obtain a family with 4t states and time 7t, the proof below bounds wraparound using the binomial generating function at 3/2. The contribution before wraparound is bounded by a telescoping geometric series.
-/


namespace OMA.S_mo_462193
open Finset Matrix

private def shift {n : ℕ} [NeZero n] (r : ZMod n) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of (fun i j => if j = i+r then 1 else 0)

private lemma shift_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    shift a * shift b = shift (a+b) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i+a)]
  · simp [shift, add_assoc]
  · intro k _ hk
    simp [shift, hk]
  · simp

private lemma shift_zero {n : ℕ} [NeZero n] : shift (0 : ZMod n) = 1 := by
  ext i j
  simp [shift, Matrix.one_apply, eq_comm]

private lemma shift_pow {n : ℕ} [NeZero n] (a : ZMod n) (k : ℕ) :
    shift a ^ k = shift (k • a) := by
  induction k with
  | zero => simp [shift_zero]
  | succ k ih => rw [pow_succ, ih, shift_mul, succ_nsmul]

private lemma shift_transpose {n : ℕ} [NeZero n] (a : ZMod n) :
    (shift a).transpose = shift (-a) := by
  ext i j
  simp only [Matrix.transpose_apply, shift, Matrix.of_apply, ← sub_eq_add_neg,
    eq_sub_iff_add_eq, eq_comm]

private lemma shift_trace {n : ℕ} [NeZero n] (a : ZMod n) :
    (shift a).trace = if a=0 then (n:ℝ) else 0 := by
  simp [Matrix.trace, Matrix.diag, shift, ZMod.card]

noncomputable def lazyCycle (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (1/2:ℝ) • (1+shift 1)

lemma lazy_stochastic (n : ℕ) [NeZero n] :
    (∀ i j, 0 ≤ lazyCycle n i j) ∧ (∀ i, ∑ j, lazyCycle n i j = 1) ∧
    (∀ j, ∑ i, lazyCycle n i j = 1) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp [lazyCycle, shift, Matrix.one_apply]
    positivity
  · norm_num [lazyCycle, shift, Matrix.one_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  · norm_num [lazyCycle, shift, Matrix.one_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← sub_eq_iff_eq_add]

lemma lazy_trace (n : ℕ) [NeZero n] (i : ℕ) :
    ((lazyCycle n).transpose * lazyCycle n ^ i).trace =
      (1/2:ℝ)^(i+1) * ∑ k ∈ Finset.range (i+1),
        (i.choose k:ℝ) * ((if (k:ZMod n)=0 then (n:ℝ) else 0) +
          (if (k:ZMod n)=1 then (n:ℝ) else 0)) := by
  let S : Matrix (ZMod n) (ZMod n) ℝ := shift 1
  have hp : (1+S)^i = ∑ k ∈ range (i+1), (i.choose k : ℝ) • S^k := by
    rw [add_comm, (Commute.one_right S).add_pow]
    simp [Nat.cast_smul_eq_nsmul, Nat.cast_comm]
  change (((1/2:ℝ) • (1+S)).transpose * ((1/2:ℝ) • (1+S))^i).trace = _
  rw [Matrix.transpose_smul, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.trace_smul, ← pow_succ', hp]
  congr 1
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_smul_comm, Matrix.trace_smul]
  congr 1
  simp only [S, Matrix.transpose_add, Matrix.transpose_one, shift_transpose, add_mul,
    one_mul, shift_pow, shift_mul, Matrix.trace_add, shift_trace, nsmul_eq_mul, mul_one]
  have h : ((-1:ZMod n)+k=0) ↔ (k:ZMod n)=1 := by constructor <;> intro hk <;> linear_combination hk
  simp only [h]

end OMA.S_mo_462193


namespace OMA.S_mo_462193
open Finset

private lemma modular_bound (n k : ℕ) (hn : 2 ≤ n) :
    (if (k:ZMod n)=0 then (n:ℝ) else 0) + (if (k:ZMod n)=1 then (n:ℝ) else 0) ≤
    (n:ℝ) * ((if k=0 then 1 else 0) + (if k=1 then 1 else 0) +
      (3/2:ℝ)^k / (3/2:ℝ)^n) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have hne : (0:ZMod n) ≠ 1 := zero_ne_one
  by_cases hk : k < n
  · have hv : ((k:ZMod n)).val = k := by simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    have h0 : (k:ZMod n)=0 ↔ k=0 := ⟨fun h => by simpa [h] using hv.symm, by rintro rfl; simp⟩
    have h1 : (k:ZMod n)=1 ↔ k=1 := ⟨fun h => by simpa [h, ZMod.val_one] using hv.symm, by rintro rfl; simp⟩
    rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
    split_ifs <;> nlinarith [show 0 ≤ (n:ℝ)*((3/2:ℝ)^k/(3/2:ℝ)^n) by positivity]
  · have hp : 1 ≤ (3/2:ℝ)^k/(3/2:ℝ)^n := by
      apply (one_le_div (by positivity)).2
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hn' : 0 ≤ (n:ℝ) := by positivity
    split_ifs <;> first | exact False.elim (hne (by grind)) | nlinarith [mul_nonneg hn' (sub_nonneg.mpr hp)]

private lemma tilt_sum (i : ℕ) : (∑ k ∈ range (i+1), (i.choose k:ℝ)*(3/2:ℝ)^k) =
    (5/2:ℝ)^i := by
  convert (add_pow (3/2:ℝ) 1 i).symm using 1 <;> norm_num [mul_comm]

lemma trace_sum_bound (n i : ℕ) (hn : 2 ≤ n) (hi : 0 < i) :
    (1/2:ℝ)^(i+1) * ∑ k ∈ range (i+1), (i.choose k : ℝ) *
        ((if (k:ZMod n)=0 then (n:ℝ) else 0) + (if (k:ZMod n)=1 then (n:ℝ) else 0)) ≤
      n * ((i+1:ℕ):ℝ) * (1/2:ℝ)^(i+1) + n * ((5/4:ℝ)^i/(3/2:ℝ)^n) := by
  let r : ℝ := (3/2:ℝ)
  let b := fun k => (i.choose k:ℝ)
  have hh := Finset.sum_le_sum (s:=range (i+1)) (fun k _ =>
    mul_le_mul_of_nonneg_left (modular_bound n k hn) (show 0 ≤ b k by dsimp [b]; positivity))
  have he k : b k *((n:ℝ)*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)+r^k/r^n)) =
      (n:ℝ)*(if k=0 then b k else 0) + (n:ℝ)*(if k=1 then b k else 0) + (n:ℝ)/r^n*(b k*r^k) := by
    split_ifs <;> ring
  change _ ≤ ∑ k ∈ range (i+1), b k * ((n:ℝ)*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)+r^k/r^n)) at hh
  simp_rw [he] at hh
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_range] at hh
  have ht : (∑ k ∈ range (i+1), b k*r^k) = (5/2:ℝ)^i := tilt_sum i
  rw [ht] at hh
  simp [b, hi] at hh
  have hv := mul_le_mul_of_nonneg_left hh (show 0 ≤ (1/2:ℝ)^(i+1) by positivity)
  have hp : (1/2:ℝ)^i*(5/2:ℝ)^i = (5/4:ℝ)^i := by rw [← mul_pow]; norm_num
  dsimp [r] at hv
  calc _ ≤ _ := hv
       _ = n * ((i+1:ℕ):ℝ) * (1/2:ℝ)^(i+1) +
           (1/2:ℝ)*(n*((5/4:ℝ)^i/(3/2:ℝ)^n)) := by
             rw [← hp, pow_succ]
             push_cast
             ring
       _ ≤ _ := by
             have : 0 ≤ (n:ℝ)*((5/4:ℝ)^i/(3/2:ℝ)^n) := by positivity
             linarith

end OMA.S_mo_462193


namespace OMA.S_mo_462193
open Finset Filter
open scoped Topology

private lemma prefix_id (k : ℕ) :
    ∑ i ∈ range k, ((i+2:ℕ):ℝ)*(1/2:ℝ)^(i+2) =
      3/2 - ((k:ℝ)+3)*(1/2:ℝ)^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show k+2 = (k+1)+1 by omega, pow_succ]
    ring

private noncomputable def ratio : ℝ := (5/4:ℝ)^7 / (3/2:ℝ)^4

lemma trace_average_bound (t : ℕ) (ht : 0<t) (f : ℕ → ℝ)
    (h : ∀ i ∈ range (7*t), f i ≤ (4*t:ℕ) * ((i+2:ℕ):ℝ)*(1/2:ℝ)^(i+2) +
      (4*t:ℕ)*((5/4:ℝ)^(i+1)/(3/2:ℝ)^(4*t))) :
    (∑ i ∈ range (7*t), f i)/(7*t:ℕ) ≤ 6/7 + 4*(t:ℝ)*ratio^t := by
  have h' (i : ℕ) (hi : i ∈ range (7*t)) :
      f i ≤ (4*t:ℕ) * (((i+2:ℕ):ℝ)*(1/2:ℝ)^(i+2)) + (4*t:ℕ)*ratio^t := by
    apply (h i hi).trans
    rw [mul_assoc]
    gcongr
    have hrat : ratio^t = (5/4:ℝ)^(7*t)/(3/2:ℝ)^(4*t) := by
      rw [ratio, div_pow ((5/4:ℝ)^7) ((3/2:ℝ)^4), ← pow_mul, ← pow_mul]
    rw [hrat]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi)) (by positivity)
  have hs := Finset.sum_le_sum h'
  simp only [sum_add_distrib, ← mul_sum, prefix_id, sum_const, card_range, nsmul_eq_mul] at hs
  apply (div_le_iff₀ (by positivity)).2
  push_cast at hs ⊢
  nlinarith [show 0 ≤ 4*(t:ℝ)*(((7:ℝ)*t+3)*(1/2:ℝ)^(7*t+1)) by positivity]

lemma eventual_small : ∀ᶠ j : ℕ in atTop,
    6/7 + 4*((j+1:ℕ):ℝ)*ratio^(j+1) < (9/10:ℝ) := by
  have hq : 0 ≤ ratio := by norm_num [ratio]
  have hq' : ratio < 1 := by norm_num [ratio]
  have h := (tendsto_self_mul_const_pow_of_lt_one hq hq').comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun j : ℕ => (6/7:ℝ) + 4*(((j+1:ℕ):ℝ)*ratio^(j+1))) atTop (𝓝 (6/7)) := by
    simpa using ((tendsto_const_nhds (x:=(6/7:ℝ))).add ((tendsto_const_nhds (x:=(4:ℝ))).mul h))
  simpa [mul_assoc] using h1.eventually_lt_const (by norm_num : (6/7:ℝ)<9/10)

end OMA.S_mo_462193

open Finset Filter Matrix
open OMA.S_mo_462193

theorem OMA.S_mo_462193.all_large : ∀ᶠ j : ℕ in atTop,
    ∃ P : Matrix (ZMod (4*(j+1))) (ZMod (4*(j+1))) ℝ,
      (∀ a b, 0 ≤ P a b) ∧ (∀ a, ∑ b, P a b = 1) ∧ (∀ b, ∑ a, P a b = 1) ∧
      (∑ i ∈ range (7*(j+1)), (P.transpose * P^(i+1)).trace) /
        (7*(j+1):ℕ) < (9/10:ℝ) := by
  filter_upwards [eventual_small] with j hj
  let n := 4*(j+1)
  have hn : 2≤n := by dsimp [n]; omega
  let f : ℕ → ℝ := fun i => ((lazyCycle n).transpose * lazyCycle n^(i+1)).trace
  obtain ⟨h0, hr, hc⟩ := lazy_stochastic n
  refine ⟨lazyCycle n, h0, hr, hc, ?_⟩
  apply lt_of_le_of_lt (trace_average_bound (j+1) (by omega) f ?_) hj
  intro i _
  unfold f
  rw [lazy_trace]
  exact trace_sum_bound n (i+1) hn (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462193.main) := by
  intro h
  obtain ⟨j, P, h0, hr, hc, hgap⟩ := all_large.exists
  let n := 4*(j+1)
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  let π : ZMod n → ℝ := fun _ => (n:ℝ)⁻¹
  have hp : ∀ i, 0 < π i := fun _ => inv_pos.mpr hn
  have mass : (∑ i, π i) = 1 := by simp [π, ZMod.card, hn.ne']
  have stat (a : ZMod n) : ∑ i, π i*P i a = π a := by
    have ha : (∑ i : ZMod n, P i a) = 1 := hc a
    simp only [π, ← Finset.mul_sum, ha, mul_one]
  have rev : reversal P π = P.transpose := by
    ext i k
    simp [reversal, π, hn.ne']
  have hf := h (ZMod n) P π h0 hr hp mass stat (7*(j+1)) (by positivity)
  rw [rev] at hf
  linarith
