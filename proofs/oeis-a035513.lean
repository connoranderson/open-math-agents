import OMAStatements.S_oeis_a035513

/-! A constructive proof of Kimberling’s residue-pair conjecture. An odd-indexed
Fibonacci approximation supplies a positive step of size less than one. -/

namespace OMA.Wythoff

/-- Odd-indexed Fibonacci multiples of the golden ratio approach integers from above. -/
theorem goldenRatio_approx_above (m : ℕ) (hm : 0 < m) :
    ∃ q h : ℕ, ∃ δ : ℝ, 0 < δ ∧ (m : ℝ) * δ < 1 ∧
      (q : ℝ) * Real.goldenRatio = (h : ℝ) + δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < -Real.goldenConj := neg_pos.mpr Real.goldenConj_neg
  have hl : -Real.goldenConj < 1 := by linarith [Real.neg_one_lt_goldenConj]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hm') hl
  let n := 2 * k + 1
  have hodd : Odd n := odd_two_mul_add_one k
  have hsmall : (-Real.goldenConj) ^ n < 1 / (m : ℝ) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hl.le (show k ≤ n by dsimp [n]; omega)) hk
  refine ⟨Nat.fib n, Nat.fib (n + 1), (-Real.goldenConj) ^ n, pow_pos hp _, ?_, ?_⟩
  · simpa only [mul_comm] using (lt_div_iff₀ hm').mp hsmall
  · rw [hodd.neg_pow, mul_comm]
    linarith [Real.fib_succ_sub_goldenRatio_mul_fib n]


/-- After fixing a row residue, steps by `m*q` move its golden-ratio multiple by
an integer multiple of `m` plus a positive quantity less than one. -/
lemma hit_residues {m : ℕ} [NeZero m] (u v : ZMod m)
    {q h : ℕ} {δ : ℝ} (hd : 0 < δ) (hsmall : (m:ℝ)*δ < 1)
    (hφ : (q:ℝ) * Real.goldenRatio = (h:ℝ) + δ) :
    ∃ r : ℕ, (r : ZMod m) = u ∧
      ((⌊((r:ℝ)+1)*Real.goldenRatio⌋₊ : ℕ) : ZMod m) = v := by
  let x := ((u.val : ℝ) + 1) * Real.goldenRatio
  let step := (m : ℝ) * δ
  have hm : 0 < m := NeZero.pos m
  have hs : 0 < step := mul_pos (by exact_mod_cast hm) hd
  let L := v.val + m * ⌈x⌉₊
  have hxL : x ≤ (L : ℝ) := by
    apply (Nat.le_ceil x).trans
    exact_mod_cast (show ⌈x⌉₊ ≤ L by dsimp [L]; nlinarith only [Nat.mul_le_mul_right ⌈x⌉₊ hm])
  let t := ⌈((L : ℝ) - x) / step⌉₊
  have hlo : (L : ℝ) - x ≤ (t : ℝ)*step := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hhi : (t : ℝ)*step < (L : ℝ) - x + step := by
    have hceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hxL) hs.le)
    have hmul := mul_lt_mul_of_pos_right hceil hs
    simpa only [add_mul, div_mul_cancel₀ _ hs.ne', one_mul, t] using hmul
  let r := u.val + m*t*q
  have hxid : ((r:ℝ)+1)*Real.goldenRatio = x + (t:ℝ)*step + (m*t*h : ℕ) := by
    dsimp [r,x,step]
    push_cast
    linear_combination (m:ℝ)*t*hφ
  have hfloor : ⌊((r:ℝ)+1)*Real.goldenRatio⌋₊ = L + m*t*h := by
    apply (Nat.floor_eq_iff (mul_nonneg (by positivity) Real.goldenRatio_pos.le)).mpr
    rw [hxid]
    push_cast
    have hsmall' : step < 1 := hsmall
    constructor <;> linarith
  refine ⟨r, ?_, ?_⟩
  · simp [r]
  · rw [hfloor]
    simp [L]

end OMA.Wythoff

theorem OMA.solution : type_of% @OMA.S_oeis_a035513.main := by
  intro m hm
  have hm0 : 0 < m := by omega
  let : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨q,h,δ,hd,hsmall,hφ⟩ := OMA.Wythoff.goldenRatio_approx_above m hm0
  have hall : Function.Surjective (fun r : ℕ => (((OMA.S_oeis_a035513.firstTwo r).1 : ZMod m),
      ((OMA.S_oeis_a035513.firstTwo r).2 : ZMod m))) := by
    rintro ⟨x,y⟩
    -- Invert (r,f) ↦ (r+f,r+2f) over ZMod m.
    obtain ⟨r, hr, hf⟩ := OMA.Wythoff.hit_residues (2*x-y) (y-x) hd hsmall hφ
    refine ⟨r, Prod.ext ?_ ?_⟩ <;> simp only [OMA.S_oeis_a035513.firstTwo, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat] <;> rw [hr,hf] <;> ring
  rw [Set.range_eq_univ.mpr hall, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [sq]
