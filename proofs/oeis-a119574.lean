import OMAStatements.S_oeis_a119574

/-!
# The generating function for A119574

Harvey Dale's conjecture and Sela Fried's published proof are linked at
https://oeis.org/A119574. We obtain the series from the Catalan quadratic
identity by applying the formal differential operator f ↦ X f′ + f twice.
-/

open PowerSeries OMA.S_oeis_a119574

private noncomputable def catQ : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

private theorem coeff_catQ (n : ℕ) : coeff n catQ = (catalan n : ℚ) := by
  simp [catQ, coeff_map]

private theorem catQ_eq : catQ^2 * X + 1 = catQ := by
  simpa [catQ] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one

private theorem a_eq (n : ℕ) : a n = (catalan n : ℚ) * ((n : ℚ)+2)^2 := by
  have h : ((2*n).choose n : ℚ) = ((n : ℚ)+1)*(catalan n : ℚ) := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).symm
  unfold a
  rw [h]
  field_simp

private noncomputable def weighted (f : PowerSeries ℚ) :=
  X * derivative ℚ f + f

private lemma coeff_weighted (n : ℕ) (f : PowerSeries ℚ) :
    coeff n (weighted f) = ((n : ℚ)+1) * coeff n f := by
  cases n with
  | zero => simp [weighted]
  | succ n =>
    simp only [weighted, map_add, coeff_succ_X_mul, coeff_derivative, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma weighted_twice (f : PowerSeries ℚ) :
    weighted (weighted f) =
    X^2 * derivative ℚ (derivative ℚ f) + 3*X*derivative ℚ f + f := by
  simp [weighted, Derivation.leibniz, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a119574.main := by
  let s : PowerSeries ℚ := 1-2*(X*catQ)
  have sqs : s^2 = 1-4*X := by
    dsimp [s]
    linear_combination 4*X * catQ_eq
  refine ⟨s, by simp [s], sqs, ?_⟩
  have hcoeff : 2*(X*PowerSeries.mk a) = 1-weighted (weighted s) := by
    ext n
    rw [two_mul, map_add, map_sub, coeff_weighted, coeff_weighted]
    cases n with
    | zero => simp [s]
    | succ n =>
      simp [s, two_mul, coeff_succ_X_mul, coeff_catQ, a_eq]
      ring
  have h1 : s * derivative ℚ s = -2 := by
    have h := congrArg (derivative ℚ) sqs
    have hfour : derivative ℚ (4 : PowerSeries ℚ) = 0 := (derivative ℚ).map_natCast 4
    simp [Derivation.leibniz, smul_eq_mul, hfour] at h
    apply mul_left_cancel₀ (show (2 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hq : constantCoeff (R := ℚ) (1+1) = 0 := by
        rw [show (1+1 : PowerSeries ℚ) = 2 by ring, hz, map_zero]
      rw [map_add, map_one] at hq
      norm_num at hq)
    simpa only [show (2 : PowerSeries ℚ)*(-2) = -4 by ring] using h
  have h2 : s * derivative ℚ (derivative ℚ s) + (derivative ℚ s)^2 = 0 := by
    have h := congrArg (derivative ℚ) h1
    have htwo : derivative ℚ (2 : PowerSeries ℚ) = 0 := (derivative ℚ).map_natCast 2
    simpa [Derivation.leibniz, smul_eq_mul, sq, add_comm, htwo] using h
  have h3 : s^3 * derivative ℚ (derivative ℚ s) = -4 := by
    linear_combination s^2 * h2 - (s * derivative ℚ s - 2) * h1
  rw [weighted_twice] at hcoeff
  calc
    _ = s^3 * (2*(X*PowerSeries.mk a)) := by ring
    _ = s^3 * (1-(X^2 * derivative ℚ (derivative ℚ s) + 3*X*derivative ℚ s + s)) := by rw [hcoeff]
    _ = s^3 - (s^2)^2 - 3*X*s^2*(s*derivative ℚ s) -
        X^2*(s^3*derivative ℚ (derivative ℚ s)) := by ring
    _ = _ := by rw [h1, h3, sqs]; ring
