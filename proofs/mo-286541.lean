import OMAStatements.S_mo_286541

/-!
# A triangular reduction for Cigler's Hankel determinant quotient

Johann Cigler reported a J-fraction proof on MathOverflow and asked for
a direct row and column argument. For moments with unit constant term,
the triangular Toeplitz matrix of the reciprocal series reduces the Hankel
determinant to a minor of its reciprocal coefficients. Pascal's recurrence
compares the two reciprocal series without a continued fraction.
Source: https://mathoverflow.net/questions/286541 (CC BY-SA 3.0).
Credit: @connoranderson
-/

open PowerSeries OMA.S_mo_286541
namespace Cigler

noncomputable def Bino (s r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (((s+1)*n+r).choose n : ℚ)

private lemma bino_step (s r : ℕ) :
    Bino s (r+1) = Bino s r + Bino s (r+(s+1))*X := by
  ext n
  cases n with
  | zero => simp [Bino]
  | succ n =>
    simp only [map_add, coeff_succ_mul_X, Bino, coeff_mk]
    rw [show (s+1)*(n+1)+(r+1) = ((s+1)*(n+1)+r)+1 by ring,
      Nat.choose_succ_succ', Nat.cast_add]
    rw [show (s+1)*n + (r+(s+1)) = (s+1)*(n+1)+r by ring]
    ring

private lemma first_step (s : ℕ) :
    Bino s 0 = 1 + C (s+1 : ℚ) * Bino s s * X := by
  ext n
  cases n with
  | zero => simp [Bino]
  | succ n =>
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero _), zero_add, coeff_succ_mul_X, coeff_C_mul]
    simp only [Bino, coeff_mk, Nat.add_zero]
    have e := Nat.add_one_mul_choose_eq ((s+1)*n+s) n
    have he : (s+1)*n+s+1 = (s+1)*(n+1) := by ring
    rw [he] at e
    have he' : (s+1)*Nat.choose ((s+1)*n+s) n = Nat.choose ((s+1)*(n+1)) (n+1) := by
      apply Nat.mul_right_cancel (m := n+1) (by omega)
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using e
    exact_mod_cast he'.symm

noncomputable def Ran (s : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | r+1 => C (s+1 : ℚ) * Bino s r - C (s : ℚ) * Bino s (r+1)

private lemma ran_step (s r : ℕ) :
    Ran s (r+1) = Ran s r + Ran s (r+(s+1))*X := by
  cases r with
  | zero =>
    simp only [Ran, zero_add]
    rw [bino_step s 0]
    simp only [zero_add]
    have h := first_step s
    have hc : C (s+1 : ℚ) = C (s : ℚ) + 1 := by simp
    rw [hc] at h ⊢
    rw [show Nat.add 0 s = s from Nat.zero_add s]
    linear_combination h
  | succ r =>
    simp only [Ran]
    rw [show Nat.add (r+1) s = r+(s+1) by change (r+1)+s = _; omega]
    rw [show r+(s+1)+1 = (r+1)+(s+1) by omega]
    linear_combination C (s+1 : ℚ) * (bino_step s r) -
      C (s : ℚ) * (bino_step s (r+1))

private lemma bino_ran (s r : ℕ) : Bino s 0 * Ran s r = Bino s r := by
  ext n
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [Ran]
    | succ r => simp [Ran, Bino, coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    induction r with
    | zero => simp [Ran]
    | succ r hr =>
      rw [ran_step, mul_add, ← mul_assoc, map_add, coeff_succ_mul_X, hr, ih,
        bino_step s r, map_add, coeff_succ_mul_X]

private lemma ran_one_coeff (s n : ℕ) : coeff n (Ran s 1) = fussCatalan (s+1) n := by
  simp only [Ran, map_sub, coeff_C_mul, Bino, coeff_mk, Nat.add_zero,
    fussCatalan, binomialMoment, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have e := Nat.choose_mul_succ_eq ((s+1)*n) n
  have hh : (s+1)*n+1-n = s*n+1 := by rw [Nat.add_mul, one_mul]; omega
  rw [hh] at e
  have h : (Nat.choose ((s+1)*n) n : ℚ) * (((s : ℚ)+1)*n+1) =
      Nat.choose ((s+1)*n+1) n * ((s : ℚ)*n+1) := by exact_mod_cast e
  have hn : (s : ℚ)*n+1 ≠ 0 := by positivity
  apply (eq_div_iff hn).2
  linear_combination (s : ℚ)*h

private lemma reciprocal (s : ℕ) :
    (Bino s 0)⁻¹ = C (s+1 : ℚ) * (Ran s 1)⁻¹ - C (s : ℚ) := by
  let A := Bino s 0
  let B := Ran s 1
  have a : constantCoeff A ≠ 0 := by simp [A, Bino]
  have b : constantCoeff B ≠ 0 := by simp [B, Ran, Bino]
  have ai := PowerSeries.inv_mul_cancel A a
  have bi := PowerSeries.inv_mul_cancel B b
  have ab : A * B = Bino s 1 := bino_ran s 1
  have h : B = C (s+1 : ℚ)*A - C (s : ℚ)*(A*B) := by rw [ab]; rfl
  change A⁻¹ = C (s+1 : ℚ) * B⁻¹ - C (s : ℚ)
  calc
    A⁻¹ = (A⁻¹ * B⁻¹) * B := by rw [mul_assoc, bi, mul_one]
    _ = (A⁻¹ * B⁻¹) * (C (s+1 : ℚ)*A - C (s : ℚ)*(A*B)) := congrArg _ h
    _ = C (s+1 : ℚ)*B⁻¹*(A⁻¹*A) - C (s : ℚ)*(A⁻¹*A)*(B⁻¹*B) := by ring
    _ = _ := by rw [ai, bi]; ring
end Cigler

open PowerSeries OMA.S_mo_286541
namespace Cigler

private def toe (a : ℕ → ℚ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => if j.val ≤ i.val then a (i.val-j.val) else 0

private def splitEntry (g : ℕ → ℚ) (i j : ℕ) : ℚ :=
  if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then 0 else -g (i+j)

private def reduced (g : ℕ → ℚ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => splitEntry g i.val j.val

private lemma toe_det (a : ℕ → ℚ) (a0 : a 0 = 1) (n : ℕ) : (toe a n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [toe, a0]
  · intro i j hij
    change (if j.val ≤ i.val then a (i.val-j.val) else 0) = 0
    exact if_neg (not_le.mpr (show i.val < j.val from hij))

private lemma finite_prefix {N : ℕ} (i : Fin N) (f : ℕ → ℚ) :
    (∑ l : Fin N, if l.val ≤ i.val then f l.val else 0) =
      ∑ l ∈ Finset.range (i.val+1), f l := by
  rw [Finset.sum_fin_eq_sum_range]
  calc
    _ = ∑ l ∈ Finset.range N, if l ≤ i.val then f l else 0 :=
      Finset.sum_congr rfl fun l hl => by simp [Finset.mem_range.mp hl]
    _ = ∑ l ∈ Finset.range (i.val+1), if l ≤ i.val then f l else 0 := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro l _ hl
      simp only [Finset.mem_range] at hl
      simp [show ¬ l ≤ i.val by omega]
    _ = _ := Finset.sum_congr rfl fun l hl => by
      simp [Nat.le_of_lt_succ (Finset.mem_range.mp hl)]

private lemma toe_hankel {a g : ℕ → ℚ} (g0 : g 0 = 1)
    (conv : ∀ m : ℕ, 0 < m → (∑ l ∈ Finset.range (m+1), g l * a (m-l)) = 0)
    (n : ℕ) : toe g n * hankel a n = reduced g n * (toe a n).transpose := by
  ext i j
  simp only [Matrix.mul_apply, toe, hankel, reduced, Matrix.of_apply, Matrix.transpose_apply,
    ite_mul, zero_mul, mul_ite, mul_zero]
  rw [finite_prefix i (fun l => g (i.val-l)*a (l+j.val)),
    finite_prefix j (fun l => splitEntry g i.val l * a (j.val-l))]
  by_cases iz : i.val = 0
  · simp [iz, splitEntry, g0]
  · rw [Finset.sum_range_succ' (fun l => splitEntry g i.val l * a (j.val-l))]
    simp only [splitEntry, if_neg iz, Nat.succ_ne_zero, if_false, if_true, zero_mul, add_zero,
      neg_mul, Finset.sum_neg_distrib]
    apply eq_neg_of_add_eq_zero_left
    have h := conv (i.val+j.val) (by omega)
    rw [show i.val+j.val+1 = (i.val+1)+j.val by omega, Finset.sum_range_add] at h
    convert h using 1
    congr 1
    · rw [← Finset.sum_range_reflect (fun l => g l * a (i.val+j.val-l)) (i.val+1)]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      simp only [Nat.add_sub_cancel]
      rw [show i.val+j.val-(i.val-l)=l+j.val by omega]
    · apply Finset.sum_congr rfl
      intro l _
      congr 2 <;> omega

private lemma reduced_det (g : ℕ → ℚ) (n : ℕ) :
    (reduced g n).det = (Matrix.of fun i j : Fin n => -g (i.val+j.val+2)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [reduced, Matrix.of_apply, Fin.val_zero, splitEntry, if_true, Fin.val_succ,
    Nat.succ_ne_zero, if_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, pow_zero,
    mul_one, one_mul]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma normalize_hankel (A : PowerSeries ℚ) (hA : constantCoeff A = 1) (n : ℕ) :
    (hankel (fun i => coeff i A) n).det =
      (Matrix.of fun i j : Fin n => -coeff (i.val+j.val+2) A⁻¹).det := by
  let a := fun i => coeff i A
  let g := fun i => coeff i A⁻¹
  have a0 : a 0 = 1 := by simpa [a, coeff_zero_eq_constantCoeff_apply] using hA
  have g0 : g 0 = 1 := by simp [g, coeff_zero_eq_constantCoeff_apply, hA]
  have h := toe_hankel (a := a) g0 (fun m hm => by
    have hc := congrArg (coeff m) (PowerSeries.inv_mul_cancel A (by rw [hA]; decide))
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one, if_neg (by omega)] at hc
    exact hc) n
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, toe_det _ a0, toe_det _ g0,
    one_mul, mul_one, reduced_det] at e
  exact e
end Cigler

namespace Cigler
open PowerSeries OMA.S_mo_286541

theorem identity (s n : ℕ) :
    (hankel (binomialMoment (s+1)) n).det =
      ((s+1 : ℕ) : ℚ)^n * (hankel (fussCatalan (s+1)) n).det := by
  have ha : binomialMoment (s+1) = fun i => coeff i (Bino s 0) := by
    funext i
    simp [binomialMoment, Bino]
  have hb : fussCatalan (s+1) = fun i => coeff i (Ran s 1) := funext fun i => (ran_one_coeff s i).symm
  rw [ha, hb, normalize_hankel _ (by simp [Bino]), normalize_hankel _ (by simp [Ran, Bino])]
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => -coeff (i.val+j.val+2) (Ran s 1)⁻¹
  have e : (Matrix.of fun i j : Fin n => -coeff (i.val+j.val+2) (Bino s 0)⁻¹) =
      (s+1 : ℚ) • M := by
    ext i j
    simp only [Matrix.of_apply, reciprocal, map_sub, coeff_C_mul, coeff_C, Matrix.smul_apply,
      M, smul_eq_mul]
    simp
  rw [e, Matrix.det_smul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

end Cigler

theorem OMA.solution : type_of% @OMA.S_mo_286541.main := by
  intro k hk n
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact Cigler.identity s n

/-! ## The nonvanishing denominator

The binomial moments factor as scaled beta moments. Each beta Hankel
matrix is a positive definite Gram matrix of monomials; Schur products
preserve strict positive definiteness. The determinant identity then gives
positivity for the Fuss-Catalan denominator whenever k is at least two. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
namespace Cigler

private lemma beta_density_nn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · simp [betaPDFReal, hx]

private lemma density_mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, betaPDFReal a b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (beta_density_nn ha hb))
    (stronglyMeasurable_betaPDFReal _ _).aestronglyMeasurable]
  change (∫⁻ x, betaPDF a b x).toReal = 1
  rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]

noncomputable def betaMoment (a b : ℝ) (m : ℕ) : ℝ := beta (a+m) b / beta a b

private lemma density_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) (x : ℝ) :
    x^m * betaPDFReal a b x = betaMoment a b m * betaPDFReal (a+m) b x := by
  by_cases hx : 0 < x ∧ x < 1
  · simp only [betaPDFReal, if_pos hx, betaMoment]
    rw [show a+(m:ℝ)-1 = (a-1)+m by ring, Real.rpow_add hx.1, Real.rpow_natCast]
    have h := (beta_pos ha hb).ne'
    have h' := (beta_pos (show 0 < a+m by positivity) hb).ne'
    field_simp
  · simp [betaPDFReal, hx]

private lemma beta_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ => x^m * betaPDFReal a b x) := by
  simp_rw [density_shift ha hb m]
  apply Integrable.const_mul
  by_contra h
  have e := density_mass (show 0 < a+m by positivity) hb
  rw [integral_undef h] at e
  norm_num at e

private lemma beta_moment_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    betaMoment a b m = ∫ x : ℝ, x^m * betaPDFReal a b x := by
  simp_rw [density_shift ha hb m]
  rw [integral_const_mul, density_mass (by positivity) hb, mul_one]

private lemma gram_pos {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hmass : ∫ x, w x ≠ 0)
    (hm : ∀ m : ℕ, Integrable (fun x : ℝ => x^m*w x)) (n : ℕ) :
    (Matrix.of fun i j : Fin n => ∫ x : ℝ, x^(i.val+j.val)*w x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, add_comm]
  · intro v hv
    let p : Polynomial ℝ := ∑ i : Fin n, Polynomial.monomial i.val (v i)
    have hp : p ≠ 0 := by
      intro h
      apply hv
      funext j
      have e := congrArg (fun q : Polynomial ℝ => q.coeff j.val) h
      simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using e
    let f := fun x : ℝ => (p.eval x)^2*w x
    have expand (x : ℝ) : f x =
        ∑ i : Fin n, ∑ j : Fin n, v i * (x^(i.val+j.val)*w x) * v j := by
      simp only [f, p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, sq, Finset.sum_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    have hij (i j : Fin n) : Integrable (fun x : ℝ => v i * (x^(i.val+j.val)*w x) * v j) :=
      ((hm _).const_mul _).mul_const _
    have hf : Integrable f := by
      simp_rw [show f = _ from funext expand]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j
    have eval : ∫ x, f x = star v ⬝ᵥ ((Matrix.of fun i j : Fin n =>
        ∫ x : ℝ, x^(i.val+j.val)*w x) *ᵥ v) := by
      rw [show f = _ from funext expand, integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hij i j]
      simp_rw [integral_finsetSum _ fun j _ => hij _ j, integral_mul_const, integral_const_mul]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← eval]
    have fnn (x : ℝ) : 0 ≤ f x := mul_nonneg (sq_nonneg _) (hw _)
    refine lt_of_le_of_ne (integral_nonneg fnn) ?_
    intro bad
    have hfzero := (integral_eq_zero_iff_of_nonneg fnn hf).mp bad.symm
    have roots : ∀ᵐ x : ℝ, ¬ p.IsRoot x := by
      rw [ae_iff]
      simpa using (Polynomial.finite_setOfPred_isRoot hp).measure_zero (μ := volume)
    apply hmass
    calc
      ∫ x, w x = ∫ _x : ℝ, (0:ℝ) := integral_congr_ae (by
        filter_upwards [roots, hfzero] with x hx he
        change p.eval x ≠ 0 at hx
        change (p.eval x)^2*w x = 0 at he
        exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx))
      _ = 0 := by simp

private lemma beta_pd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (Matrix.of fun i j : Fin n => betaMoment a b (i.val+j.val)).PosDef := by
  simp_rw [beta_moment_eq ha hb]
  exact gram_pos (beta_density_nn ha hb) (by rw [density_mass ha hb]; norm_num) (beta_integrable ha hb) n
end Cigler

open ProbabilityTheory Matrix
namespace Cigler
private def progression (p r m : ℕ) : ℝ := ∏ t ∈ Finset.range m, ((p:ℝ)*t+r+1)

private lemma progression_ne (p r m : ℕ) : progression p r m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)

private lemma factorial_blocks (p m : ℕ) :
    (Nat.factorial (p*m) : ℝ) = ∏ r ∈ Finset.range p, progression p r m := by
  induction m with
  | zero => simp [progression]
  | succ m ih =>
    have hf (j : ℕ) : (Nat.factorial (p*m+j) : ℝ) =
        Nat.factorial (p*m) * ∏ r ∈ Finset.range j, ((p:ℝ)*m+r+1) := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, hj, Finset.prod_range_succ]
        push_cast
        ring
    rw [Nat.mul_succ, hf, ih]
    simp [progression, Finset.prod_range_succ, Finset.prod_mul_distrib]

private lemma progression_last (q m : ℕ) :
    progression (q+1) q m = (q+1 : ℝ)^m * Nat.factorial m := by
  induction m with
  | zero => simp [progression]
  | succ m ih =>
    rw [show progression (q+1) q (m+1) = progression (q+1) q m *
      (((q+1 : ℕ):ℝ)*m+q+1) from Finset.prod_range_succ _ _, ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

private lemma choose_product (q m : ℕ) :
    (Nat.choose ((q+1)*m) m : ℝ) = (q+1 : ℝ)^m *
      ∏ r ∈ Finset.range q, progression (q+1) r m / progression q r m := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := (q+1)*m) (k := m) (by nlinarith)
  rw [show (q+1)*m-m=q*m by rw [Nat.add_mul, one_mul]; omega] at h
  have h' : (Nat.choose ((q+1)*m) m : ℝ) * Nat.factorial m * Nat.factorial (q*m) =
      Nat.factorial ((q+1)*m) := by exact_mod_cast h
  rw [factorial_blocks (q+1) m, Finset.prod_range_succ, progression_last, factorial_blocks q m] at h'
  rw [Finset.prod_div_distrib]
  have hn : (∏ r ∈ Finset.range q, progression q r m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => progression_ne q r m
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  field_simp
  apply (mul_right_cancel₀ hm)
  linear_combination h'

private lemma beta_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    beta (a+(m+1:ℕ)) b / beta a b =
      (beta (a+m) b / beta a b) * ((a+m)/(a+b+m)) := by
  simp only [Nat.cast_add, Nat.cast_one, beta]
  rw [show a+(m+1)=a+m+1 by ring, show a+m+1+b=(a+m+b)+1 by ring,
    Real.Gamma_add_one (by positivity : a+m ≠ 0), Real.Gamma_add_one (by positivity : a+m+b ≠ 0)]
  rw [show a+b+m=a+m+b by ring]
  ring_nf
  field_simp

private lemma progression_beta {p q r : ℕ} (hpq : q < p) (hq : 0 < q) (m : ℕ) :
    progression p r m / progression q r m =
      ((p:ℝ)/q)^m * (beta (((r+1 : ℝ)/p)+m) (((r+1 : ℝ)/q)-((r+1 : ℝ)/p)) /
        beta ((r+1 : ℝ)/p) (((r+1 : ℝ)/q)-((r+1 : ℝ)/p))) := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have pp : (q:ℝ) < p := by exact_mod_cast hpq
  have pp' : (0:ℝ) < p := lt_trans qp pp
  have ha : 0 < (r+1 : ℝ)/p := by positivity
  have hb : 0 < (r+1 : ℝ)/q-(r+1 : ℝ)/p :=
    sub_pos.mpr (div_lt_div_of_pos_left (by positivity) qp pp)
  induction m with
  | zero => simp [progression, (beta_pos ha hb).ne']
  | succ m ih =>
    simp only [progression, Finset.prod_range_succ] at ih ⊢
    rw [mul_div_mul_comm, ih, pow_succ, beta_step ha hb]
    have h₁ : ((q:ℝ)*m+r+1) ≠ 0 := by positivity
    have step : ((p:ℝ)*m+r+1)/((q:ℝ)*m+r+1) =
        ((p:ℝ)/q)*(((r+1 : ℝ)/p+m) /
        ((r+1 : ℝ)/p+((r+1 : ℝ)/q-(r+1 : ℝ)/p)+m)) := by
      rw [show (r+1 : ℝ)/p+((r+1 : ℝ)/q-(r+1 : ℝ)/p)+m=(r+1 : ℝ)/q+m by ring]
      have hb' : ((r+1 : ℝ)/q+m) ≠ 0 := by positivity
      field_simp [pp'.ne', qp.ne']
      ring
    rw [step]
    ring

private lemma geometric_scale {u : ℕ → ℝ} {n : ℕ}
    (hu : (Matrix.of fun i j : Fin n => u (i.val+j.val)).PosDef) {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun i j : Fin n => c^(i.val+j.val)*u (i.val+j.val)).PosDef := by
  let D := Matrix.diagonal fun i : Fin n => c^i.val
  have hi : Function.Injective D.mulVec := by
    intro f g h
    funext i
    have e := congrFun h i
    simp only [D, Matrix.mulVec_diagonal] at e
    exact mul_left_cancel₀ (pow_ne_zero _ hc) e
  convert hu.conjTranspose_mul_mul_same hi using 1
  ext i j
  simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, pow_add, mul_right_comm]
end Cigler

namespace Cigler
open Matrix ProbabilityTheory OMA.S_mo_286541

private lemma partial_products {f : ℕ → ℕ → ℝ} {n : ℕ}
    (hf : ∀ r, (Matrix.of fun i j : Fin n => f r (i.val+j.val)).PosDef)
    (v : ℕ) : (Matrix.of fun i j : Fin n => ∏ r ∈ Finset.range (v+1), f r (i.val+j.val)).PosDef := by
  induction v with
  | zero => simpa using hf 0
  | succ v ih =>
    have he : (Matrix.of fun i j : Fin n => ∏ r ∈ Finset.range (v+1+1), f r (i.val+j.val)) =
        Matrix.hadamard (Matrix.of fun i j : Fin n => ∏ r ∈ Finset.range (v+1), f r (i.val+j.val))
          (Matrix.of fun i j : Fin n => f (v+1) (i.val+j.val)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.hadamard_apply, Finset.prod_range_succ]
    rw [he]
    exact ih.hadamard (hf (v+1))

private theorem binomial_pos (v n : ℕ) :
    0 < (hankel (binomialMoment (v+2)) n).det := by
  let q := v+1
  let p := q+1
  have qp : 0 < q := by dsimp [q]; omega
  have hpq : q < p := by dsimp [p]; omega
  have qr : (0:ℝ) < q := by exact_mod_cast qp
  have pr : (q:ℝ) < p := by exact_mod_cast hpq
  have pp : (0:ℝ) < p := qr.trans pr
  let u := fun r m => progression p r m / progression q r m
  have up (r : ℕ) : (Matrix.of fun i j : Fin (n+1) => u r (i.val+j.val)).PosDef := by
    have ha : 0 < (r+1 : ℝ)/p := by positivity
    have hb : 0 < (r+1 : ℝ)/q-(r+1 : ℝ)/p := sub_pos.mpr (div_lt_div_of_pos_left (by positivity) qr pr)
    simpa only [u, progression_beta hpq qp, betaMoment] using
      geometric_scale (beta_pd ha hb (n+1)) (show (p:ℝ)/q ≠ 0 by positivity)
  have total := geometric_scale (u := fun m => ∏ r ∈ Finset.range (v+1), u r m)
    (n := n+1) (partial_products up v) pp.ne'
  have h : (Matrix.of fun i j : Fin (n+1) =>
      (p:ℝ)^(i.val+j.val) * ∏ r ∈ Finset.range (v+1), u r (i.val+j.val)) =
      (hankel (binomialMoment (v+2)) n).map (Rat.castHom ℝ) := by
    ext i j
    simpa [q, p, u, hankel, binomialMoment] using (choose_product (v+1) (i.val+j.val)).symm
  rw [h] at total
  have ht := total.det_pos
  have hcast := Rat.cast_det (F := ℝ) (hankel (binomialMoment (v+2)) n)
  have hpdet : 0 < ((hankel (binomialMoment (v+2)) n).det : ℝ) := hcast.symm ▸ ht
  exact_mod_cast hpdet

theorem denominator_positive {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    0 < (hankel (fussCatalan k) n).det := by
  obtain ⟨v, rfl⟩ : ∃ v, k = v+2 := ⟨k-2, by omega⟩
  have h := binomial_pos v n
  rw [identity (v+1) n] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem literal_quotient {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (hankel (binomialMoment k) n).det / (hankel (fussCatalan k) n).det = (k:ℚ)^n := by
  apply (div_eq_iff (denominator_positive hk n).ne').2
  obtain ⟨s, rfl⟩ : ∃ s, k = s+1 := ⟨k-1, by omega⟩
  exact identity s n

theorem degenerate_denominator (n : ℕ) : (hankel (fussCatalan 1) (n+1)).det = 0 := by
  apply Matrix.det_zero_of_row_eq (i := (0 : Fin (n+2))) (j := (0 : Fin (n+1)).succ)
    (Fin.succ_ne_zero _).symm
  ext j
  simp [hankel, fussCatalan, binomialMoment]
end Cigler
