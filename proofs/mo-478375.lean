import OMAStatements.S_mo_478375

/-!
Chari and Pressley, *A Guide to Quantum Groups*, Lemma 9.3.6.
Source: https://mathoverflow.net/questions/478375 . Fedor Petrov and Sam Hopkins
explain why specialization is taken after the quantum factorials are cancelled.
The proof below factors each block of the generating product over the powers of
the square of the primitive root and extracts coefficients modulo its order.
-/

namespace OMA.S_mo_478375
open Finset Polynomial

private lemma generating_degree (q : ℂ) (r : ℕ) : (generating q r).natDegree = r := by
  unfold generating
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, mul_one]

private lemma full_block {l : ℕ} (hl : 0 < l) (ho : Odd l) {q : ℂ}
    (hq : IsPrimitiveRoot q l) : generating q l = X^l + 1 := by
  have h := X_pow_sub_C_eq_prod (hq.pow_of_coprime 2 ho.coprime_two_left) hl
    (ho.neg_one_pow (α := ℂ))
  simpa [generating] using h.symm

private lemma split_blocks {l : ℕ} (hl : 0 < l) (ho : Odd l) {q : ℂ}
    (hq : IsPrimitiveRoot q l) (k a : ℕ) :
    generating q (k*l+a) = generating q a * (X^l+1)^k := by
  have hstep (n : ℕ) : generating q (l+n) = generating q l * generating q n := by
    unfold generating
    rw [prod_range_add]
    have h₂ : (q^2)^l=1 := (hq.pow_of_coprime 2 ho.coprime_two_left).pow_eq_one
    simp only [pow_add, h₂, one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k+1)*l+a=l+(k*l+a) by ring, hstep, ih, full_block hl ho hq, pow_succ]
    ring

private lemma coeff_residue {l : ℕ} (hl : 0 < l) (A B : ℂ[X]) (hA : A.natDegree < l)
    (s : ℕ) : (A * expand ℂ l B).coeff s = A.coeff (s%l) * B.coeff (s/l) := by
  classical
  have hs : s%l + s/l*l = s := Nat.mod_add_div' _ _
  rw [coeff_mul, Finset.sum_eq_single_of_mem (s%l,s/l*l) (by simpa using hs),
    coeff_expand_mul hl]
  rintro ⟨i,j⟩ hij hne
  rw [coeff_expand hl]
  split_ifs with hd
  · obtain hi | hi := lt_or_ge A.natDegree i
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · have h : i+j=s := by simpa using hij
      have he : i = s%l := by
        rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt (hi.trans_lt hA),
          add_zero, Nat.mod_eq_of_lt (hi.trans_lt hA)]
      exact (hne (Prod.ext he (by dsimp; omega))).elim
  · simp

private lemma phase_periodic {l : ℕ} (hl : 0 < l) {q : ℂ} (hq : IsPrimitiveRoot q l)
    (r s : ℕ) : q ^ (((s:ℤ)-r)*((r:ℤ)-1)) =
      q ^ ((((s%l:ℕ):ℤ)-(r%l:ℕ))*(((r%l:ℕ):ℤ)-1)) := by
  let u := (hq.isUnit hl.ne').unit
  have hu : IsPrimitiveRoot u l := hq.isUnit_unit hl.ne'
  have hm (a : ℕ) : (a:ℤ) ≡ (a%l:ℕ) [ZMOD l] :=
    Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])
  have e : u ^ (((s:ℤ)-r)*((r:ℤ)-1)) =
      u ^ ((((s%l:ℕ):ℤ)-(r%l:ℕ))*(((r%l:ℕ):ℤ)-1)) := by
    rw [zpow_eq_zpow_iff_modEq, hu.eq_orderOf.symm]
    exact ((hm s).sub (hm r)).mul ((hm r).sub (Int.ModEq.refl _))
  simpa [u] using congrArg (fun w : ℂˣ => (w:ℂ)) e

end OMA.S_mo_478375

namespace OMA.S_mo_478375
open Finset Polynomial

/-- The symmetric quantum integer from Chari and Pressley's factorial expression. -/
noncomputable def quantumInt (q : ℂ) (j : ℕ) : ℂ :=
  (q ^ (j:ℤ) - q ^ (-(j:ℤ))) / (q - q⁻¹)

noncomputable def quantumFact (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => quantumFact q j * quantumInt q (j+1)

private lemma generating_succ (q : ℂ) (r : ℕ) :
    generating q (r+1) = generating q r * (X+C ((q^2)^r)) := by
  simp [generating, prod_range_succ]

private lemma square_pow (q : ℂ) (r : ℕ) : (q^2)^r = q^((2:ℤ)*r) := by
  calc
    _ = q^((2*r : ℕ):ℤ) := by rw [zpow_natCast, pow_mul]
    _ = _ := by push_cast; rfl

private lemma qbinom_zero (q : ℂ) (hq : q ≠ 0) (r : ℕ) : quantumBinom q r 0 = 1 := by
  induction r with
  | zero => simp [quantumBinom, generating]
  | succ r ih =>
    rw [quantumBinom, generating_succ, mul_add, coeff_add, coeff_mul_X_zero, zero_add,
      coeff_mul_C, square_pow]
    unfold quantumBinom at ih
    push_cast at ih ⊢
    simp only [zero_sub] at ih ⊢
    have e : q^(-((r:ℤ)+1)*((r:ℤ)+1-1))*q^((2:ℤ)*r) = q^(-(r:ℤ)*((r:ℤ)-1)) := by
      rw [← zpow_add₀ hq]; congr 1; ring
    calc
      _ = (q^(-((r:ℤ)+1)*((r:ℤ)+1-1))*q^((2:ℤ)*r))*(generating q r).coeff 0 := by ring
      _ = _ := by rw [e]; exact ih

private lemma qbinom_diag (q : ℂ) (r : ℕ) : quantumBinom q r r = 1 := by
  have m : (generating q r).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)
  simpa [quantumBinom, generating_degree] using m.coeff_natDegree

private lemma qbinom_step (q : ℂ) (hq : q≠0) (r s : ℕ) :
    quantumBinom q (r+1) (s+1) = q^((s:ℤ)-r)*quantumBinom q r s +
      q^((s:ℤ)+1)*quantumBinom q r (s+1) := by
  simp only [quantumBinom, generating_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C,
    square_pow, Nat.cast_add, Nat.cast_one]
  set u := (generating q r).coeff s
  set v := (generating q r).coeff (s+1)
  have ea : q^(((s:ℤ)+1-((r:ℤ)+1))*((r:ℤ)+1-1)) =
      q^((s:ℤ)-r)*q^(((s:ℤ)-r)*((r:ℤ)-1)) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have eb : q^(((s:ℤ)+1-((r:ℤ)+1))*((r:ℤ)+1-1))*q^((2:ℤ)*r) =
      q^((s:ℤ)+1)*q^(((s:ℤ)+1-r)*((r:ℤ)-1)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
  linear_combination u*ea+v*eb

private lemma qint_add (q : ℂ) (hq : q ≠ 0) (x y : ℕ) :
    q ^ (-(y:ℤ)) * quantumInt q x + q ^ (x:ℤ) * quantumInt q y = quantumInt q (x+y) := by
  simp only [quantumInt, div_eq_mul_inv, Nat.cast_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  congr 1
  rw [mul_sub, mul_sub, ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
  ring_nf

/-- The product-coefficient specialization satisfies the factorial formula after
clearing the denominator, even at every nonzero root of unity. -/
theorem quantumBinom_mul_factorials (q : ℂ) (hq : q≠0) (a b : ℕ) :
    quantumBinom q (a+b) a * quantumFact q a * quantumFact q b = quantumFact q (a+b) := by
  induction a generalizing b with
  | zero => simp [qbinom_zero q hq, quantumFact]
  | succ a outer =>
    induction b with
    | zero => simp [qbinom_diag, quantumFact]
    | succ b inner =>
      let r := a+b+1
      have h₁ : quantumBinom q r a * quantumFact q a * quantumFact q (b+1) =
          quantumFact q r := by simpa [r, Nat.add_assoc] using outer (b+1)
      have h₂ : quantumBinom q r (a+1) * quantumFact q (a+1) * quantumFact q b =
          quantumFact q r := by simpa [r, Nat.succ_add] using inner
      have hpow : (a:ℤ)-(r:ℤ) = -((b+1:ℕ):ℤ) := by dsimp [r]; push_cast; ring
      have hrec := qbinom_step q hq r a
      rw [hpow] at hrec
      have hsum := qint_add q hq (a+1) (b+1)
      rw [show a+1+(b+1) = r+1 by dsimp [r]; omega, hrec]
      conv_rhs => rw [quantumFact]
      calc
        _ = q^(-((b+1:ℕ):ℤ))*quantumInt q (a+1)*
                (quantumBinom q r a * quantumFact q a * quantumFact q (b+1)) +
              q^((a:ℤ)+1)*quantumInt q (b+1)*
                (quantumBinom q r (a+1) * quantumFact q (a+1) * quantumFact q b) := by
                  simp only [quantumFact]; ring
        _ = _ := by
          rw [h₁,h₂, ← add_mul]
          simp only [Nat.cast_add, Nat.cast_one] at hsum ⊢
          rw [hsum]
          change quantumInt q (a+1+(b+1)) * quantumFact q r = _
          rw [show a+1+(b+1) = r+1 by dsimp [r]; omega, mul_comm]

end OMA.S_mo_478375
namespace OMA.S_mo_478375
open Finset Polynomial

/-- Wherever the quantum factorials in the denominator are nonzero, the
Laurent-polynomial specialization gives exactly the original quotient. -/
theorem quantumBinom_eq_quotient (q : ℂ) (hq : q ≠ 0) (a b : ℕ)
    (hd : quantumFact q a * quantumFact q b ≠ 0) :
    quantumBinom q (a+b) a = quantumFact q (a+b) / (quantumFact q a * quantumFact q b) := by
  rw [eq_div_iff hd, ← mul_assoc]
  exact quantumBinom_mul_factorials q hq a b

private lemma continuous_coeff_generating (r s : ℕ) :
    Continuous (fun q : ℂ => (generating q r).coeff s) := by
  induction r generalizing s with
  | zero => simp only [generating, range_zero, prod_empty]; exact continuous_const
  | succ r ih =>
    cases s with
    | zero =>
      simp only [generating_succ, mul_add, coeff_add, coeff_mul_X_zero, zero_add, coeff_mul_C]
      exact (ih 0).mul ((continuous_id.pow 2).pow r)
    | succ s =>
      simp only [generating_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C]
      exact (ih s).add ((ih (s+1)).mul ((continuous_id.pow 2).pow r))

/-- In particular the factorial quotient extends continuously through the roots
of unity by the finite generating-product expression. -/
theorem quantumBinom_continuousAt (r s : ℕ) (q : ℂ) (hq : q ≠ 0) :
    ContinuousAt (fun x => quantumBinom x r s) q :=
  (continuousAt_zpow₀ q _ (Or.inl hq)).mul (continuous_coeff_generating r s).continuousAt

end OMA.S_mo_478375
open OMA.S_mo_478375 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_478375.main := by
  intro l hl ho q hq r s _
  have decomp := split_blocks (by omega : 0<l) ho hq (r/l) (r%l)
  rw [Nat.div_add_mod' r l] at decomp
  have hex : (X^l+1 : ℂ[X])^(r/l) = expand ℂ l ((X+1)^(r/l)) := by simp
  rw [hex] at decomp
  rw [quantumBinom, decomp, coeff_residue (by omega) _ _ (by rw [generating_degree]; exact Nat.mod_lt _ (by omega)),
    coeff_X_add_one_pow, phase_periodic (by omega) hq, quantumBinom]
  ring
