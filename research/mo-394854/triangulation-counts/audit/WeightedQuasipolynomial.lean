import CountFibers

/-! # Residue-class polynomials for weighted compositions with an additive constraint -/

namespace PolytopeCount

open Polynomial

/-- The rational polynomial for compositions into `slots + 1` coordinates,
when the total to compose is increased by `offset`. -/
noncomputable def compositionPolynomial (slots offset : ℕ) : ℚ[X] :=
  (preHilbertPoly ℚ slots 0).comp (X+C (offset : ℚ))

theorem eval_compositionPolynomial (slots offset n : ℕ) :
    (compositionPolynomial slots offset).eval (n : ℚ) =
      (((slots+1).multichoose (n+offset) : ℕ) : ℚ) := by
  rw [compositionPolynomial, eval_comp]
  simp only [eval_add, eval_X, eval_C, ← Nat.cast_add]
  rw [preHilbertPoly_eq_choose_sub_add ℚ slots (Nat.zero_le _), Nat.sub_zero,
    Nat.multichoose_eq, ← Nat.choose_symm_add]
  congr 2
  omega

theorem natDegree_compositionPolynomial (slots offset : ℕ) :
    (compositionPolynomial slots offset).natDegree = slots := by
  simp only [compositionPolynomial, natDegree_comp, natDegree_preHilbertPoly, natDegree_add_C,
    natDegree_X, Nat.mul_one]

private theorem admissible_period {R : Type*} (Q : R → ℕ) (B : R → Prop)
    (P U n : ℕ) (r : R) (h : Q r ≤ U) :
    admissible Q B P (U+P*n) r ↔ admissible Q B P U r := by
  have hu : Q r ≤ U+P*n := h.trans (Nat.le_add_right _ _)
  have hs : U+P*n-Q r = U-Q r + P*n := by omega
  simp [admissible, h, hu, hs, Nat.dvd_add_left (dvd_mul_right P n)]

variable {ι A : Type*} [Fintype ι] [AddCommMonoid A] [DecidableEq ι] [DecidableEq A]

noncomputable def residuePolynomial (w m : ι → ℕ) (a : ι → A) (P U : ℕ) (b : A) :
    ℚ[X] :=
  ∑ r : {r : Digits m // admissible (fun v => weight w (liftDigits v))
    (fun v => charge a (liftDigits v) = b) P U r},
    compositionPolynomial (Fintype.card ι-1) ((U-weight w (liftDigits r.val))/P)

theorem natDegree_residuePolynomial (w m : ι → ℕ) (a : ι → A) (P U : ℕ) (b : A) :
    (residuePolynomial w m a P U b).natDegree ≤ Fintype.card ι-1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_compositionPolynomial _ _).le

/-- Starting from any weight `U` above every digit weight, the fiber at `U+P*n`
is given by one rational polynomial in `n`, of degree at most the index-set size minus one. -/
theorem card_on_residue [Nonempty ι] (w m : ι → ℕ) (a : ι → A) (P U : ℕ) (b : A)
    (hP : 0 < P) (hm : ∀ i, 0 < m i) (hw : ∀ i, w i*m i=P) (ha : ∀ i, m i • a i=0)
    (hU : ∀ r : Digits m, weight w (liftDigits r) ≤ U) (n : ℕ) :
    (Nat.card {x : ι → ℕ // weight w x = U+P*n ∧ charge a x = b} : ℚ) =
      (residuePolynomial w m a P U b).eval (n : ℚ) := by
  classical
  let Q (r : Digits m) := weight w (liftDigits r)
  let B (r : Digits m) := charge a (liftDigits r)=b
  let e : {r : Digits m // admissible Q B P (U+P*n) r} ≃
      {r : Digits m // admissible Q B P U r} :=
    Equiv.subtypeEquivRight (fun r => admissible_period Q B P U n r (hU r))
  rw [card_weighted_congruence w m a P (U+P*n) b hP hm hw ha, Nat.cast_sum,
    residuePolynomial, eval_finsetSum]
  apply Fintype.sum_equiv e
  intro r
  rw [eval_compositionPolynomial]
  have he : (e r).val=r.val := rfl
  rw [he]
  have hsize : Fintype.card ι-1+1 = Fintype.card ι := by have := Fintype.card_pos (α:=ι); omega
  rw [hsize]
  have hs : U+P*n-Q r.val=(U-Q r.val)+P*n := by have := hU r.val; dsimp [Q]; omega
  change (((Fintype.card ι).multichoose ((U+P*n-Q r.val)/P) : ℕ) : ℚ) =
    (((Fintype.card ι).multichoose (n+(U-Q r.val)/P) : ℕ) : ℚ)
  rw [hs, Nat.add_mul_div_left _ _ hP, Nat.add_comm]

/-- Each residue class has a rational counting polynomial after a common threshold.
The empty index set is included: its fiber vanishes at every positive weight. -/
theorem eventually_polynomial_on_residues
    (w m : ι → ℕ) (a : ι → A) (P : ℕ) (b : A) (hP : 0 < P)
    (hm : ∀ i, 0 < m i) (hw : ∀ i, w i * m i = P) (ha : ∀ i, m i • a i = 0) :
    ∃ T : ℕ, ∀ s : Fin P, ∃ p : ℚ[X], p.natDegree ≤ Fintype.card ι - 1 ∧
      ∀ n : ℕ, T ≤ n →
        (Nat.card {x : ι → ℕ // weight w x = s.val + P*n ∧ charge a x = b} : ℚ) =
          p.eval (n : ℚ) := by
  classical
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · refine ⟨1, fun s => ⟨0, by simp, ?_⟩⟩
    intro n hn
    have hp : 0 < P * n := Nat.mul_pos hP (by omega)
    have : IsEmpty {x : ι → ℕ // weight w x = s.val + P*n ∧ charge a x = b} := by
      refine ⟨fun x => ?_⟩
      have he := x.prop.1
      have hz : weight w x.val = 0 := by simp [weight]
      omega
    simp
  · let M := ∑ i, w i * (m i - 1)
    let T := M/P + 1
    have hMT : M ≤ P*T := by
      dsimp [T]
      rw [Nat.mul_add, Nat.mul_one]
      have hdiv := Nat.mod_add_div M P
      have hmod := Nat.mod_lt M hP
      omega
    refine ⟨T, fun s => ?_⟩
    let U := s.val + P*T
    have hU (r : Digits m) : weight w (liftDigits r) ≤ U := by
      have h : weight w (liftDigits r) ≤ M := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (r i).isLt)
      exact h.trans (hMT.trans (Nat.le_add_left _ _))
    let p := residuePolynomial w m a P U b
    refine ⟨p.comp (X-C (T : ℚ)), ?_, ?_⟩
    · rw [natDegree_comp, natDegree_X_sub_C, Nat.mul_one]
      exact natDegree_residuePolynomial w m a P U b
    · intro n hn
      have hN : s.val + P*n = U + P*(n-T) := calc
        _ = s.val + P*(T+(n-T)) := by rw [Nat.add_sub_of_le hn]
        _ = _ := by dsimp [U]; ring
      rw [hN, card_on_residue w m a P U b hP hm hw ha hU (n-T), eval_comp]
      simp [p, Nat.cast_sub hn]

/-- The ordinary eventual quasipolynomial, with a polynomial in the original weight
for each residue modulo the stated period. -/
theorem weighted_fiber_quasipolynomial
    (w m : ι → ℕ) (a : ι → A) (P : ℕ) (b : A) (hP : 0 < P)
    (hm : ∀ i, 0 < m i) (hw : ∀ i, w i * m i = P) (ha : ∀ i, m i • a i = 0) :
    ∃ M : ℕ, ∃ f : Fin P → ℚ[X],
      (∀ s, (f s).natDegree ≤ Fintype.card ι - 1) ∧
      ∀ N : ℕ, M ≤ N →
        (Nat.card {x : ι → ℕ // weight w x = N ∧ charge a x = b} : ℚ) =
          (f ⟨N%P, Nat.mod_lt N hP⟩).eval (N : ℚ) := by
  classical
  obtain ⟨T,h⟩ := eventually_polynomial_on_residues w m a P b hP hm hw ha
  choose p deg value using h
  let shift (s : Fin P) : ℚ[X] := (X-C (s.val : ℚ))*C ((P : ℚ)⁻¹)
  refine ⟨P*T, fun s => (p s).comp (shift s), ?_, ?_⟩
  · intro s
    have hdeg : (shift s).natDegree ≤ 1 := calc
      (shift s).natDegree ≤ (X-C (s.val : ℚ)).natDegree + (C ((P : ℚ)⁻¹)).natDegree :=
        natDegree_mul_le
      _ = 1 := by rw [natDegree_X_sub_C, natDegree_C, Nat.add_zero]
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ hdeg).trans (by simpa using deg s)
  · intro N hN
    let s : Fin P := ⟨N%P, Nat.mod_lt N hP⟩
    have divid : N = s.val + P*(N/P) := (Nat.mod_add_div N P).symm
    have ht : T ≤ N/P := (Nat.le_div_iff_mul_le hP).mpr (by simpa [Nat.mul_comm] using hN)
    let cnt (v : ℕ) : ℚ := Nat.card {x : ι → ℕ // weight w x=v ∧ charge a x=b}
    change cnt N = ((p s).comp (shift s)).eval (N : ℚ)
    calc
      cnt N = cnt (s.val + P*(N/P)) := congrArg cnt divid
      _ = (p s).eval ((N/P : ℕ) : ℚ) := value s _ ht
      _ = _ := by
        simp only [shift, eval_comp, eval_mul, eval_sub, eval_X, eval_C]
        congr 1
        have hp : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
        have hq : (N : ℚ) = (s.val : ℚ) + (P : ℚ)*((N/P : ℕ) : ℚ) := by exact_mod_cast divid
        rw [hq]
        field_simp
        ring

end PolytopeCount

#print axioms PolytopeCount.card_on_residue
#print axioms PolytopeCount.eventually_polynomial_on_residues
#print axioms PolytopeCount.weighted_fiber_quasipolynomial
