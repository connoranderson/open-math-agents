import OMAStatements.S_oeis_a116191
import Mathlib

/-!
# Conditional transcendence of the three-level power tower of `I`

Credit: @connoranderson. The argument specializes Schanuel's conjecture twice,
following Marques and Sondow (East-West J. Math. 12 (2010), pp. 75–84).
First `log I` and `I * log I` imply that `I ^ I` is irrational. Adding
`(I ^ I) * log I` to this family gives three independent arguments. If the
power tower were algebraic, the generated field would have transcendence
degree at most two, since `I` is algebraic and the only remaining generators
are `log I` and `I ^ I`.
-/
open Set Complex IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
namespace A116191


private lemma trdeg_field_generators {m : ℕ} (x : Fin m → ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range x)) ≤ m := by
  rw [← trdeg_add_eq ℚ (Algebra.adjoin ℚ (range x)),
      trdeg_eq_zero (R := Algebra.adjoin ℚ (range x)) (A := IntermediateField.adjoin ℚ (range x)), add_zero]
  rw [Algebra.adjoin_range_eq_range_aeval]
  have h := trdeg_le_of_surjective (MvPolynomial.aeval (R := ℚ) x).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)
  simpa using h

private lemma bound {m : ℕ} (x : Fin m → ℂ) (s : Set ℂ)
    (hs : s ⊆ (algebraicClosure (IntermediateField.adjoin ℚ (range x)) ℂ : Set ℂ)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) ≤ m := by
  let K := IntermediateField.adjoin ℚ (range x)
  let L := algebraicClosure K ℂ
  have hle : IntermediateField.adjoin ℚ s ≤ L.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr hs
  have hin := trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)
  let _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr (algebraMap K L).injective
  have he : Algebra.trdeg ℚ L = Algebra.trdeg ℚ K := by
    rw [← trdeg_add_eq ℚ K, trdeg_eq_zero (R := K) (A := L), add_zero]
  exact hin.trans (he.le.trans (trdeg_field_generators x))


private lemma log_I_ne : Complex.log I ≠ 0 := by
  rw [Complex.log_I]
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)) I_ne_zero

private lemma independent_pair (l : ℂ) (hl : l ≠ 0) :
    LinearIndependent ℚ ![l, l * I] := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  simp [Fin.sum_univ_succ, Rat.smul_def] at h
  change (g 0 : ℂ) * l + (g 1 : ℂ) * (l * I) = 0 at h
  have h' : (g 0 : ℂ) + (g 1 : ℂ) * I = 0 := by
    apply (mul_eq_zero.mp (show ((g 0 : ℂ) + (g 1 : ℂ) * I) * l = 0 by linear_combination h)).resolve_right hl
  have h0 := congrArg Complex.re h'
  have h1 := congrArg Complex.im h'
  simp at h0 h1
  fin_cases i <;> assumption

private lemma independent_triple (l : ℂ) (hl : l ≠ 0) (a : ℝ)
    (ha : ∀ q : ℚ, (q : ℝ) ≠ a) : LinearIndependent ℚ ![l, l * I, l * (a : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  simp [Fin.sum_univ_succ, Rat.smul_def] at h
  change (g 0 : ℂ) * l + ((g 1 : ℂ) * (l * I) + (g 2 : ℂ) * (l * (a : ℂ))) = 0 at h
  have h' : (g 0 : ℂ) + ((g 1 : ℂ) * I + (g 2 : ℂ) * (a : ℂ)) = 0 := by
    apply (mul_eq_zero.mp (show ((g 0 : ℂ) + ((g 1 : ℂ) * I + (g 2 : ℂ) * (a : ℂ))) * l = 0 by linear_combination h)).resolve_right hl
  have hreal := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp [Complex.mul_re,Complex.mul_im] at hreal him
  have h2 : g 2 = 0 := by
    by_contra hn
    apply ha (-g 0 / g 2)
    push_cast
    apply (div_eq_iff (by exact_mod_cast hn : (g 2 : ℝ) ≠ 0)).mpr
    linarith
  simp [h2] at hreal
  fin_cases i <;> assumption


private lemma natpower (a : ℝ) (ha : a = Real.exp (-(Real.pi / 2))) :
    Complex.exp (Complex.log I * I) = (a : ℂ) := by
  rw [ha, Complex.ofReal_exp, Complex.log_I]
  congr 1
  rw [mul_assoc, I_mul_I]
  push_cast
  ring

private lemma gen_mem {m : ℕ} (x : Fin m → ℂ) (i : Fin m) :
    x i ∈ algebraicClosure (IntermediateField.adjoin ℚ (range x)) ℂ := by
  let K := IntermediateField.adjoin ℚ (range x)
  exact (algebraicClosure K ℂ).algebraMap_mem ⟨x i, subset_adjoin _ _ (mem_range_self _)⟩

private lemma algebraic_mem {K : IntermediateField ℚ ℂ} {w : ℂ} (h : IsAlgebraic ℚ w) :
    w ∈ algebraicClosure K ℂ := mem_algebraicClosure_iff.mpr (h.tower_top (L := K))



open OMA.S_oeis_a116191 in
private theorem conditional_tower (hs : SchanuelConjecture) :
    Transcendental ℚ (I ^ (I ^ I)) := by
  let l := Complex.log I
  let a := Real.exp (-(Real.pi / 2))
  have el : Complex.exp l = I := Complex.exp_log I_ne_zero
  have eli : Complex.exp (l * I) = (a : ℂ) := natpower a rfl
  have hl : l ≠ 0 := log_I_ne
  have ai : I ^ I = (a : ℂ) := (Complex.cpow_def_of_ne_zero I_ne_zero I).trans eli
  have ha : ∀ q : ℚ, (q : ℝ) ≠ a := by
    intro q hq
    let z : Fin 2 → ℂ := ![l, l * I]
    let b : Fin 1 → ℂ := ![l]
    let K := IntermediateField.adjoin ℚ (range b)
    let L := algebraicClosure K ℂ
    have h₁ : l ∈ L := gen_mem b 0
    have hI : I ∈ L := algebraic_mem Complex.isIntegral_rat_I.isAlgebraic
    have hqmem : (a : ℂ) ∈ L := by
      rw [← hq]
      norm_cast
      exact SubfieldClass.ratCast_mem L q
    have lower := hs 2 z (independent_pair l hl)
    have upper := bound b (range z ∪ range (Complex.exp ∘ z)) (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact h₁
        · exact L.mul_mem h₁ hI
      · fin_cases i
        · change Complex.exp l ∈ L
          rwa [el]
        · change Complex.exp (l * I) ∈ L
          rwa [eli])
    exact (by exact_mod_cast (by decide : ¬ (2 : ℕ) ≤ 1) : ¬ (2 : Cardinal) ≤ 1) (lower.trans upper)
  intro halg
  let z : Fin 3 → ℂ := ![l, l * I, l * (a : ℂ)]
  let b : Fin 2 → ℂ := ![l, (a : ℂ)]
  let K := IntermediateField.adjoin ℚ (range b)
  let L := algebraicClosure K ℂ
  have h₁ : l ∈ L := gen_mem b 0
  have h₂ : (a : ℂ) ∈ L := gen_mem b 1
  have hI : I ∈ L := algebraic_mem Complex.isIntegral_rat_I.isAlgebraic
  have hx : Complex.exp (l * (a : ℂ)) ∈ L := by
    rw [← ai, ← Complex.cpow_def_of_ne_zero I_ne_zero]
    exact algebraic_mem halg
  have lower := hs 3 z (independent_triple l hl a ha)
  have upper := bound b (range z ∪ range (Complex.exp ∘ z)) (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact h₁
      · exact L.mul_mem h₁ hI
      · exact L.mul_mem h₁ h₂
    · fin_cases i
      · change Complex.exp l ∈ L
        rwa [el]
      · change Complex.exp (l * I) ∈ L
        rwa [eli]
      · exact hx)
  exact (by exact_mod_cast (by decide : ¬ (3 : ℕ) ≤ 2) : ¬ (3 : Cardinal) ≤ 2) (lower.trans upper)

end A116191

theorem OMA.solution : type_of% @OMA.S_oeis_a116191.main := A116191.conditional_tower
