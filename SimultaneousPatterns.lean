import Graph

/-! One fixed Boolean assignment approximates all the specified pattern counts.
Within each test its patterns use disjoint coordinates. Different tests may query
the same coordinates. Both the pattern width and error tolerance vary with the test. -/

open MeasureTheory ProbabilityTheory Real Finset Set
open scoped ENNReal NNReal Classical
namespace OMA.Orientation

theorem simultaneous_patterns {B T : Type*} [Fintype B] [Fintype T]
    (copies width : T → ℕ)
    (coord : (i : T) → Fin (copies i) × Fin (width i) → B)
    (want : (i : T) → Fin (copies i) × Fin (width i) → Bool)
    (hi : ∀ i, Function.Injective (coord i)) (t : T → ℝ) (ht : ∀ i, 0 < t i)
    (budget : (∑ i, if copies i = 0 then 0 else
      2 * exp (-(t i)^2 / ((copies i : ℝ)/2))) < 1) :
    ∃ ω : B → Bool, ∀ i,
      |(∑ j : Fin (copies i), if (∀ k, ω (coord i (j,k)) = want i (j,k)) then (1:ℝ) else 0) -
        (copies i : ℝ) / 2 ^ width i| < t i := by
  classical
  let bad (i : T) : Set (B → Bool) :=
    {ω | t i ≤ |(∑ j : Fin (copies i), if (∀ k, ω (coord i (j,k)) = want i (j,k)) then (1:ℝ) else 0) -
        (copies i : ℝ) / 2 ^ width i|}
  have hbad (i : T) : (coins B).real (bad i) ≤
      if copies i = 0 then 0 else 2 * exp (-(t i)^2 / ((copies i : ℝ)/2)) := by
    by_cases h0 : copies i = 0
    · rw [if_pos h0]
      have _ : IsEmpty (Fin (copies i)) := by rw [h0]; infer_instance
      have hempty : bad i = ∅ := by simp [bad, h0, not_le.mpr (ht i)]
      simp [hempty]
    · rw [if_neg h0]
      have hp := pattern_tail (coord i) (want i) (hi i) (n := copies i) (by simp) (ht i)
      simp only [Fintype.card_fin] at hp
      convert hp using 2
      ext ω
      simp only [bad, Set.mem_ofPred_eq]
      congr! 5 with j
  by_contra! fail
  have hall : (⋃ i, bad i) = Set.univ := Set.eq_univ_of_forall fun ω =>
    Set.mem_iUnion.mpr (fail ω)
  have h := measureReal_iUnion_fintype_le (μ := coins B) bad
  rw [hall] at h
  have h1 : (1:ℝ) ≤ ∑ i, (coins B).real (bad i) := by simpa using h
  exact (not_lt_of_ge (h1.trans (Finset.sum_le_sum fun i _ => hbad i))) budget

#print axioms simultaneous_patterns

end OMA.Orientation
