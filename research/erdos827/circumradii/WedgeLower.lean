import WedgeDefs

open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- Edge witnesses incident to a particular central triangle. -/
noncomputable def incident (c : Finset α → κ) (X T : Finset α) :=
  (samePairs c X 4).filter (fun p => T ∈ p)

/-- A wedge is an unordered choice of two distinct edge witnesses at a common triangle. -/
noncomputable def countWedges (c : Finset α → κ) (X : Finset α) : ℕ :=
  ∑ T ∈ X.powersetCard 3, (incident c X T).card.choose 2

theorem sum_incident (c : Finset α → κ) (X : Finset α) :
    ∑ T ∈ X.powersetCard 3, (incident c X T).card = 2 * (samePairs c X 4).card := by
  classical
  simp only [incident, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ samePairs c X 4, 2 := by
      refine sum_congr rfl ?_
      intro p hp
      have h := mem_samePairs.mp hp
      rw [← card_filter]
      have he : (X.powersetCard 3).filter (· ∈ p) = p := by
        ext T
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun ht => mem_powersetCard.mpr (h.1 T ht)
      rw [he, h.2.1]
    _ = _ := by simp [Nat.mul_comm]

private theorem twice_le_choose (d : ℕ) : 2*d ≤ d.choose 2 + 3 := by
  cases d with
  | zero => decide
  | succ d =>
    cases d with
    | zero => decide
    | succ d =>
      induction d with
      | zero => decide
      | succ d ih =>
        rw [Nat.choose_succ_succ]
        change 2 * (d + 3) ≤ (d + 2).choose 1 + (d + 2).choose 2 + 3
        rw [Nat.choose_one_right]
        change 2 * (d + 2) ≤ (d + 2).choose 2 + 3 at ih
        omega

/-- All chord conflicts force many wedges, prior to subtracting multiple lifts. -/
theorem wedge_lower (c : Finset α → κ) (X : Finset α) :
    4 * (samePairs c X 4).card ≤ countWedges c X + 3 * (X.powersetCard 3).card := by
  have h := sum_le_sum (s := X.powersetCard 3) (fun (T : Finset α) _ =>
    twice_le_choose (incident c X T).card)
  rw [← mul_sum, sum_add_distrib, sum_incident, sum_const] at h
  change 4 * _ ≤ (∑ T ∈ X.powersetCard 3, _) + _
  simp only [smul_eq_mul] at h
  omega

end LinkWedges
