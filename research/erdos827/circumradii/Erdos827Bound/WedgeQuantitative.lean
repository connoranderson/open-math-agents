import WedgeIncidences

/-! The wedge penalty after summing over four- and five-point supports. -/

open Finset
namespace LinkWedges
open Classical
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
variable {c : Finset α → κ} {X : Finset α}

/-- Reindex the local inequalities by support. This statement separates the
four- and five-vertex finite calculations from the geometric apex bounds. -/
theorem aggregate_wedge_bound_cap (K : ℕ)
    (cap : ∀ P ⊆ X, P.card=2 → ∀ r, ((X \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    (quartet : ∀ Q ∈ X.powersetCard 4,
      5*(flags c Q).card ≤ 12*((samePairs c Q 4).card-1))
    (quintet : ∀ Y ∈ X.powersetCard 5,
      ((flags c Y).filter (fun w => (support w.2).card=5)).card ≤ (covered c Y).card +
        2*(Y.filter (fun a => cycleApex c (Y.erase a) a)).card)
    (apexBound : ∀ Q ∈ X.powersetCard 4, (X.filter (cycleApex c Q)).card ≤ K)
    (surplus : ∀ Q ∈ X.powersetCard 4, ∀ a ∈ X, cycleApex c Q a →
      2 ≤ ((samePairs c X 4).filter (fun p => support p=Q)).card) :
    20*(samePairs c X 4).card ≤ 5*(covered c X).card +
      (10*K+12)*((samePairs c X 4).card-(poor4 c X).card) + 15*(X.powersetCard 3).card := by
  have bound (Q) (hq : Q ∈ X.powersetCard 4) :
      (X.filter (cycleApex c Q)).card ≤ K*((samePairs c Q 4).card-1) := by
    by_cases ne : (X.filter (cycleApex c Q)).Nonempty
    · obtain ⟨a,ha⟩ := ne
      obtain ⟨ax,cy⟩ := mem_filter.mp ha
      have e := surplus Q hq a ax cy
      rw [←samePairs_quartet_fiber hq] at e
      have h := apexBound Q hq
      exact h.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (by omega : 1≤(samePairs c Q 4).card-1))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have ac := sum_le_sum bound
  rw [←mul_sum,quartet_surplus] at ac
  have totalCycles := (cycle_sum (X:=X) (c:=c)).trans ac
  have q4 := sum_le_sum quartet
  rw [← mul_sum, ← mul_sum,quartet_surplus] at q4
  have q5 := sum_le_sum quintet
  rw [sum_add_distrib,← mul_sum] at q5
  have cov := covered_sum_support (X:=X) (c:=c)
  have flags := flags_split cap
  have lo := wedge_lower c X
  rw [←card_flags] at lo
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end LinkWedges
