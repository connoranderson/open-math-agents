import Erdos827Bound.NarrowFrontier

/-! Translating the global count of heavy radii into the number of affected apices. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace ErdosThirtySeven

noncomputable def heavyAt (X : Finset Plane) (a : Plane) :=
  (radii X).filter (fun r => 13 ≤ (fanPairs X a r).card)

theorem spread_of_heavy {X : Finset Plane} (size : X.card=37) {n : ℕ} (many : 37+n ≤ heavyCount X) :
    (∃a∈X,3 ≤ (heavyAt X a).card) ∨ n ≤ (X.filter (fun a => 2 ≤ (heavyAt X a).card)).card := by
  classical
  by_cases triple : ∃a∈X,3 ≤ (heavyAt X a).card
  · exact .inl triple
  right
  push Not at triple
  have localBound (a : Plane) (ha : a∈X) : (heavyAt X a).card ≤ 1+(if 2 ≤ (heavyAt X a).card then 1 else 0) := by
    have h := triple a ha
    split_ifs <;> omega
  have h := sum_le_sum (s:=X) localBound
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,sum_boole,size] at h
  change heavyCount X ≤ 37+_ at h
  omega

end ErdosThirtySeven
