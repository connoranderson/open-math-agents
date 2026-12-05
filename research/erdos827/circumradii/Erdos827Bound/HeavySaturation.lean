import Erdos827Bound.HeavyTail
/-! Near-equality information on the heavy radius count for 37 points. -/
open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosThirtySeven

/-- Number of apex-radius pairs supporting at least k triangles. -/
noncomputable def countAbove (X : Finset Plane) (k : ℕ) :=
  ∑ a∈X,((radii X).filter (fun r => k≤(fanPairs X a r).card)).card

private theorem count_indicator (X : Finset Plane) (k : ℕ) :
    countAbove X k=∑a∈X,∑r∈radii X,if k≤(fanPairs X a r).card then (1:ℕ) else 0 := by
  simp [countAbove]

private theorem tail_interpolate {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X : Set Plane))
    {k a b : ℕ} (bound : ∀ m : ℕ, m ≤ 36 → tailWeight m ≤ a*(if 13 ≤ m then 1 else 0)+b*(if k ≤ m then 1 else 0)) :
    totalTail X≤a*heavyCount X+b*countAbove X k := by
  change totalTail X≤a*countAbove X 13+b*countAbove X k
  simp only [count_indicator,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  apply sum_le_sum
  intro r _hr
  have cap := Erdos827Bound.fan_count_le (CircumradiusColour.cap gp) ht r
  rw [← fanPairs_card gp ht,size] at cap
  exact bound _ cap

/-- At the smallest possible number of heavy radii, every heavy radius has
at least 27 triangles and at least 38 have the full 36. -/
theorem near_minimal_heavy {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X : Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minim : heavyCount X=47) :
    countAbove X 27=47 ∧ 38≤countAbove X 36 := by
  have lower := tail_of_no_rainbow size gp bad
  have b27 := tail_interpolate (k:=27) (a:=16) (b:=20) size gp (fun m hm => by interval_cases m <;> decide)
  have b36 := tail_interpolate (k:=36) (a:=34) (b:=2) size gp (fun m hm => by interval_cases m <;> decide)
  have upper : countAbove X 27≤heavyCount X := by
    apply sum_le_sum
    intro a _
    apply card_le_card
    intro r hr
    obtain ⟨mem,h⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem,by omega⟩
  omega

end ErdosThirtySeven
