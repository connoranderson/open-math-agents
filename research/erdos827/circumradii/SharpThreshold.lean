import NineConsequences
import SixteenCounter

/-! Sharp unrestricted thresholds for a rectangular hyperbola and its squared parameters. -/
open Finset RectangularCircumradii Erdos827 EuclideanGeometry
namespace SharpHyperbola

theorem least_point_threshold : IsLeast {n : ℕ | ThresholdConic.Bound n} 17 := by
  refine ⟨NineCircumradii.seventeen_on_hyperbola, ?_⟩
  intro n hn
  by_contra! small
  obtain ⟨T, card, nz, bad⟩ := CounterEight.sixteen_witness
  obtain ⟨Y, sub, hy, good⟩ := hn T nz (by omega)
  exact bad Y sub hy good

def MagnitudeThreshold (n : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → StrictMono x →
    ∃ f : Fin 5 → Fin n, Function.Injective f ∧ FiveGood (x ∘ f)

theorem least_magnitude_threshold : IsLeast {n : ℕ | MagnitudeThreshold n} 9 := by
  refine ⟨Signed.Nine.magnitude_nine, ?_⟩
  intro n hn
  by_contra! small
  have h : n ≤ 8 := by omega
  obtain ⟨x, pos, inc, bad⟩ := CounterEight.no_unrestricted_eight
  let e := Fin.castLE h
  obtain ⟨f, _, good⟩ := hn (x ∘ e) (fun i => pos _) (inc.comp (Fin.strictMono_castLE h))
  exact bad (e ∘ f) good

end SharpHyperbola
