import ExteriorDistribution

open MeasureTheory OMA.S_mo_117478
namespace ExteriorDistribution

/-- Cubed form of the sharp relative L¹ Sobolev inequality in dimension three. -/
def RelativeSobolev : Prop := ∀ w : Space → ℝ, ContDiff ℝ 1 w → HasCompactSupport w →
    (∀ x, 0 ≤ w x) → 18*Real.pi*(∫ x in exterior,(w x)^(3/2 : ℝ))^2 ≤
      (∫ x in exterior, ‖fderiv ℝ w x‖)^3

def CutBound (u : Space → ℝ) : Prop := ∀ h : ℝ, 0 ≤ h → ∀ w : Space → ℝ,
    ContDiff ℝ 1 w → HasCompactSupport w → (∀ x, 0 ≤ w x) →
    (∀ x ∈ exterior, h < |u x| → 1 ≤ w x) →
    2*Real.pi*(radius u h)^2 ≤ ∫ x in exterior, ‖fderiv ℝ w x‖

def LayerCapacity (u : Space → ℝ) : Prop := ∀ l h : ℝ, 0 ≤ l → l < h → 0 < mass u h →
    (2*Real.pi*(radius u h)^2)^2*(h-l)^2 ≤ (energy u h-energy u l)*(mass u l-mass u h)

end ExteriorDistribution
