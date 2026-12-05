import Hyperbola

namespace RectangularCircumradii

theorem mono_h_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : h a ≤ h b := by
  rcases hab.eq_or_lt with e | l
  · exact (congrArg h e).le
  · exact (mono_h ha l).le

theorem coordinate {a b c d e f : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (had : a ≤ d) (hbe : b ≤ e) (hcf : c ≤ f) (s : a<d ∨ b<e ∨ c<f) :
    F a b c < F d e f := by
  have hab := one_le_mul_of_one_le_of_one_le ha hb
  have hprod := one_le_mul_of_one_le_of_one_le hab hc
  have had' : 0 ≤ d := by linarith
  have he' : 0 ≤ e := by linarith
  have hc' : 0 ≤ c := by linarith
  have h₁ : a*b ≤ d*e := mul_le_mul had hbe (by linarith) had'
  have h₂ : a*b*c ≤ d*e*f := mul_le_mul h₁ hcf hc' (mul_nonneg had' he')
  have p := mono_h_le hprod h₂
  have ah := mono_h_le ha had
  have bh := mono_h_le hb hbe
  have ch := mono_h_le hc hcf
  unfold F
  rcases s with l | l | l
  · linarith [mono_h ha l]
  · linarith [mono_h hb l]
  · linarith [mono_h hc l]

end RectangularCircumradii
