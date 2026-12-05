import SevenEdgeCompare

/-! Termwise comparison of the three hyperbolic cosines left at a shared-vertex collision. -/
namespace RectangularCircumradii.SevenLogWeights

theorem h_eq_cosh {a : ℝ} (ha : 0<a) : h a = 2*Real.cosh (u a) := by
  unfold h u
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_log ha,one_div]
  ring

theorem shared_cosh {j a b c d : ℝ} (hj : 0<j) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (he : F j a b = F j c d) :
    Real.cosh (u j+u a+u b)+Real.cosh (u a)+Real.cosh (u b) =
    Real.cosh (u j+u c+u d)+Real.cosh (u c)+Real.cosh (u d) := by
  unfold F at he
  rw [h_eq_cosh (mul_pos (mul_pos hj ha) hb),h_eq_cosh (mul_pos (mul_pos hj hc) hd),
    h_eq_cosh ha,h_eq_cosh hb,h_eq_cosh hc,h_eq_cosh hd] at he
  have triple {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) : u (a*b*c)=u a+u b+u c := by
    unfold u
    rw [Real.log_mul (mul_ne_zero ha.ne' hb.ne') hc.ne',Real.log_mul ha.ne' hb.ne']
  rw [triple hj ha hb,triple hj hc hd] at he
  linarith

theorem cosh_triple_lt {r s t a b c : ℝ}
    (hr : |r| ≤ |a|) (hs : |s| ≤ |b|) (ht : |t| ≤ |c|)
    (strict : |r| < |a| ∨ |s| < |b| ∨ |t| < |c|) :
    Real.cosh r + Real.cosh s + Real.cosh t <
      Real.cosh a + Real.cosh b + Real.cosh c := by
  have er := Real.cosh_le_cosh.mpr hr
  have es := Real.cosh_le_cosh.mpr hs
  have et := Real.cosh_le_cosh.mpr ht
  rcases strict with r|s|t
  · linarith [Real.cosh_lt_cosh.mpr r]
  · linarith [Real.cosh_lt_cosh.mpr s]
  · linarith [Real.cosh_lt_cosh.mpr t]

end RectangularCircumradii.SevenLogWeights
