import SevenMixBase

/-! Monotone logarithmic forms of triangle equality and ordering, used by
the guarded input clauses of the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix
open SevenLogWeights

theorem input_tri_eq {a b c d e f : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (eq : F a b c=F d e f) : w a b+w a c+w b c=w d e+w d f+w e f := by
  rw [triangle ha hb hc,triangle hd he hf,eq]

theorem input_tri_lt {a b c d e f : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (lt : F a b c < F d e f) : w a b+w a c+w b c < w d e+w d f+w e f := by
  rw [triangle ha hb hc,triangle hd he hf]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (F_pos ha hb hc) lt) (by norm_num)

theorem input_pair_le {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b≤c*d) : u a+u b≤u c+u d := by
  rw [u_pair ha hb,u_pair hc hd]
  exact Real.log_le_log (mul_pos ha hb) h

theorem input_pair_lt {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b<c*d) : u a+u b<u c+u d := by
  rw [u_pair ha hb,u_pair hc hd]
  exact Real.log_lt_log (mul_pos ha hb) h

theorem input_qpos {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 1<a*b*c*d) : 0<u a+u b+u c+u d := by
  rw [u_quartet ha hb hc hd]
  exact Real.log_pos h

theorem input_qneg {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b*c*d<1) : u a+u b+u c+u d<0 := by
  rw [u_quartet ha hb hc hd]
  exact Real.log_neg (by positivity) h

end RectangularCircumradii.Signed.SevenMix
