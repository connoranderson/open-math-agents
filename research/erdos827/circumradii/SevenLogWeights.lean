import Hyperbola

/-! Logarithmic edge weights for triangle circumradii on a rectangular hyperbola. -/
namespace RectangularCircumradii.SevenLogWeights

noncomputable def u (x : ℝ) := Real.log x
noncomputable def w (x y : ℝ) := 2*Real.log (1+x*y)-u x-u y

theorem w_comm (x y : ℝ) : w x y = w y x := by
  unfold w
  rw [mul_comm x y]
  ring

theorem F_factor {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    F x y z=(1+x*y)*(1+x*z)*(1+y*z)/(x*y*z) := by
  unfold F h
  field_simp
  ring

theorem F_pos {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) : 0<F x y z := by
  rw [F_factor hx hy hz]
  positivity

theorem triangle {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    w x y+w x z+w y z=2*Real.log (F x y z) := by
  rw [F_factor hx hy hz,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (mul_ne_zero hx.ne' hy.ne') hz.ne',Real.log_mul hx.ne' hy.ne']
  unfold w u
  ring

theorem monge {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (ab : a<b) (cd : c<d) :
    w a d + w b c < w a c + w b d := by
  have hb := ha.trans ab
  have hd := hc.trans cd
  have h : (1+a*d)*(1+b*c)<(1+a*c)*(1+b*d) := by
    nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr cd)]
  have e := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at e
  unfold w
  linarith

theorem lipschitz {a b z : ℝ} (ha : 0<a) (hz : 0<z) (ab : a<b) :
    -(u b-u a)<w b z-w a z ∧ w b z-w a z<u b-u a := by
  have hb := ha.trans ab
  have one : 1+a*z < 1+b*z := by nlinarith [mul_pos (sub_pos.mpr ab) hz]
  have lo := Real.log_lt_log (by positivity) one
  have hi : a*(1+b*z)<b*(1+a*z) := by nlinarith
  have hi' := Real.log_lt_log (by positivity) hi
  rw [Real.log_mul ha.ne' (by positivity),Real.log_mul hb.ne' (by positivity)] at hi'
  unfold w u
  constructor <;> linarith

theorem w_as_log {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    w a b=Real.log ((1+a*b)^2/(a*b)) := by
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul ha.ne' hb.ne']
  unfold w u
  ring

theorem rational_difference {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    (1+p)^2/p-(1+q)^2/q=(p-q)*(p*q-1)/(p*q) := by
  field_simp
  ring

theorem weight_lt_iff {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    w a b<w c d ↔ 0<(c*d-a*b)*(a*b*c*d-1) := by
  rw [w_as_log ha hb,w_as_log hc hd,Real.log_lt_log_iff (by positivity) (by positivity),← sub_pos,
      rational_difference (mul_pos hc hd) (mul_pos ha hb),
      div_pos_iff_of_pos_right (mul_pos (mul_pos hc hd) (mul_pos ha hb))]
  ring_nf

theorem weight_le_iff {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    w a b≤w c d ↔ 0≤(c*d-a*b)*(a*b*c*d-1) := by
  rw [← not_lt,weight_lt_iff hc hd ha hb,not_lt]
  constructor <;> intro e <;> nlinarith

theorem u_lt {a b : ℝ} (ha : 0<a) (ab : a<b) : u a<u b := Real.log_lt_log ha ab

theorem u_pair {a b : ℝ} (ha : 0<a) (hb : 0<b) : u a+u b=Real.log (a*b) :=
  (Real.log_mul ha.ne' hb.ne').symm

theorem u_quartet {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    u a+u b+u c+u d=Real.log (a*b*c*d) := by
  unfold u
  rw [Real.log_mul (by positivity) hd.ne',Real.log_mul (by positivity) hc.ne',Real.log_mul ha.ne' hb.ne']

end RectangularCircumradii.SevenLogWeights
