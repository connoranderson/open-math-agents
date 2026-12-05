import HighQuad

/-! Exact comparisons of triangle values on both branches of the normalized hyperbola. -/
namespace RectangularCircumradii.Signed

theorem replace_difference {t a z w : ℝ} (ht : 0<t) (ha : 0<a) (hz : 0<z) (hw : 0<w) :
    F t a z - F t a w = (z-w)*(t*a+1)*(t*a*z*w-1)/(t*a*z*w) := by
  unfold F h
  field_simp
  <;> ring

theorem replace_gt_iff {t a z w : ℝ} (ht : 0<t) (ha : 0<a) (hz : 0<z) (hw : 0<w)
    (lt : w<z) : F t a w < F t a z ↔ 1<t*a*z*w := by
  rw [← sub_pos, replace_difference ht ha hz hw, div_pos_iff_of_pos_right (by positivity),
      mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr lt) (by positivity)), sub_pos]

theorem replace_lt_iff {t a z w : ℝ} (ht : 0<t) (ha : 0<a) (hz : 0<z) (hw : 0<w)
    (lt : w<z) : F t a z < F t a w ↔ t*a*z*w<1 := by
  rw [← sub_neg, replace_difference ht ha hz hw, div_lt_iff₀ (by positivity), zero_mul]
  have pos : 0<(z-w)*(t*a+1) := mul_pos (sub_pos.mpr lt) (by positivity)
  simpa using (mul_lt_mul_iff_right₀ pos (b:=t*a*z*w-1) (c:=0))

theorem collision_products_ne {j a b c d : ℝ} (hj : 0<j) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hac : a≠c) (had : a≠d) (eq : F j a b=F j c d) : a*b≠c*d := by
  intro same
  have m := mixed_difference (s:=j+1) (by linarith) hj ha hb hc hd
  rw [same,sub_self,mul_zero,zero_mul,eq,sub_self,sub_zero] at m
  have bad := one_anchor (s:=j+1) (by linarith) hj ha hb hc hd hac had (sub_eq_zero.mp m) eq
  linarith

theorem other_anchor_iff {s j a b c d : ℝ} (hs : 0<s) (hj : 0<j)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (eq : F j a b=F j c d) :
    (F s c d < F s a b ↔ 0<(s-j)*(a*b-c*d)) ∧
    (F s a b < F s c d ↔ (s-j)*(a*b-c*d)<0) := by
  have m := mixed_difference hs hj ha hb hc hd
  rw [eq,sub_self,sub_zero] at m
  have pos : 0<1+1/(s*j*a*b*c*d) := by positivity
  constructor
  · rw [← sub_pos,m,mul_pos_iff_of_pos_right pos]
  · rw [← sub_neg,m]
    simpa using (mul_lt_mul_iff_left₀ pos (b:=(s-j)*(a*b-c*d)) (c:=0))

def Nonunit {k : ℕ} (x : Fin k → ℝ) : Prop :=
  ∀ a b c d, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → x a*x b*x c*x d≠1

theorem nonunit_comp {k l : ℕ} {x : Fin k → ℝ} (h : Nonunit x)
    {v : Fin l → Fin k} (hv : Function.Injective v) : Nonunit (x ∘ v) :=
  fun a b c d ab ac ad bc bd cd => h (v a) (v b) (v c) (v d)
    (hv.ne ab) (hv.ne ac) (hv.ne ad) (hv.ne bc) (hv.ne bd) (hv.ne cd)

theorem shared_edge_ne {t a z w : ℝ} (ht : 0<t) (ha : 0<a) (hz : 0<z) (hw : 0<w)
    (apart : z≠w) (unit : t*a*z*w≠1) : F t a z≠F t a w := by
  intro h
  have ne := div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr apart)
    (show t*a+1≠0 by positivity)) (sub_ne_zero.mpr unit)) (show t*a*z*w≠0 by positivity)
  exact ne ((replace_difference ht ha hz hw).symm.trans (sub_eq_zero.mpr h))

theorem quartet_mono {k : ℕ} {x : Fin k → ℝ} (hp : ∀i, 0<x i) (ord : StrictMono x)
    {a b c d e f g h : Fin k} (ae : a≤e) (bf : b≤f) (cg : c≤g) (dh : d≤h) :
    x a*x b*x c*x d ≤ x e*x f*x g*x h := by
  have ab := mul_le_mul (ord.monotone ae) (ord.monotone bf) (hp b).le (hp e).le
  have abc := mul_le_mul ab (ord.monotone cg) (hp c).le (mul_nonneg (hp e).le (hp f).le)
  exact mul_le_mul abc (ord.monotone dh) (hp d).le (mul_nonneg (mul_nonneg (hp e).le (hp f).le) (hp g).le)

end RectangularCircumradii.Signed
