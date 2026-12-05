import Hyperbola

/-! A continuous quadratic root parameterizes three of the four equal-radius triples. -/
open Real Set RectangularCircumradii
noncomputable section
namespace HyperbolaPasch
def aa (m t : ℝ) := t*(t+m)
def bb (m t : ℝ) := (364/5*m-m^2-1)*t-m*t^2-m
def cc (m t : ℝ) := m*(t+m)
noncomputable def root (m t : ℝ) : ℝ :=
  (bb m t+Real.sqrt ((bb m t)^2-4*aa m t*cc m t))/(2*aa m t)
def poly (m t y : ℝ) := aa m t*y^2-bb m t*y+cc m t

theorem root_bounds {m t l u : ℝ} (ha : 0<aa m t) (hl : poly m t l<0)
    (hu : 0<poly m t u) (hr : bb m t<2*aa m t*u) :
    l<root m t ∧ root m t<u ∧ poly m t (root m t)=0 := by
  let A:=aa m t
  let B:=bb m t
  let C:=cc m t
  change 0<A at ha
  change A*l^2-B*l+C<0 at hl
  change 0<A*u^2-B*u+C at hu
  change B<2*A*u at hr
  have dl : (2*A*l-B)^2 < B^2-4*A*C := by nlinarith [mul_neg_of_pos_of_neg ha hl]
  have du : B^2-4*A*C < (2*A*u-B)^2 := by nlinarith [mul_pos ha hu]
  have dl' := Real.lt_sqrt_of_sq_lt dl
  have du' := (Real.sqrt_lt' (by linarith : 0<2*A*u-B)).mpr du
  have ds := Real.sq_sqrt (show 0≤B^2-4*A*C by nlinarith [sq_nonneg (2*A*l-B)])
  change l<(B+√(B^2-4*A*C))/(2*A) ∧ _<u ∧ A*((B+√(B^2-4*A*C))/(2*A))^2-B*((B+√(B^2-4*A*C))/(2*A))+C=0
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<2*A)).mpr
    linarith
  · field_simp [ne_of_gt ha]
    rw [show A*4=4*A by ring]
    nlinarith [ds]

abbrev left : ℝ := 54/5
abbrev right : ℝ := 109/10

private theorem bounds3 {t : ℝ} (ht : t∈Icc left right) :
    12<root 3 t ∧ root 3 t<13 ∧ poly 3 t (root 3 t)=0 := by
  obtain ⟨lo,hi⟩ := ht
  have ht0 : 0<t := by linarith [show (0:ℝ)<left by norm_num]
  have ts : left^2≤t^2 := pow_le_pow_left₀ (by norm_num) lo 2
  have tu : t^2≤right^2 := pow_le_pow_left₀ ht0.le hi 2
  apply root_bounds
  · unfold aa; positivity
  all_goals norm_num [poly,aa,bb,cc,left,right] at * <;> nlinarith

private theorem bounds4 {t : ℝ} (ht : t∈Icc left right) :
    15<root 4 t ∧ root 4 t<16 ∧ poly 4 t (root 4 t)=0 := by
  obtain ⟨lo,hi⟩ := ht
  have ht0 : 0<t := by linarith [show (0:ℝ)<left by norm_num]
  have ts : left^2≤t^2 := pow_le_pow_left₀ (by norm_num) lo 2
  have tu : t^2≤right^2 := pow_le_pow_left₀ ht0.le hi 2
  apply root_bounds
  · unfold aa; positivity
  all_goals norm_num [poly,aa,bb,cc,left,right] at * <;> nlinarith

theorem poly_label {m t y : ℝ} (hm : 0 < m) (ht : 0<t) (hy : 0<y)
    (he : poly m t y=0) : F (1/m) y t=364/5 := by
  unfold F h
  unfold poly aa bb cc at he
  field_simp [ne_of_gt hm,ne_of_gt ht,ne_of_gt hy]
  linear_combination 5*he

def test (u v : ℝ) := (u*v+5*u+5*v+26-364)*(u*v)+5*u+5*v+25
noncomputable def curve (t : ℝ) := test (root 3 t) (root 4 t)

private theorem cont_root {m : ℝ} (hm : 0 < m) : ContinuousOn (root m) (Icc left right) := by
  unfold root aa bb cc
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have h : 0<t := lt_of_lt_of_le (by norm_num : (0:ℝ)<left) ht.1
    positivity

private theorem positive_left : 0<curve left := by
  obtain ⟨ha,ha',_⟩ := root_bounds (m:=3) (t:=left) (l:=127/10) (u:=13)
    (by norm_num [aa,left]) (by norm_num [poly,aa,bb,cc,left])
    (by norm_num [poly,aa,bb,cc,left]) (by norm_num [aa,bb,left])
  obtain ⟨hb,hb',_⟩ := root_bounds (m:=4) (t:=left) (l:=311/20) (u:=16)
    (by norm_num [aa,left]) (by norm_num [poly,aa,bb,cc,left])
    (by norm_num [poly,aa,bb,cc,left]) (by norm_num [aa,bb,left])
  let u:=root 3 left
  let v:=root 4 left
  change 127/10<u at ha
  change 311/20<v at hb
  have uv : (127/10:ℝ)*(311/20)<u*v := by nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have g : 0<u*v+5*u+5*v+26-364 := by linarith
  change 0<(u*v+5*u+5*v+26-364)*(u*v)+5*u+5*v+25
  nlinarith [mul_pos g (by linarith : 0<u*v)]

private theorem negative_right : curve right<0 := by
  obtain ⟨ha,ha',_⟩ := root_bounds (m:=3) (t:=right) (l:=12) (u:=63/5)
    (by norm_num [aa,right]) (by norm_num [poly,aa,bb,cc,right])
    (by norm_num [poly,aa,bb,cc,right]) (by norm_num [aa,bb,right])
  obtain ⟨hb,hb',_⟩ := root_bounds (m:=4) (t:=right) (l:=15) (u:=309/20)
    (by norm_num [aa,right]) (by norm_num [poly,aa,bb,cc,right])
    (by norm_num [poly,aa,bb,cc,right]) (by norm_num [aa,bb,right])
  let u:=root 3 right
  let v:=root 4 right
  change 12<u at ha
  change 15<v at hb
  change u<63/5 at ha'
  change v<309/20 at hb'
  have uv : u*v < (63/5:ℝ)*(309/20) := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0<v by linarith)]
  have uv' : 12*15<u*v := by nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have g : u*v+5*u+5*v+26-364 < -3 := by linarith
  change (u*v+5*u+5*v+26-364)*(u*v)+5*u+5*v+25<0
  nlinarith [mul_pos (by linarith : 0 < -(u*v+5*u+5*v+26-364)-3) (by linarith : 0<u*v)]

theorem pasch_intervals : ∃ u v t : ℝ, 12<u ∧ u<13 ∧ 15<v ∧ v<16 ∧ left≤t ∧ t≤right ∧
    F (1/3) u t=364/5 ∧ F (1/4) v t=364/5 ∧ F u v (1/5)=364/5 := by
  have cont : ContinuousOn curve (Icc left right) := by
    unfold curve test
    have c3 := cont_root (m:=3) (by norm_num)
    have c4 := cont_root (m:=4) (by norm_num)
    fun_prop
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (by norm_num : left≤right) cont
    (show 0∈Icc (curve right) (curve left) from ⟨negative_right.le,positive_left.le⟩)
  obtain ⟨hu,hu',pu⟩ := bounds3 ht
  obtain ⟨hv,hv',pv⟩ := bounds4 ht
  have ht' : 0<t := lt_of_lt_of_le (by norm_num : (0:ℝ)<left) ht.1
  refine ⟨_,_,t,hu,hu',hv,hv',ht.1,ht.2,poly_label (by norm_num) ht' (by linarith) pu,
    poly_label (by norm_num) ht' (by linarith) pv,?_⟩
  unfold curve test at eq
  unfold F h
  field_simp [ne_of_gt (by linarith : 0<root 3 t),ne_of_gt (by linarith : 0<root 4 t)]
  linear_combination eq

end HyperbolaPasch
