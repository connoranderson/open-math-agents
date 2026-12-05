import FiveBase

/-! Six squared hyperbola parameters with a separated antipodal closest pair. -/
open Real Set RectangularCircumradii
noncomputable section
namespace ClosestPasch
abbrev K : ℝ := 1132625/1024
abbrev loW : ℝ := 8461/10
abbrev hiW : ℝ := 4231/5

def A (m w : ℝ) := 1+m*w
def B (m w : ℝ) := (K*m-(m^2+1))*w-m*(w^2+1)
def C (m w : ℝ) := m*w*(1+m*w)
def poly (m w y : ℝ) := A m w*y^2-B m w*y+C m w
def root (m w : ℝ) := (B m w+Real.sqrt ((B m w)^2-4*A m w*C m w))/(2*A m w)

private theorem box {m w l u : ℝ} (ha : 0<A m w) (hl : poly m w l<0)
    (hu : 0<poly m w u) (hr : B m w<2*A m w*u) :
    l<root m w ∧ root m w<u ∧ poly m w (root m w)=0 := by
  let a:=A m w
  let b:=B m w
  let c:=C m w
  change 0<a at ha
  change a*l^2-b*l+c<0 at hl
  change 0<a*u^2-b*u+c at hu
  change b<2*a*u at hr
  have dl : (2*a*l-b)^2 < b^2-4*a*c := by nlinarith [mul_neg_of_pos_of_neg ha hl]
  have du : b^2-4*a*c < (2*a*u-b)^2 := by nlinarith [mul_pos ha hu]
  have dl' := Real.lt_sqrt_of_sq_lt dl
  have du' := (Real.sqrt_lt' (by linarith : 0<2*a*u-b)).mpr du
  have ds := Real.sq_sqrt (show 0≤b^2-4*a*c by nlinarith [sq_nonneg (2*a*l-b)])
  change l<(b+√(b^2-4*a*c))/(2*a) ∧ _<u ∧ a*((b+√(b^2-4*a*c))/(2*a))^2-b*((b+√(b^2-4*a*c))/(2*a))+c=0
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<2*a)).mpr
    linarith
  · field_simp [ne_of_gt ha]
    rw [show a*4=4*a by ring]
    nlinarith [ds]

private theorem bounds1 {w : ℝ} (hw : w∈Icc loW hiW) :
    254<root 1 w ∧ root 1 w<255 ∧ poly 1 w (root 1 w)=0 := by
  obtain ⟨lo,hi⟩:=hw
  have z : 0≤w-loW := sub_nonneg.mpr lo
  have gap : w-loW≤1/10 := by norm_num [loW,hiW] at *; linarith
  have z2 : (w-loW)^2≤(1/10:ℝ)^2 := pow_le_pow_left₀ z gap 2
  have nz2 := sq_nonneg (w-loW)
  apply box
  all_goals norm_num [A,B,C,poly,loW,hiW,K] at *; nlinarith

private theorem bounds16 {w : ℝ} (hw : w∈Icc loW hiW) :
    158<root 16 w ∧ root 16 w<159 ∧ poly 16 w (root 16 w)=0 := by
  obtain ⟨lo,hi⟩:=hw
  have z : 0≤w-loW := sub_nonneg.mpr lo
  have gap : w-loW≤1/10 := by norm_num [loW,hiW] at *; linarith
  have z2 : (w-loW)^2≤(1/10:ℝ)^2 := pow_le_pow_left₀ z gap 2
  have nz2 := sq_nonneg (w-loW)
  apply box
  all_goals norm_num [A,B,C,poly,loW,hiW,K] at *; nlinarith

private theorem poly_eq {m w y : ℝ} (hm : 0 < m) (hw : 0<w) (hy : 0<y)
    (p : poly m w y=0) : F (1/m) y (1/w)=K := by
  unfold poly A B C at p
  unfold F h
  field_simp [ne_of_gt hm,ne_of_gt hw,ne_of_gt hy]
  linear_combination 1024*p

private def g (w : ℝ) := F (root 1 w) (root 16 w) (1/64)
private theorem cont_root {m : ℝ} (hm : 0 < m) : ContinuousOn (root m) (Icc loW hiW) := by
  unfold root A B C
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro w h
    have hw : 0<w := lt_of_lt_of_le (by norm_num : 0<loW) h.1
    positivity

private theorem cont_g : ContinuousOn g (Icc loW hiW) := by
  have c₁:=cont_root (m:=1) (by norm_num)
  have c₂:=cont_root (m:=16) (by norm_num)
  have n₁ (w) (hw : w∈Icc loW hiW) : root 1 w≠0 := ne_of_gt (lt_trans (by norm_num) (bounds1 hw).1)
  have n₂ (w) (hw : w∈Icc loW hiW) : root 16 w≠0 := ne_of_gt (lt_trans (by norm_num) (bounds16 hw).1)
  have n₃ (w) (hw : w∈Icc loW hiW) : root 1 w*root 16 w*(1/64)≠0 :=
    mul_ne_zero (mul_ne_zero (n₁ w hw) (n₂ w hw)) (by norm_num)
  unfold g F h
  have cp : ContinuousOn (fun w=>root 1 w*root 16 w*(1/64)) (Icc loW hiW) :=
    (c₁.mul c₂).mul continuousOn_const
  exact (((cp.add (continuousOn_const.div cp n₃)).add (c₁.add (continuousOn_const.div c₁ n₁))).add
    (c₂.add (continuousOn_const.div c₂ n₂))).add continuousOn_const

private theorem monoUV {u v x y : ℝ} (hu : 100≤u) (hv : 100≤v) (ux : u≤x) (vy : v≤y) :
    F u v (1/64)≤F x y (1/64) := by
  have hprod : 1≤u*v*(1/64) := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have u1 : 1≤u := by linarith
  have v1 : 1≤v := by linarith
  have up := mono_h_le hprod (show u*v*(1/64)≤x*y*(1/64) by
    gcongr; linarith)
  unfold F
  linarith [mono_h_le u1 ux,mono_h_le v1 vy]

private theorem leftValue : K≤g loW := by
  have h1 := box (m:=1) (w:=loW) (l:=2543/10) (u:=255)
    (by norm_num [A,loW]) (by norm_num [poly,A,B,C,K,loW])
    (by norm_num [poly,A,B,C,K,loW]) (by norm_num [A,B,K,loW])
  have h16 := box (m:=16) (w:=loW) (l:=1584/10) (u:=159)
    (by norm_num [A,loW]) (by norm_num [poly,A,B,C,K,loW])
    (by norm_num [poly,A,B,C,K,loW]) (by norm_num [A,B,K,loW])
  apply le_trans (show K≤F (2543/10) (1584/10) (1/64) by norm_num [F,h,K])
  exact monoUV (by norm_num) (by norm_num) h1.1.le h16.1.le

private theorem rightValue : g hiW≤K := by
  have h1 := box (m:=1) (w:=hiW) (l:=254) (u:=2543/10)
    (by norm_num [A,hiW]) (by norm_num [poly,A,B,C,K,hiW])
    (by norm_num [poly,A,B,C,K,hiW]) (by norm_num [A,B,K,hiW])
  have h16 := box (m:=16) (w:=hiW) (l:=158) (u:=1583/10)
    (by norm_num [A,hiW]) (by norm_num [poly,A,B,C,K,hiW])
    (by norm_num [poly,A,B,C,K,hiW]) (by norm_num [A,B,K,hiW])
  apply le_trans _ (show F (2543/10) (1583/10) (1/64)≤K by norm_num [F,h,K])
  exact monoUV (by linarith [h1.1]) (by linarith [h16.1]) h1.2.1.le h16.2.1.le

theorem parameters : ∃u v w : ℝ,254<u ∧ u<255 ∧ 158<v ∧ v<159 ∧ loW≤w ∧ w≤hiW ∧
    F 1 u (1/w)=K ∧ F (1/16) v (1/w)=K ∧ F u v (1/64)=K := by
  obtain ⟨w,hw,eq⟩:=intermediate_value_Icc' (by norm_num : loW≤hiW) cont_g
    (show K∈Icc (g hiW) (g loW) from ⟨rightValue,leftValue⟩)
  obtain ⟨lu,hu,pu⟩:=bounds1 hw
  obtain ⟨lv,hv,pv⟩:=bounds16 hw
  have hp:0<w:=lt_of_lt_of_le (by norm_num : 0<loW) hw.1
  refine ⟨_,_,w,lu,hu,lv,hv,hw.1,hw.2,?_,poly_eq (by norm_num) hp (by linarith) pv,eq⟩
  simpa only [div_one] using poly_eq (by norm_num) hp (by linarith) pu

end ClosestPasch
#print axioms ClosestPasch.parameters
