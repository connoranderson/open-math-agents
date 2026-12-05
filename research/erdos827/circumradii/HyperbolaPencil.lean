import HyperbolaGeometry

namespace RectangularCircumradii

private def norm2 (x y : ℝ) := x^2+y^2
private def twiceArea (x y u v : ℝ) := x*v-y*u
private def dot2 (x y u v : ℝ) := x*u+y*v

private theorem dsq (x y : ℝ) (o : Plane) :
    dist (xy x y) o^2=norm2 (x-o 0) (y-o 1) := by
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]
  rfl

private theorem triangle_id (x y u v a b : ℝ) (o : Plane) (r : ℝ)
    (hx : dist (xy x y) o=r) (hu : dist (xy u v) o=r) (ha : dist (xy a b) o=r) :
    4*(twiceArea (x-a) (y-b) (u-a) (v-b))^2*r^2 =
      norm2 (x-a) (y-b)*norm2 (u-a) (v-b)*norm2 (x-u) (y-v) := by
  let px := x-a
  let py := y-b
  let qx := u-a
  let qy := v-b
  let kx := o 0-a
  let ky := o 1-b
  have dp : 2*dot2 kx ky px py=norm2 px py := by
    have H := (dsq x y o).symm.trans ((congrArg (·^2) (hx.trans ha.symm)).trans (dsq a b o))
    dsimp [dot2,norm2,px,py,kx,ky] at *
    linarith only [H]
  have dq : 2*dot2 kx ky qx qy=norm2 qx qy := by
    have H := (dsq u v o).symm.trans ((congrArg (·^2) (hu.trans ha.symm)).trans (dsq a b o))
    dsimp [dot2,norm2,qx,qy,kx,ky] at *
    linarith only [H]
  have kr : r^2=norm2 kx ky := by
    rw [← ha,dsq]
    dsimp [norm2,kx,ky]
    ring
  have id1 : 4*(twiceArea px py qx qy)^2*norm2 kx ky=
      norm2 ((2*dot2 kx ky px py)*qx-(2*dot2 kx ky qx qy)*px)
        ((2*dot2 kx ky px py)*qy-(2*dot2 kx ky qx qy)*py) := by
    unfold twiceArea norm2 dot2; ring
  rw [dp,dq] at id1
  change 4*(twiceArea px py qx qy)^2*r^2=_
  rw [kr,id1]
  dsimp [px,py,qx,qy,norm2]; ring

/-- With the nonshared vertices at (−1,0),(1,0), the nonconcyclic shared-edge
collision condition is collinearity of (1,0), z², and w² in the complex plane.
The omitted factor is exactly the concyclicity determinant. -/
theorem radius_pencil (x y u v r : ℝ) (o o' : Plane)
    (ec : dist (xy (-1) 0) o=r) (ex : dist (xy x y) o=r) (eu : dist (xy u v) o=r)
    (ed : dist (xy 1 0) o'=r) (ex' : dist (xy x y) o'=r) (eu' : dist (xy u v) o'=r)
    (distinct : x≠u ∨ y≠v) :
    (x^2+y^2-1)*v=(u^2+v^2-1)*y ∨ x*y*(u^2-v^2-1)=u*v*(x^2-y^2-1) := by
  let C := twiceArea (x+1) y (u+1) v
  let D := twiceArea (x-1) y (u-1) v
  let L := dot2 (x+1) y (u+1) v
  let M := dot2 (x-1) y (u-1) v
  have ce : 4*C^2*r^2=(C^2+L^2)*norm2 (x-u) (y-v) := by
    have h := triangle_id x y u v (-1) 0 o r ex eu ec
    simp only [sub_neg_eq_add,sub_zero] at h
    have e : norm2 (x+1) y*norm2 (u+1) v=C^2+L^2 := by dsimp [C,L,twiceArea,dot2,norm2]; ring
    rw [e] at h; exact h
  have de : 4*D^2*r^2=(D^2+M^2)*norm2 (x-u) (y-v) := by
    have h := triangle_id x y u v 1 0 o' r ex' eu' ed
    simp only [sub_zero] at h
    have e : norm2 (x-1) y*norm2 (u-1) v=D^2+M^2 := by dsimp [D,M,twiceArea,dot2,norm2]; ring
    rw [e] at h; exact h
  have ne : norm2 (x-u) (y-v)≠0 := by
    rcases distinct with h|h <;> dsimp [norm2] <;> positivity
  have zero : ((C*M-D*L)*(C*M+D*L))*norm2 (x-u) (y-v)=0 := by
    linear_combination D^2*ce-C^2*de
  have z := mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right ne)
  rcases z with h|h <;> dsimp [C,D,L,M,twiceArea,dot2] at h
  · left; linarith only [h]
  · right; linarith only [h]

theorem cyclic_factor {x y u v : ℝ} (hy : y≠0)
    (h : (x^2+y^2-1)*v=(u^2+v^2-1)*y) :
    ∃ o : Plane, dist (xy (-1) 0) o=dist (xy 1 0) o ∧
      dist (xy x y) o=dist (xy 1 0) o ∧ dist (xy u v) o=dist (xy 1 0) o := by
  let q := (x^2+y^2-1)/(2*y)
  let o := xy 0 q
  have os (s t : ℝ) : dist (xy s t) o^2=s^2+(t-q)^2 := by
    rw [dsq]; change (s-0)^2+(t-q)^2=_; ring
  have e₁ : dist (xy (-1) 0) o^2=dist (xy 1 0) o^2 := by rw [os,os]; ring
  have e₂ : dist (xy x y) o^2=dist (xy 1 0) o^2 := by rw [os,os]; dsimp [q]; field_simp; ring
  have e₃ : dist (xy u v) o^2=dist (xy 1 0) o^2 := by
    rw [os,os]; dsimp [q]; field_simp
    linear_combination -4*y*h
  exact ⟨o,(pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2≠0)).mp e₁,
    (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2≠0)).mp e₂,
    (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2≠0)).mp e₃⟩

end RectangularCircumradii
