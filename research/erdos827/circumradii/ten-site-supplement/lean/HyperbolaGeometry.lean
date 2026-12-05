import Hyperbola

/-! Coordinates on a rectangular hyperbola. The fourth intersection parameter
of a circumcircle is the reciprocal of the product of the first three. -/
namespace RectangularCircumradii
open EuclideanGeometry
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
noncomputable def point (t : ℝ) : Plane := xy t t⁻¹
noncomputable def center (a b c : ℝ) : Plane :=
  xy ((a+b+c+(a*b*c)⁻¹)/2) ((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2)
noncomputable def radiusSq (a b c : ℝ) : ℝ :=
  ((1+(a*b)^2)*(1+(a*c)^2)*(1+(b*c)^2))/(4*(a*b*c)^2)

private theorem dist_point (t : ℝ) (o : Plane) :
    dist (point t) o ^ 2 = (t-o 0)^2+(t⁻¹-o 1)^2 := by
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]
  rfl

theorem circle_power {a b c t : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) (ht : t≠0) :
    dist (point t) (center a b c)^2-radiusSq a b c =
      (t-a)*(t-b)*(t-c)*(t-(a*b*c)⁻¹)/t^2 := by
  rw [dist_point]
  change (t-((a+b+c+(a*b*c)⁻¹)/2))^2 + (t⁻¹-((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2))^2 - _=_
  unfold radiusSq
  field_simp
  ring

private theorem chord {a b : ℝ} (ha : a≠0) (hb : b≠0) (hab : a≠b) (o o' : Plane)
    (he : dist (point a) o^2-dist (point a) o'^2 =
      dist (point b) o^2-dist (point b) o'^2) :
    a*b*(o 0-o' 0)=o 1-o' 1 := by
  simp only [dist_point] at he
  have h : (a*b*(-2)*(a-b))*(a*b*(o 0-o' 0)-(o 1-o' 1))=0 := by
    field_simp at he
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

theorem radius_formula {a b c r : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (o : Plane)
    (ea : dist (point a) o=r) (eb : dist (point b) o=r) (ec : dist (point c) o=r) :
    r^2=radiusSq a b c := by
  let k := center a b c
  have ka : dist (point a) k^2=radiusSq a b c :=
    sub_eq_zero.mp (by simpa only [sub_self,zero_mul,zero_div] using circle_power ha hb hc ha)
  have kb : dist (point b) k^2=radiusSq a b c :=
    sub_eq_zero.mp (by simpa using circle_power ha hb hc hb)
  have kc : dist (point c) k^2=radiusSq a b c :=
    sub_eq_zero.mp (by simpa using circle_power ha hb hc hc)
  have ab := chord ha hb hab o k (by rw [ea,eb,ka,kb])
  have ac := chord ha hc hac o k (by rw [ea,ec,ka,kc])
  have hx : a*(b-c)*(o 0-k 0)=0 := by linear_combination ab-ac
  have hx' := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hbc)))
  have hy : o 1=k 1 := by rw [hx'] at ab; exact sub_eq_zero.mp (by simpa using ab.symm)
  have eq : o=k := by ext i; fin_cases i <;> assumption
  rw [← ea,eq,ka]

theorem shared_radius_factors {a b c d : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) :
    radiusSq a b c=radiusSq a b d ↔ c^2=d^2 ∨ (a*b*c*d)^2=1 := by
  have factor : 4*a^2*b^2*c^2*d^2*(radiusSq a b c-radiusSq a b d)=
      (1+(a*b)^2)*(c^2-d^2)*((a*b*c*d)^2-1) := by
    unfold radiusSq
    field_simp
    ring
  have pos : 0<1+(a*b)^2 := by positivity
  constructor
  · intro he
    rw [he,sub_self,mul_zero] at factor
    rcases mul_eq_zero.mp factor.symm with h|h
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pos.ne'))
    · exact Or.inr (sub_eq_zero.mp h)
  · intro he
    have hz : (1+(a*b)^2)*(c^2-d^2)*((a*b*c*d)^2-1)=0 := by
      obtain h|h := he <;> simp [h]
    rw [hz] at factor
    exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (by positivity))

theorem four_radiusSq_eq_F {a b c : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    4*radiusSq a b c = F (a^2) (b^2) (c^2) := by
  unfold radiusSq F h
  field_simp
  ring

theorem radius_sq_eq_F {a b c r : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (o : Plane)
    (ea : dist (point a) o=r) (eb : dist (point b) o=r) (ec : dist (point c) o=r) :
    4*r^2=F (a^2) (b^2) (c^2) := by
  rw [radius_formula ha hb hc hab hac hbc o ea eb ec,four_radiusSq_eq_F ha hb hc]

end RectangularCircumradii
#print axioms RectangularCircumradii.circle_power
#print axioms RectangularCircumradii.radius_formula
#print axioms RectangularCircumradii.shared_radius_factors

#print axioms RectangularCircumradii.radius_sq_eq_F
