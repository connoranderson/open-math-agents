import QuartetExtremizers
import PencilBound

/-! The minimum on each individual rectangular hyperbola, including arbitrary
translations, rotations and scales. -/
open Classical Finset RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaQuartets

private theorem inverse_scale (e : Plane ≃ Plane) {c : ℝ} (hc : c≠0)
    (scale : ∀x y,dist (e x) (e y)=c*dist x y) (x y : Plane) :
    dist (e.symm x) (e.symm y)=c⁻¹*dist x y := by
  have eq:=scale (e.symm x) (e.symm y)
  simp only [Equiv.apply_symm_apply] at eq
  rw [eq,←mul_assoc,inv_mul_cancel₀ hc,one_mul]

private theorem count_pull (e : Plane ≃ Plane) (c : ℝ)
    (scale : ∀x y,dist (e x) (e y)=c*dist x y) (X : Finset Plane) :
    (rainbows (X.image e)).card≤(rainbows X).card := by
  classical
  rw [←card_image_of_injective (rainbows (X.image e)) (Finset.image_injective e.symm.injective)]
  apply card_le_card
  intro Y h
  obtain ⟨Q,hQ,rfl⟩:=mem_image.mp h
  obtain ⟨hsize,good⟩:=mem_filter.mp hQ
  obtain ⟨qx,q4⟩:=mem_powersetCard.mp hsize
  have back : (Q.image e.symm).image e=Q:=by simp [image_image]
  have sub : Q.image e.symm⊆X:=by
    apply (image_subset_image_iff e.injective).mp
    rwa [back]
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,(card_image_of_injective _ e.symm.injective).trans q4⟩,
    rainbow_preimage e c scale _ (by rwa [back])⟩

theorem count_image (e : Plane ≃ Plane) (c : ℝ) (hc : c≠0)
    (scale : ∀x y,dist (e x) (e y)=c*dist x y) (X : Finset Plane) :
    (rainbows (X.image e)).card=(rainbows X).card := by
  apply le_antisymm (count_pull e c scale X)
  simpa [image_image] using count_pull e.symm c⁻¹ (inverse_scale e hc scale) (X.image e)

theorem minimum_on_curve (m r : ℕ) (hr : r≤1) (onC : Plane→Prop) (e : Plane ≃ Plane)
    (c : ℝ) (hc : c≠0) (scale : ∀x y,dist (e x) (e y)=c*dist x y)
    (curve : ∀ p,onC p ↔ e p 0*e p 1=1) :
    IsLeast {k : ℕ | ∃ X : Finset Plane,X.card=2*m+r ∧ (∀p∈X,onC p) ∧
        InGeneralPosition (X : Set Plane) ∧ (rainbows X).card=k} (minimum m r) := by
  classical
  constructor
  · let X:=(extreme m r).image point
    refine ⟨X.image e.symm,?_,?_,general_image X (extreme_general m r)
      e.symm c⁻¹ (inv_ne_zero hc) (inverse_scale e hc scale),?_⟩
    · rw [card_image_of_injective _ e.symm.injective,card_image_of_injective _ point_injective,extreme_size]
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
      obtain ⟨t,ht,rfl⟩:=mem_image.mp hq
      rw [curve,Equiv.apply_symm_apply]
      change t*t⁻¹=1
      exact mul_inv_cancel₀ (extreme_nz ht)
    · rw [count_image e.symm _ (inv_ne_zero hc) (inverse_scale e hc scale),extreme_count m r hr]
  · rintro _ ⟨X,sz,xc,gp,rfl⟩
    let Y:=X.image e
    let T:=Y.image (fun p : Plane=>p 0)
    have xy (p) (hp : p∈Y) : p 0*p 1=1 := by
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hp
      exact (curve _).mp (xc x hx)
    have nn (p) (hp : p∈Y) : p 0≠0:=by
      intro z;have :=xy p hp;simp [z] at this
    have recover (p) (hp : p∈Y) : point (p 0)=p := by
      ext i;fin_cases i
      · rfl
      · change (p 0)⁻¹=p 1
        field_simp [nn p hp]
        linarith [xy p hp,mul_comm (p 0) (p 1)]
    have eq : T.image point=Y := by
      ext p
      constructor
      · intro h;obtain ⟨t,ht,rfl⟩:=mem_image.mp h
        obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
        rwa [recover x hx]
      · intro hp;exact mem_image.mpr ⟨p 0,mem_image_of_mem _ hp,recover p hp⟩
    have ts : T.card=2*m+r := by
      rw [←card_image_of_injective T point_injective,eq,card_image_of_injective _ e.injective,sz]
    have nz (t) (ht : t∈T) : t≠0 := by obtain ⟨p,hp,rfl⟩:=mem_image.mp ht;exact nn p hp
    have ygp:=general_image X gp e c hc scale
    have h:=lower_bound T nz (eq ▸ ygp.2) m r hr ts
    rw [eq,count_image e c hc scale] at h
    exact h

/-- For a nonzero complex coefficient w and a nonzero real level b, the locus
Im(w·(z−o)²)=b is a rectangular hyperbola. The value is attained on this very locus. -/
theorem minimum_quadratic (m r : ℕ) (hr : r≤1) (o w : ℂ) (b : ℝ) (hw : w≠0) (hb : b≠0) :
    IsLeast {k : ℕ | ∃ X : Finset Plane,X.card=2*m+r ∧
        (∀ p∈X,(w*(toComplex p-o)^2).im=b) ∧ InGeneralPosition (X : Set Plane) ∧
        (rainbows X).card=k} (16*m.choose 4+8*r*m.choose 3) := by
  classical
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ)*w : ℂ) (by decide : 0<2)
  have ha0 : a≠0 := by intro e;simp [e,hb,hw] at ha
  let e:=simMap a (-(a*o)) ha0
  apply minimum_on_curve m r hr _ e ‖a‖ (norm_ne_zero_iff.mpr ha0) (sim_scale a _ ha0)
  intro p
  let z:=a*(toComplex p-o)
  have he : e p=toPlane z := by change toPlane (a*toComplex p + -(a*o))= _; congr 1;ring
  have hz : z^2=(((2:ℝ)/b:ℝ):ℂ)*(w*(toComplex p-o)^2) := by dsimp [z];rw [mul_pow,ha];ring
  have raw : 2*(z.re*z.im)=(2/b)*(w*(toComplex p-o)^2).im := by
    calc
      _ = (z^2).im := by simp [pow_two,Complex.mul_im];ring
      _ = _ := by rw [hz,Complex.mul_im];simp
  have normalized : z.re*z.im=(w*(toComplex p-o)^2).im/b := by
    field_simp [hb] at raw ⊢
    linarith
  rw [he]
  change _ ↔ z.re*z.im=1
  rw [normalized,div_eq_iff hb,one_mul]

/-- Among seven points on any fixed nondegenerate rectangular hyperbola the
smallest number of rainbow quartets is eight. -/
theorem seven_quadratic (o w : ℂ) (b : ℝ) (hw : w≠0) (hb : b≠0) :
    IsLeast {k : ℕ | ∃ X : Finset Plane,X.card=7 ∧
        (∀ p∈X,(w*(toComplex p-o)^2).im=b) ∧ InGeneralPosition (X : Set Plane) ∧
        (rainbows X).card=k} 8 := minimum_quadratic 3 1 (by decide) o w b hw hb

#print axioms minimum_quadratic
#print axioms seven_quadratic
end HyperbolaQuartets
