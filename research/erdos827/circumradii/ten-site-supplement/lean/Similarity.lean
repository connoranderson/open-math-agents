import ConicTwentyFive

/-! Transfer of the five-point property under a similarity of the plane. -/
namespace RectangularCircumradii
open Erdos827 Complex

theorem rainbow_preimage (e : Plane ≃ Plane) (k : ℝ)
    (scale : ∀ x y, dist (e x) (e y)=k*dist x y) (S : Finset Plane)
    (good : HasDistinctCircumradii (S.image e)) : HasDistinctCircumradii S := by
  classical
  have circ (T : Finset Plane) (r : ℝ) (h : OnCircleOfRadius T r) :
      OnCircleOfRadius (T.image e) (k*r) := by
    obtain ⟨o,ho⟩ := h
    refine ⟨e o,?_⟩
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    rw [scale,ho _ hx]
  intro T hT U hU ht hu hne r hTc hUc
  apply good _ (Finset.image_subset_image hT) _ (Finset.image_subset_image hU)
    (by rwa [Finset.card_image_of_injective _ e.injective])
    (by rwa [Finset.card_image_of_injective _ e.injective]) _ _ (circ T r hTc) (circ U r hUc)
  intro eq
  apply hne
  exact (Finset.image_injective e.injective) eq

theorem five_in_preimage (e : Plane ≃ Plane) (k : ℝ)
    (scale : ∀ x y, dist (e x) (e y)=k*dist x y) (S : Finset Plane)
    (h : ∃ Y ⊆ S.image e, Y.card=5 ∧ HasDistinctCircumradii Y) :
    ∃ Y ⊆ S, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨Y,hY,card,good⟩ := h
  let Z := Y.image e.symm
  have back : Z.image e = Y := by simp [Z,Finset.image_image]
  refine ⟨Z,?_,by simp [Z, Finset.card_image_of_injective _ e.symm.injective,card],?_⟩
  · apply (Finset.image_subset_image_iff e.injective).mp
    rwa [back]
  · apply rainbow_preimage e k scale
    rwa [back]

noncomputable abbrev toPlane := Complex.orthonormalBasisOneI.repr
noncomputable abbrev toComplex := Complex.orthonormalBasisOneI.repr.symm

noncomputable def simMap (m c : ℂ) (hm : m≠0) : Plane ≃ Plane where
  toFun p := toPlane (m*toComplex p+c)
  invFun q := toPlane ((toComplex q-c)/m)
  left_inv p := by simp only [LinearIsometryEquiv.symm_apply_apply,add_sub_cancel_right]
                   rw [mul_div_cancel_left₀ _ hm]; exact LinearIsometryEquiv.apply_symm_apply _ _
  right_inv q := by simp only [LinearIsometryEquiv.symm_apply_apply]
                    rw [mul_div_cancel₀ _ hm,sub_add_cancel]; exact LinearIsometryEquiv.apply_symm_apply _ _

theorem sim_scale (m c : ℂ) (hm : m≠0) (x y : Plane) :
    dist (simMap m c hm x) (simMap m c hm y)=‖m‖*dist x y := by
  change dist (toPlane _) (toPlane _) = _
  rw [toPlane.isometry.dist_eq,dist_add_right,dist_eq_norm,← mul_sub,norm_mul,
    ← dist_eq_norm,toComplex.isometry.dist_eq]

theorem on_standard (S : Finset Plane) (size : 25≤S.card) (onH : ∀ p∈S, p 0*p 1=1) :
    ∃ Y ⊆ S, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  let A := S.image (fun p => p 0)
  have he {p : Plane} (hp : p∈S) : point (p 0)=p := by
    have h := onH _ hp
    have hn : p 0≠0 := by intro zero; simp [zero] at h
    ext i
    fin_cases i
    · rfl
    · change (p 0)⁻¹=p 1
      field_simp
      linarith [mul_comm (p 0) (p 1)]
  have inj : Set.InjOn (fun (p : Plane) => p 0) (S : Set Plane) := by
    intro p hp q hq eq
    exact (he hp).symm.trans ((congrArg point eq).trans (he hq))
  have sizeA : 25≤A.card := by simpa [A, Finset.card_image_of_injOn inj] using size
  have nz (t) (ht : t∈A) : t≠0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    intro zero
    simpa [zero] using onH p hp
  obtain ⟨Y,hY,card,good⟩ := twenty_five_on_hyperbola A nz sizeA
  refine ⟨Y,hY.trans ?_,card,good⟩
  intro q hq
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
  rwa [he hp]

/-- A nondegenerate translated and rotated rectangular hyperbola is cut out
by the imaginary part of a quadratic complex monomial. -/
theorem five_on_quadratic (S : Finset Plane) (origin w : ℂ) (b : ℝ)
    (hw : w ≠ 0) (hb : b ≠ 0) (size : 25 ≤ S.card)
    (onC : ∀ p∈S, (w*(toComplex p-origin)^2).im=b) :
    ∃ Y ⊆ S, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ) * w : ℂ) (by decide : 0<2)
  have hm0 : m ≠ 0 := by
    intro zero
    simpa [zero,hb,hw] using hm
  let e := simMap m (-(m*origin)) hm0
  apply five_in_preimage e ‖m‖ (sim_scale m _ hm0) S
  apply on_standard
  · rwa [Finset.card_image_of_injective _ e.injective]
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    let z := m*(toComplex p-origin)
    have he : e p=toPlane z := by
      change toPlane (m*toComplex p + -(m*origin)) = _
      congr 1; ring
    have hid : z^2=(((2:ℝ)/b:ℝ):ℂ)*(w*(toComplex p-origin)^2) := by
      dsimp [z]; rw [mul_pow,hm]; ring
    have hi := congrArg Complex.im hid
    change (z^2).im = _ at hi
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,onC p hp] at hi
    rw [div_mul_cancel₀ _ hb] at hi
    rw [he]
    change z.re * z.im = 1
    rw [pow_two,Complex.mul_im] at hi
    linarith [mul_comm z.im z.re]

end RectangularCircumradii
#print axioms RectangularCircumradii.five_on_quadratic
