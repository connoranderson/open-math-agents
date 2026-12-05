import Erdos827Bound.OfficialExcess
import CycleApexCount

/-! The number of cycle apices supported by a parallelogram is bounded by N−5 when N
points on the standard hyperbola always contain a rainbow five. -/
open Erdos827 EuclideanGeometry Finset RectangularCircumradii LinkWedges CircumradiusCycles
namespace ThresholdConic

def Bound (N : ℕ) : Prop := ∀ (T : Finset ℝ), (∀t∈T,t≠0) → N≤T.card →
  ∃ Y⊆T.image point, Y.card=5 ∧ HasDistinctCircumradii Y
theorem on_standard_of (hyp : Bound N) (S : Finset Plane) (size : N≤S.card) (onH : ∀ p∈S, p 0*p 1=1) :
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
  have sizeA : N≤A.card := by simpa [A, Finset.card_image_of_injOn inj] using size
  have nz (t) (ht : t∈A) : t≠0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    intro zero
    simpa [zero] using onH p hp
  obtain ⟨Y,hY,card,good⟩ := hyp A nz sizeA
  refine ⟨Y,hY.trans ?_,card,good⟩
  intro q hq
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
  rwa [he hp]

/-- A nondegenerate translated and rotated rectangular hyperbola is cut out
by the imaginary part of a quadratic complex monomial. -/
theorem quadratic_of (hyp : Bound N) (S : Finset Plane) (origin w : ℂ) (b : ℝ)
    (hw : w ≠ 0) (hb : b ≠ 0) (size : N ≤ S.card)
    (onC : ∀ p∈S, (w*(toComplex p-origin)^2).im=b) :
    ∃ Y ⊆ S, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ) * w : ℂ) (by decide : 0<2)
  have hm0 : m ≠ 0 := by
    intro zero
    simp [zero,hb,hw] at hm
  let e := simMap m (-(m*origin)) hm0
  apply five_in_preimage e ‖m‖ (sim_scale m _ hm0) S
  apply on_standard_of hyp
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

private theorem coord_line (j : Fin 2) :
    Collinear ℝ {x : Plane | x j=0} := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  fin_cases j
  · refine ⟨0,xy 0 1,?_⟩
    intro x hx
    refine ⟨x 1,?_⟩
    ext i
    fin_cases i
    · change x 0=x 1*0+0
      simpa using hx
    · change x 1=x 1*1+0
      ring
  · refine ⟨0,xy 1 0,?_⟩
    intro x hx
    refine ⟨x 0,?_⟩
    ext i
    fin_cases i
    · change x 0=x 0*1+0
      ring
    · change x 1=x 0*0+0
      simpa using hx

private theorem axis_cap (S : Finset Plane) (gp : NonTrilinear (S:Set Plane)) (j : Fin 2) :
    (S.filter (fun p => p j=0)).card≤2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
  have A := Finset.mem_filter.mp ha
  have B := Finset.mem_filter.mp hb
  have C := Finset.mem_filter.mp hc
  apply gp A.1 B.1 C.1 hab hbc hac
  apply (coord_line j).subset
  simp [Set.insert_subset_iff,A.2,B.2,C.2]

theorem pencil_set_of (hyp : Bound N) (hN : 5≤N) (S : Finset Plane) (tri : NonTrilinear (S:Set Plane)) (size : N≤S.card)
    (u v : ℝ) (nonzero : u*v≠0 ∨ u^2-v^2-1≠0)
    (onP : ∀ p∈S, (p 0)*(p 1)*(u^2-v^2-1)=u*v*((p 0)^2-(p 1)^2-1)) :
    ∃ Y ⊆ S, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  by_cases uv : u*v=0
  · have coef := nonzero.resolve_left (not_not.mpr uv)
    have sub : S ⊆ S.filter (fun p => p 0=0) ∪ S.filter (fun p => p 1=0) := by
      intro p hp
      have id := onP p hp
      rw [uv,zero_mul] at id
      rcases mul_eq_zero.mp ((mul_eq_zero.mp id).resolve_right coef) with a | b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,a⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,b⟩)
    have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c₀:=axis_cap S tri 0
    have c₁:=axis_cap S tri 1
    omega
  · let w : ℂ := ⟨-(u^2-v^2-1)/2,u*v⟩
    have hw : w≠0 := fun h => uv (congrArg Complex.im h)
    apply quadratic_of hyp S 0 w (u*v) hw uv size
    intro p hp
    have hv := onP p hp
    simp only [sub_zero,pow_two,Complex.mul_im,Complex.mul_re,Complex.orthonormalBasisOneI_repr_symm_apply]
    change (-(u^2-v^2-1)/2)*(_*_+_*_)+(u*v)*(_*_-_*_)=_
    simp [Complex.add_re, Complex.add_im]
    linarith only [hv]

private theorem off_base (X : Finset Plane) (tri : NonTrilinear (X:Set Plane))
    {d : Plane} (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X)
    (nl : d≠leftPt) (nr : d≠rightPt) : d 1≠0 := by
  intro h
  apply tri hl hr hd left_ne_right nr.symm nl.symm
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨0,xy 1 0,?_⟩
  intro p hp
  have hy : p 1=0 := by
    rcases hp with (rfl|rfl|hp)
    · rfl
    · rfl
    · exact (Set.mem_singleton_iff.mp hp) ▸ h
  refine ⟨p 0,?_⟩
  ext i
  fin_cases i
  · change p 0=p 0*1+0; ring
  · change p 1=p 0*0+0; simpa using hy

theorem figure_of (hyp : Bound N) (hN : 5≤N) (X A : Finset Plane) (d : Plane)
    (gp : InGeneralPosition (X : Set Plane)) (hA : A ⊆ X)
    (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X) (hm : -d∈X)
    (dl : d≠leftPt) (dr : d≠rightPt)
    (four : ({leftPt,rightPt,d,-d}:Finset Plane).card=4)
    (disj : Disjoint A {leftPt,rightPt,d,-d})
    (circs : ∀ a∈A, ∃ r, OnCircleOfRadius {a,d,leftPt} r ∧ OnCircleOfRadius {a,d,rightPt} r)
    (large : N-5<A.card) : ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  let Q : Finset Plane := {leftPt,rightPt,d,-d}
  have qX : Q ⊆ X := by
    intro p hp
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have sub : A ∪ Q ⊆ X := Finset.union_subset hA qX
  have tri : NonTrilinear ((A∪Q : Finset Plane):Set Plane) := fun _ ha _ hb _ hc hab hbc hac =>
    gp.1 (sub ha) (sub hb) (sub hc) hab hbc hac
  have size : N ≤ (A∪Q).card := by
    rw [Finset.card_union_of_disjoint disj,four]
    omega
  have nonzero : (d 0)*(d 1)≠0 ∨ (d 0)^2-(d 1)^2-1≠0 := by
    have hy := off_base X gp.1 hl hr hd dl dr
    by_cases h : d 0=0
    · right; rw [h]; nlinarith [sq_nonneg (d 1)]
    · exact .inl (mul_ne_zero h hy)
  obtain ⟨Y,hY,hcard,good⟩ := pencil_set_of hyp hN (A∪Q) tri size (d 0) (d 1) nonzero (by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨r,l,r'⟩ := circs p h
      have ne : p∉Q := Finset.disjoint_left.mp disj h
      simp only [Q,Finset.mem_insert,Finset.mem_singleton,not_or] at ne
      exact circle_to_pencil X gp d p hl hr hd (hA h) dl dr ne.1 ne.2.1 ne.2.2.1 r l r'
    · simp only [Q,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · change (-1:ℝ)*0*_=d 0*d 1*((-1)^2-0^2-1); ring
      · change (1:ℝ)*0*_=d 0*d 1*(1^2-0^2-1); ring
      · rfl
      · change (-d 0)*(-d 1)*_=d 0*d 1*((-d 0)^2-(-d 1)^2-1); ring)
  exact ⟨Y,hY.trans sub,hcard,good⟩

theorem apex_of (hyp : Bound N) (hN : 5≤N) (X A : Finset Plane) (q : Fin 4 → Plane)
    (gp : InGeneralPosition (X:Set Plane)) (aX : A⊆X) (qX : ∀ i, q i∈X)
    (qi : Function.Injective q) (diag : q 0+q 2=q 1+q 3)
    (apart : ∀ a∈A, ∀ i, a ≠ q i)
    (witness : ∀ a∈A, ∃ r, OnCircleOfRadius {a,q 1,q 0} r ∧ OnCircleOfRadius {a,q 1,q 2} r)
    (bad : ¬ ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y) : A.card≤N-5 := by
  classical
  by_contra! big
  obtain ⟨e,k,hk,sc,el,er,neg⟩ := normalize_diagonal (q 0) (q 2) (qi.ne (by decide))
  have em : e (q 3)= -e (q 1) := neg _ _ diag.symm
  have qmem (i : Fin 4) := Finset.mem_image_of_mem e (qX i)
  have neq {i j : Fin 4} (h : i≠j) : e (q i)≠e (q j) := (e.injective.comp qi).ne h
  have points : ({leftPt,rightPt,e (q 1),-e (q 1)}:Finset Plane).card=4 := by
    rw [←el,←er,←em]
    simp [neq (by decide : (0:Fin 4)≠2),neq (by decide : (0:Fin 4)≠1),
      neq (by decide : (0:Fin 4)≠3),neq (by decide : (2:Fin 4)≠1),neq (by decide : (2:Fin 4)≠3),
      neq (by decide : (1:Fin 4)≠3)]
  have disj : Disjoint (A.image e) {leftPt,rightPt,e (q 1),-e (q 1)} := by
    rw [←el,←er,←em]
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with h|h|h|h <;> exact apart a ha _ (e.injective h)
  apply bad
  apply five_in_preimage e k sc X
  apply figure_of hyp hN (X.image e) (A.image e) (e (q 1)) (general_image X gp e k hk.ne' sc)
      (Finset.image_subset_image aX) (el ▸ qmem 0) (er ▸ qmem 2) (qmem 1) (em ▸ qmem 3)
      (el ▸ neq (by decide : (1:Fin 4)≠0)) (er ▸ neq (by decide : (1:Fin 4)≠2)) points disj
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r,h₁,h₂⟩ := witness _ ha
    exact ⟨k*r,el ▸ circle_image_three e k sc _ _ _ r h₁,er ▸ circle_image_three e k sc _ _ _ r h₂⟩
  · rwa [Finset.card_image_of_injective _ e.injective]

open Classical in
theorem cycleApex_count_of (hyp : Bound N) (hN : 5≤N) {X Q : Finset Plane} {rad : Finset Plane → ℝ}
    (gp : InGeneralPosition (X:Set Plane))
    (hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q∈X.powersetCard 4)
    (bad : ¬ ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y) :
    (X.filter (cycleApex rad Q)).card≤N-5 := by
  classical
  let A := X.filter (cycleApex rad Q)
  by_cases any : A.Nonempty
  · obtain ⟨b,hb⟩ := any
    obtain ⟨bX,bcy⟩ := mem_filter.mp hb
    obtain ⟨q,r,hq,diag,cr⟩ := cycleApex_geometry gp.2 hr bX hQ bcy
    have qm (i : Fin 4) : q i∈Q := hq ▸ mem_image_of_mem q (mem_univ i)
    have qi := injective_of_outer_four (hq ▸ (mem_powersetCard.mp hQ).2)
    apply apex_of hyp hN X A q gp (filter_subset _ _) (fun i => (mem_powersetCard.mp hQ).1 (qm i)) qi diag _ _ bad
    · intro a ha i eq
      exact (mem_filter.mp ha).2.1 (eq ▸ qm i)
    · intro a ha
      obtain ⟨aX,acy⟩ := mem_filter.mp ha
      obtain ⟨r,h⟩ := cycleApex_ordered gp.2 hr aX hQ acy q hq diag
      refine ⟨r,?_,?_⟩
      · have z := h 0
        change OnCircleOfRadius {a,q 0,q 1} r at z
        rwa [Finset.pair_comm (q 1) (q 0)]
      · exact h 1
  · change A.card≤N-5
    simp [not_nonempty_iff_eq_empty.mp any]


theorem low_excess37_of (hyp : Bound 21) {X : Finset Plane} (hX : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (ex : ErdosThirtySeven.excess X≤31968) :
    ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y := by
  apply ErdosThirtySeven.low_excess_of_cap hX gp ex
  intro bad Q hQ
  exact cycleApex_count_of hyp (by decide) gp
    (fun _ ht h3 => CircumradiusColour.on_rad gp ht h3) hQ bad

end ThresholdConic
