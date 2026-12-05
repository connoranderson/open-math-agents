import Erdos827Bound.HyperbolaNinetySix

/-! Transfer conic lower bounds using the parallelogram normalization of the
15-subset proof, retaining the conic constant as a parameter. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
  CircumradiusCycles ErdosFiftyNine LinkWedges
open ManyOnConic
namespace ConicYield

/-- A lower bound for good five-sets on every nondegenerate rectangular hyperbola
containing at least 25 points. -/
def QuadraticCount (L : ℕ) : Prop :=
  ∀ (S : Finset Plane) (origin w : ℂ) (b : ℝ), w≠0 → b≠0 → 25≤S.card →
    (∀ p∈S, (w*(toComplex p-origin)^2).im=b) → L≤(distinctFives S).card

variable {L : ℕ}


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

theorem pencil_of (count : QuadraticCount L) (S : Finset Plane) (tri : NonTrilinear (S:Set Plane)) (size : 25≤S.card)
    (u v : ℝ) (nonzero : u*v≠0 ∨ u^2-v^2-1≠0)
    (onP : ∀ p∈S, (p 0)*(p 1)*(u^2-v^2-1)=u*v*((p 0)^2-(p 1)^2-1)) :
    L≤(distinctFives S).card := by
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
    apply count S 0 w (u*v) hw uv size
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

def pencilEq (d p : Plane) : Prop :=
  (p 0)*(p 1)*((d 0)^2-(d 1)^2-1)=(d 0)*(d 1)*((p 0)^2-(p 1)^2-1)

theorem figure_of (count : QuadraticCount L) (X A : Finset Plane) (d : Plane)
    (gp : InGeneralPosition (X : Set Plane)) (hA : A ⊆ X)
    (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X) (hm : -d∈X)
    (dl : d≠leftPt) (dr : d≠rightPt)
    (four : ({leftPt,rightPt,d,-d}:Finset Plane).card=4)
    (disj : Disjoint A {leftPt,rightPt,d,-d})
    (circs : ∀ a∈A, ∃ r, OnCircleOfRadius {a,d,leftPt} r ∧ OnCircleOfRadius {a,d,rightPt} r)
    (large : 20<A.card) : L≤(distinctFives X).card := by
  classical
  let Q : Finset Plane := {leftPt,rightPt,d,-d}
  have qX : Q ⊆ X := by
    intro p hp
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have sub : A ∪ Q ⊆ X := Finset.union_subset hA qX
  have tri : NonTrilinear ((A∪Q : Finset Plane):Set Plane) := fun _ ha _ hb _ hc hab hbc hac =>
    gp.1 (sub ha) (sub hb) (sub hc) hab hbc hac
  have size : 25 ≤ (A∪Q).card := by
    rw [Finset.card_union_of_disjoint disj,four]
    omega
  have nonzero : (d 0)*(d 1)≠0 ∨ (d 0)^2-(d 1)^2-1≠0 := by
    have hy := off_base X gp.1 hl hr hd dl dr
    by_cases h : d 0=0
    · right; rw [h]; nlinarith [sq_nonneg (d 1)]
    · exact .inl (mul_ne_zero h hy)
  have localCount := pencil_of count (A∪Q) tri size (d 0) (d 1) nonzero (by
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
  exact localCount.trans (card_monotone sub)

theorem apex_of (count : QuadraticCount L) (X A : Finset Plane) (q : Fin 4 → Plane)
    (gp : InGeneralPosition (X:Set Plane)) (aX : A⊆X) (qX : ∀ i, q i∈X)
    (qi : Function.Injective q) (diag : q 0+q 2=q 1+q 3)
    (apart : ∀ a∈A, ∀ i, a ≠ q i)
    (witness : ∀ a∈A, ∃ r, OnCircleOfRadius {a,q 1,q 0} r ∧ OnCircleOfRadius {a,q 1,q 2} r)
    (bad : (distinctFives X).card<L) : A.card≤20 := by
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
  apply bad.not_ge
  apply le_trans _ (count_preimage e k sc X)
  apply figure_of count (X.image e) (A.image e) (e (q 1)) (general_image X gp e k hk.ne' sc)
      (Finset.image_subset_image aX) (el ▸ qmem 0) (er ▸ qmem 2) (qmem 1) (em ▸ qmem 3)
      (el ▸ neq (by decide : (1:Fin 4)≠0)) (er ▸ neq (by decide : (1:Fin 4)≠2)) points disj
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r,h₁,h₂⟩ := witness _ ha
    exact ⟨k*r,el ▸ circle_image_three e k sc _ _ _ r h₁,er ▸ circle_image_three e k sc _ _ _ r h₂⟩
  · rwa [Finset.card_image_of_injective _ e.injective]

open Classical in
theorem cycle_cap_of (count : QuadraticCount L) {X Q : Finset Plane} {rad : Finset Plane → ℝ}
    (gp : InGeneralPosition (X:Set Plane))
    (hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q∈X.powersetCard 4)
    (bad : (distinctFives X).card<L) :
    (X.filter (cycleApex rad Q)).card≤20 := by
  classical
  let A := X.filter (cycleApex rad Q)
  by_cases any : A.Nonempty
  · obtain ⟨b,hb⟩ := any
    obtain ⟨bX,bcy⟩ := mem_filter.mp hb
    obtain ⟨q,r,hq,diag,cr⟩ := cycleApex_geometry gp.2 hr bX hQ bcy
    have qm (i : Fin 4) : q i∈Q := hq ▸ mem_image_of_mem q (mem_univ i)
    have qi := injective_of_outer_four (hq ▸ (mem_powersetCard.mp hQ).2)
    apply apex_of count X A q gp (filter_subset _ _) (fun i => (mem_powersetCard.mp hQ).1 (qm i)) qi diag _ _ bad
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
  · change A.card≤20
    simp [not_nonempty_iff_eq_empty.mp any]


private theorem wedge_if_few (count : QuadraticCount L) {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane))
    (small : (distinctFives X).card<L) :
    20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+
      212*((samePairs rad X 4).card-(poor4 rad X).card)+15*(X.powersetCard 3).card := by
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  exact aggregate_wedge_bound geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    (fun _ hQ => cycle_cap_of count gp hr hQ small)
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)

/-- Transfer any conic lower bound up to 284 to an arbitrary 59-point configuration. -/
theorem at_59 (count : QuadraticCount L) (le : L≤284) {X : Finset Plane} (size : X.card=59)
    (gp : InGeneralPosition (X : Set Plane)) : L ≤ (distinctFives X).card := by
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := Erdos827Bound.degree_six_cut_bound (F:=poor4 rad X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have many := Erdos827Bound.many_rainbows59 geom size cross (wedge_if_few count gp small)
  rw [← distinctFives_eq_colours gp] at many
  omega

/-- The same lower bound applies directly on sixty points. -/
theorem at_60 (count : QuadraticCount L) (le : L≤20532) {X : Finset Plane} (size : X.card=60)
    (gp : InGeneralPosition (X : Set Plane)) : L ≤ (distinctFives X).card := by
  by_contra! small
  have many := Erdos827Bound.many_rainbows60 (CircumradiusColour.cap gp) size (wedge_if_few count gp small)
  rw [← distinctFives_eq_colours gp] at many
  omega


theorem ninetysix_at_59 {X : Finset Plane} (sz : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    96≤(distinctFives X).card :=
  at_59 ManyOnConic.quadratic_ninetysix (by decide) sz gp

end ConicYield
