import Erdos827Bound.StableDensity

/-! Transfer conic lower bounds using the parallelogram normalization of the
earlier proof, retaining both the number of points and the conic constant as parameters. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
  CircumradiusCycles ErdosFiftyNine LinkWedges
open ManyOnConic
namespace ConicExtent

/-- A lower bound for good five-sets on every nondegenerate rectangular hyperbola
containing at least N points. -/
def QuadraticAt (N L : ℕ) : Prop :=
  ∀ (S : Finset Plane) (origin w : ℂ) (b : ℝ), w≠0 → b≠0 → N≤S.card →
    (∀ p∈S, (w*(toComplex p-origin)^2).im=b) → L≤(distinctFives S).card

variable {K L : ℕ}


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

theorem pencil_of (count : QuadraticAt (K+5) L) (S : Finset Plane) (tri : NonTrilinear (S:Set Plane)) (size : K+5≤S.card)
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

theorem figure_of (count : QuadraticAt (K+5) L) (X A : Finset Plane) (d : Plane)
    (gp : InGeneralPosition (X : Set Plane)) (hA : A ⊆ X)
    (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X) (hm : -d∈X)
    (dl : d≠leftPt) (dr : d≠rightPt)
    (four : ({leftPt,rightPt,d,-d}:Finset Plane).card=4)
    (disj : Disjoint A {leftPt,rightPt,d,-d})
    (circs : ∀ a∈A, ∃ r, OnCircleOfRadius {a,d,leftPt} r ∧ OnCircleOfRadius {a,d,rightPt} r)
    (large : K<A.card) : L≤(distinctFives X).card := by
  classical
  let Q : Finset Plane := {leftPt,rightPt,d,-d}
  have qX : Q ⊆ X := by
    intro p hp
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have sub : A ∪ Q ⊆ X := Finset.union_subset hA qX
  have tri : NonTrilinear ((A∪Q : Finset Plane):Set Plane) := fun _ ha _ hb _ hc hab hbc hac =>
    gp.1 (sub ha) (sub hb) (sub hc) hab hbc hac
  have size : K+5 ≤ (A∪Q).card := by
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

theorem apex_of (count : QuadraticAt (K+5) L) (X A : Finset Plane) (q : Fin 4 → Plane)
    (gp : InGeneralPosition (X:Set Plane)) (aX : A⊆X) (qX : ∀ i, q i∈X)
    (qi : Function.Injective q) (diag : q 0+q 2=q 1+q 3)
    (apart : ∀ a∈A, ∀ i, a ≠ q i)
    (witness : ∀ a∈A, ∃ r, OnCircleOfRadius {a,q 1,q 0} r ∧ OnCircleOfRadius {a,q 1,q 2} r)
    (bad : (distinctFives X).card<L) : A.card≤K := by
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
theorem cycle_cap_of (count : QuadraticAt (K+5) L) {X Q : Finset Plane} {rad : Finset Plane → ℝ}
    (gp : InGeneralPosition (X:Set Plane))
    (hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q∈X.powersetCard 4)
    (bad : (distinctFives X).card<L) :
    (X.filter (cycleApex rad Q)).card≤K := by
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
  · change A.card≤K
    simp [not_nonempty_iff_eq_empty.mp any]


theorem wedge_if_few (count : QuadraticAt (K+5) L) {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane))
    (small : (distinctFives X).card<L) :
    20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+
      (10*K+12)*((samePairs rad X 4).card-(poor4 rad X).card)+15*(X.powersetCard 3).card := by
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  exact aggregate_wedge_bound_cap K geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    (fun _ hQ => cycle_cap_of count gp hr hQ small)
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)


/-- Average over the n-point subsets of an (n+1)-point subset of the conic. -/
theorem conic_step {n k b : ℕ} (low : QuadraticAt n k) (hn : 5≤n)
    (round : ∀ m : ℕ,(n+1).choose n*k ≤ m*(n+1-5).choose (n-5) → b ≤ m) : QuadraticAt (n+1) b := by
  classical
  intro S origin w a hw ha size curve
  obtain ⟨U,us,sz⟩ := exists_subset_card_eq size
  have lc (T : Finset Plane) (ht : T∈U.powersetCard n) : k ≤ ((distinctFives S).filter (·⊆T)).card := by
    obtain ⟨tu,tc⟩ := mem_powersetCard.mp ht
    have ts := tu.trans us
    refine (low T origin w a hw ha (by omega) (fun p hp => curve p (ts hp))).trans (card_le_card ?_)
    intro Y hy
    obtain ⟨yp,yg⟩ := mem_filter.mp hy
    obtain ⟨yt,y5⟩ := mem_powersetCard.mp yp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨yt.trans ts,y5⟩,yg⟩,yt⟩
  have h := MagnitudeGrowth.grow (distinctFives S) (fun Y hy => (mem_powersetCard.mp (mem_filter.mp hy).1).2) hn lc
  rw [sz] at h
  exact (round _ h).trans (card_le_card (filter_subset _ _))

/-- Repeated one-point deletion preserves all integer rounding at every stage. -/
theorem conic_levels {A : ℕ} (low : QuadraticAt 25 A) (B C D E F G H I : ℕ)
    (b : ∀m : ℕ,26*A ≤ 21*m → B ≤ m) (c : ∀m : ℕ,27*B ≤ 22*m → C ≤ m)
    (d : ∀m : ℕ,28*C ≤ 23*m → D ≤ m) (e : ∀m : ℕ,29*D ≤ 24*m → E ≤ m)
    (f : ∀m : ℕ,30*E ≤ 25*m → F ≤ m) (g : ∀m : ℕ,31*F ≤ 26*m → G ≤ m)
    (h : ∀m : ℕ,32*G ≤ 27*m → H ≤ m) (i : ∀m : ℕ,33*H ≤ 28*m → I ≤ m) :
    QuadraticAt 26 B ∧ QuadraticAt 33 I := by
  have h26 : QuadraticAt 26 B := conic_step low (by decide) (fun m hq => b m (by change 26*A ≤ m*21 at hq;omega))
  have h27 : QuadraticAt 27 C := conic_step h26 (by decide) (fun m hq => c m (by change 27*B ≤ m*22 at hq;omega))
  have h28 : QuadraticAt 28 D := conic_step h27 (by decide) (fun m hq => d m (by change 28*C ≤ m*23 at hq;omega))
  have h29 : QuadraticAt 29 E := conic_step h28 (by decide) (fun m hq => e m (by change 29*D ≤ m*24 at hq;omega))
  have h30 : QuadraticAt 30 F := conic_step h29 (by decide) (fun m hq => f m (by change 30*E ≤ m*25 at hq;omega))
  have h31 : QuadraticAt 31 G := conic_step h30 (by decide) (fun m hq => g m (by change 31*F ≤ m*26 at hq;omega))
  have h32 : QuadraticAt 32 H := conic_step h31 (by decide) (fun m hq => h m (by change 32*G ≤ m*27 at hq;omega))
  have h33 : QuadraticAt 33 I := conic_step h32 (by decide) (fun m hq => i m (by change 33*H ≤ m*28 at hq;omega))
  exact ⟨h26,h33⟩

end ConicExtent
