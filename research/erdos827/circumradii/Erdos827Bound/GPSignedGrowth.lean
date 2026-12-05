import Erdos827Bound.LargeConicYield
/-! Lifting eight distinct squared parameters using general position before and
after the similarity that normalizes a nondegenerate rectangular hyperbola. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
open ConicGrowth (sqCoord point_coord)
namespace GPMagnitude

def Eight : Prop := ∀ (T : Finset ℝ), (∀t∈T,t≠0) → NoFourConcyclic (T.image point : Set Plane) →
  8 ≤ (T.image (fun t => t^2)).card → ∃Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y

def QuadraticAt (n k : ℕ) : Prop :=
  ∀ (S : Finset Plane) (origin w : ℂ) (b : ℝ), w≠0 → b≠0 → InGeneralPosition (S : Set Plane) →
    n ≤ S.card → (∀p∈S,(w*(toComplex p-origin)^2).im=b) → k ≤ (distinctFives S).card

theorem restrict_gp {X Y : Finset Plane} (gp : InGeneralPosition (X:Set Plane)) (sub : Y⊆X) :
    InGeneralPosition (Y:Set Plane) :=
  ⟨Set.Triplewise.mono (coe_subset.mpr sub) gp.1,fun T ht h4 => gp.2 T (ht.trans (coe_subset.mpr sub)) h4⟩
def Floor (n k : ℕ) : Prop :=
  ∀ (S Y : Finset Plane),InGeneralPosition (S:Set Plane) → Y ⊆ S → Y.card=n → (∀p∈Y,p 0*p 1=1) →
    Set.InjOn sqCoord (↑Y:Set Plane) → k ≤ ((distinctFives S).filter (· ⊆ Y)).card


theorem eight_floor (hyp : Eight) : Floor 8 1 := by
  classical
  intro S Y gp sub sz curve distinct
  let coord := fun p : Plane => p 0
  let T := Y.image coord
  have ident : T.image point=Y := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      exact (point_coord (curve _ hq)).symm ▸ hq
    · intro hp
      exact mem_image.mpr ⟨coord p,mem_image_of_mem _ hp,point_coord (curve _ hp)⟩
  have nz : ∀t∈T,t≠0 := by
    rintro t ht zero
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    change p 0=0 at zero
    simpa [zero] using curve _ hp
  have mag : 8 ≤ (T.image (fun t => t^2)).card := by
    change 8 ≤ ((Y.image coord).image (fun t => t^2)).card
    rw [image_image]
    change 8 ≤ (Y.image sqCoord).card
    rw [card_image_of_injOn distinct,sz]
  obtain ⟨Z,zsub,z5,good⟩ := hyp T nz (by rw [ident];exact (restrict_gp gp sub).2) mag
  rw [ident] at zsub
  exact card_pos.mpr ⟨Z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨zsub.trans sub,z5⟩,good⟩,zsub⟩⟩
theorem next_floor {n k b : ℕ} (h5 : 5 ≤ n) (low : Floor n k)
    (step : ∀m : ℕ,(n+1).choose n*k  ≤  m*(n+1-5).choose (n-5) → b ≤ m) : Floor (n+1) b := by
  intro S Y gp sub sz curve distinct
  have grow := MagnitudeGrowth.grow (distinctFives S)
    (fun Z hZ => (mem_powersetCard.mp (mem_filter.mp hZ).1).2) h5 (S:=Y) (fun T hT => by
      obtain ⟨ts,tc⟩ := mem_powersetCard.mp hT
      exact low S T gp (ts.trans sub) tc (fun p hp => curve p (ts hp)) (distinct.mono (coe_subset.mpr ts)))
  rw [sz] at grow
  exact step _ grow

theorem standard_floor {k P Q : ℕ} (low : Floor 11 k)
    (up12 : ∀m : ℕ,12*k ≤ 7*m → P ≤ m) (up13 : ∀m : ℕ,13*P ≤ 8*m → Q ≤ m)
    (S : Finset Plane) (gp : InGeneralPosition (S:Set Plane)) (size : 25 ≤ S.card) (curve : ∀p∈S,p 0*p 1=1) :
    16*(P+Q) ≤ (distinctFives S).card := by
  classical
  obtain ⟨X,hXS,hX⟩ := exists_subset_card_eq size
  have cap : MagnitudeCounting.FiberCap sqCoord X := by
    intro r
    let F := X.filter (fun p => sqCoord p=r)
    by_cases non : F.Nonempty
    · obtain ⟨q,hq⟩ := non
      have bound : F ⊆ {q,point (-(q 0))} := by
        intro p hp
        obtain ⟨px,eq⟩ := mem_filter.mp hp
        have hh : (p 0)^2=(q 0)^2 := eq.trans (mem_filter.mp hq).2.symm
        have ep := point_coord (curve _ (hXS px))
        have eqQ := point_coord (curve _ (hXS (mem_filter.mp hq).1))
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
        · exact mem_insert.mpr (Or.inl (ep.symm.trans ((congrArg point h).trans eqQ)))
        · exact Finset.mem_insert_of_mem (mem_singleton.mpr (ep.symm.trans (congrArg point h)))
      exact (card_le_card bound).trans (card_le_two ..)
    · change F.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp non]
  apply MagnitudeGrowth.twentyfive_floor cap hX (distinctFives S)
    (fun Z hZ => (mem_powersetCard.mp (mem_filter.mp hZ).1).2) _ up12 up13
  intro Y hY
  obtain ⟨ys,card,inj⟩ := MagnitudeCounting.mem_sel.mp hY
  exact low S Y gp (ys.trans hXS) card (fun p hp => curve p (hXS (ys hp))) inj


theorem quadratic_of_standard {L : ℕ}
    (bound : ∀ S : Finset Plane,InGeneralPosition (S:Set Plane) → 25 ≤ S.card → (∀ p∈S,p 0*p 1=1) → L ≤ (distinctFives S).card) :
    QuadraticAt 25 L := by
  intro S origin w b hw hb gp size onC
  classical
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ) * w : ℂ) (by decide : 0<2)
  have hm0 : m ≠ 0 := by
    intro zero
    simp [zero,hb,hw] at hm
  let e := simMap m (-(m*origin)) hm0
  apply le_trans _ (ManyOnConic.count_preimage e ‖m‖ (sim_scale m _ hm0) S)
  apply bound
  · exact general_image S gp e ‖m‖ (norm_ne_zero_iff.mpr hm0) (sim_scale m _ hm0)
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




theorem eight_hundred (hyp : Eight) : QuadraticAt 25 800 := by
  have nine : Floor 9 3 := next_floor (by decide : 5 ≤ 8) (eight_floor hyp) (by
    intro m h;change 9*1 ≤ m*4 at h;omega)
  have ten : Floor 10 6 := next_floor (by decide : 5 ≤ 9) nine (by
    intro m h;change 10*3 ≤ m*5 at h;omega)
  have eleven : Floor 11 11 := next_floor (by decide : 5 ≤ 10) ten (by
    intro m h;change 11*6 ≤ m*6 at h;omega)
  exact quadratic_of_standard (standard_floor (P:=19) (Q:=31) eleven (by omega) (by omega))

end GPMagnitude
