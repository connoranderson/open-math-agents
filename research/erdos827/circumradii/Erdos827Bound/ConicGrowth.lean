import Erdos827Bound.TransversalGrowth
import Erdos827Bound.ConicYield
/-! Transfer a magnitude selection theorem to the full configuration and count its multiplicity. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
namespace ConicGrowth

def sqCoord (p : Plane) : ℝ := (p 0)^2

def Floor (n k : ℕ) : Prop :=
  ∀ (S Y : Finset Plane),Y ⊆ S → Y.card=n → (∀p∈Y,p 0*p 1=1) →
    Set.InjOn sqCoord (↑Y:Set Plane) → k ≤ ((distinctFives S).filter (· ⊆ Y)).card

def Selection (n : ℕ) : Prop :=
  ∀ (x : Fin n → ℝ), (∀i,0<x i) → StrictMono x →
    ∃ f : Fin 5 → Fin n, Function.Injective f ∧ FiveGood (x ∘ f)

theorem point_coord {p : Plane} (onC : p 0*p 1=1) : point (p 0)=p := by
  have hn : p 0≠0 := by intro e;simp [e] at onC
  ext i
  fin_cases i
  · rfl
  · change (p 0)⁻¹=p 1
    field_simp
    linarith [mul_comm (p 0) (p 1)]

theorem enumerate {Y : Finset Plane} {n : ℕ} (sz : Y.card=n)
    (curve : ∀p∈Y,p 0*p 1=1) (distinct : Set.InjOn sqCoord (↑Y:Set Plane)) :
    ∃ t : Fin n → ℝ, (∀ i,point (t i)∈Y) ∧ (∀ i,t i≠0) ∧ StrictMono (fun i => (t i)^2) := by
  classical
  let R := Y.image sqCoord
  have cardinal : R.card=n := (card_image_of_injOn distinct).trans sz
  let x := R.orderEmbOfFin cardinal
  have pre (i : Fin n) : ∃p∈Y,sqCoord p=x i := mem_image.mp (R.orderEmbOfFin_mem cardinal i)
  choose p hp he using pre
  refine ⟨fun i => p i 0,fun i => (point_coord (curve _ (hp i))).symm ▸ hp i,?_,?_⟩
  · intro i e
    have z := curve _ (hp i)
    simp [e] at z
  · change StrictMono (fun i => sqCoord (p i))
    simp only [he]
    exact x.strictMono

noncomputable def selected {n : ℕ} (t : Fin n → ℝ) (f : Fin 5 → Fin n) : Finset Plane :=
  univ.image (fun i => point (t (f i)))

theorem selected_mem {S Y : Finset Plane} {n : ℕ} {t : Fin n → ℝ} (sub : Y ⊆ S)
    (pts : ∀i,point (t i)∈Y) (nz : ∀i,t i≠0) (ord : StrictMono (fun i => (t i)^2))
    {f : Fin 5 → Fin n} (fi : Function.Injective f) (good : FiveGood ((fun i => (t i)^2) ∘ f)) :
    selected t f ∈ (distinctFives S).filter (· ⊆ Y) := by
  classical
  have ti : Function.Injective t := fun i j e => ord.injective (congrArg (fun z : ℝ => z^2) e)
  have ui := ti.comp fi
  have ys : selected t f ⊆ Y := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact pts _
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ys.trans sub,?_⟩,
    squared_parameters_good (t ∘ f) (fun i => nz _) ui good⟩,ys⟩
  change (univ.image (fun i => point (t (f i)))).card=5
  rw [card_image_of_injective _ (by intro i j eq;exact ui (congrArg (fun p : Plane => p 0) eq))]
  simp

theorem floor_of_selection {n : ℕ} (selector : Selection n) : Floor n 1 := by
  intro S Y sub sz curve distinct
  obtain ⟨t,pt,nz,ord⟩ := enumerate sz curve distinct
  obtain ⟨f,fi,good⟩ := selector _ (fun i => sq_pos_of_ne_zero (nz i)) ord
  exact card_pos.mpr ⟨_,selected_mem sub pt nz ord fi good⟩

theorem next_floor {n k b : ℕ} (h5 : 5 ≤ n) (low : Floor n k)
    (step : ∀m : ℕ,(n+1).choose n*k  ≤  m*(n+1-5).choose (n-5) → b ≤ m) : Floor (n+1) b := by
  intro S Y sub sz curve distinct
  have grow := MagnitudeGrowth.grow (distinctFives S)
    (fun Z hZ => (mem_powersetCard.mp (mem_filter.mp hZ).1).2) h5 (S:=Y) (fun T hT => by
      obtain ⟨ts,tc⟩ := mem_powersetCard.mp hT
      exact low S T (ts.trans sub) tc (fun p hp => curve p (ts hp)) (distinct.mono (coe_subset.mpr ts)))
  rw [sz] at grow
  exact step _ grow

theorem standard_floor {k P Q : ℕ} (low : Floor 11 k)
    (up12 : ∀m : ℕ,12*k ≤ 7*m → P ≤ m) (up13 : ∀m : ℕ,13*P ≤ 8*m → Q ≤ m)
    (S : Finset Plane) (size : 25 ≤ S.card) (curve : ∀p∈S,p 0*p 1=1) :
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
  exact low S Y (ys.trans hXS) card (fun p hp => curve p (hXS (ys hp))) inj


theorem quadratic_of_standard {L : ℕ}
    (bound : ∀ S : Finset Plane,25 ≤ S.card → (∀ p∈S,p 0*p 1=1) → L ≤ (distinctFives S).card) :
    ConicYield.QuadraticCount L := by
  intro S origin w b hw hb size onC
  classical
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ) * w : ℂ) (by decide : 0<2)
  have hm0 : m ≠ 0 := by
    intro zero
    simp [zero,hb,hw] at hm
  let e := simMap m (-(m*origin)) hm0
  apply le_trans _ (ManyOnConic.count_preimage e ‖m‖ (sim_scale m _ hm0) S)
  apply bound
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



theorem three_hundred_four_of_nine (nine : Selection 9) : ConicYield.QuadraticCount 304 := by
  have ten : Floor 10 2 := next_floor (by decide : 5 ≤ 9) (floor_of_selection nine) (by
    intro m h;change 10*1 ≤ m*5 at h;omega)
  have eleven : Floor 11 4 := next_floor (by decide : 5 ≤ 10) ten (by
    intro m h;change 11*2 ≤ m*6 at h;omega)
  exact quadratic_of_standard (standard_floor (P:=7) (Q:=12) eleven (by omega) (by omega))

theorem two_hundred_eighty_four_of_nine (nine : Selection 9) {X : Finset Plane}
    (size : X.card=59) (gp : InGeneralPosition (X:Set Plane)) : 284 ≤ (distinctFives X).card := by
  apply ConicYield.at_59 (L:=284) _ (by decide) size gp
  intro S origin w b hw hb sz onC
  exact (by decide : 284 ≤ 304).trans (three_hundred_four_of_nine nine S origin w b hw hb sz onC)

end ConicGrowth
