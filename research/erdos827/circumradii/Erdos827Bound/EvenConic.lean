import Erdos827Bound.GPEightYield
/-! Direct transversal bounds for an even number of points on a rectangular hyperbola. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
open ConicGrowth (sqCoord point_coord)
namespace GPMagnitude

theorem all_pairs {α κ : Type*} [DecidableEq α] [DecidableEq κ] {g : α → κ} {X : Finset α}
    (cap : MagnitudeCounting.FiberCap g X) {n k : ℕ} (sz : X.card=2*n) (h5 : 5 ≤ n)
    (G : Finset (Finset α)) (hg : ∀Y∈G,Y.card=5)
    (base : ∀T∈MagnitudeCounting.sel g X n,k ≤ (G.filter (· ⊆ T)).card) :
    32*k ≤ G.card := by
  classical
  obtain ⟨f,capF,labels,coarse⟩ := MagnitudeCounting.pair_labels cap sz
  let W := MagnitudeCounting.sel f X n
  have nc : W.card=2^n := MagnitudeCounting.full_pair_count capF sz labels
  have bounds : W.card*k ≤ G.card*2^(n-5) := by
    apply card_mul_le_card_mul (fun (T Y : Finset α) => Y⊆T)
    · intro T ht
      obtain ⟨sub,tc,inj⟩ := MagnitudeCounting.mem_sel.mp ht
      exact base _ (MagnitudeCounting.mem_sel.mpr ⟨sub,tc,fun a ha b hb eq =>
        inj ha hb (coarse a (sub ha) b (sub hb) eq)⟩)
    · intro Y hY
      have h := MagnitudeCounting.extensions_full (Y:=Y) labels capF
      rwa [hg _ hY] at h
  rw [nc,show n=(n-5)+5 by omega] at bounds
  have pos : 0 < (2:ℕ)^(n-5) := pow_pos (by decide) _
  simp only [Nat.add_sub_cancel,pow_add] at bounds
  have q : 2^(n-5)*(32*k) ≤ 2^(n-5)*G.card := by
    convert bounds using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left q pos

theorem standard_even {n k : ℕ} (hn : 5≤n) (low : Floor n k)
    (S : Finset Plane) (gp : InGeneralPosition (S:Set Plane)) (size : 2*n ≤ S.card) (curve : ∀p∈S,p 0*p 1=1) :
    32*k ≤ (distinctFives S).card := by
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
  refine all_pairs cap hX hn (distinctFives S) (fun Y hY => (mem_powersetCard.mp (mem_filter.mp hY).1).2) ?_
  intro T ht
  obtain ⟨ts,tc,inj⟩ := MagnitudeCounting.mem_sel.mp ht
  exact low S T gp (ts.trans hXS) tc (fun p hp => curve p (hXS (ts hp))) inj

theorem quadratic_of_standard_at {n L : ℕ}
    (bound : ∀ S : Finset Plane,InGeneralPosition (S:Set Plane) → n ≤ S.card → (∀ p∈S,p 0*p 1=1) → L ≤ (distinctFives S).card) :
    QuadraticAt n L := by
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




theorem seventeen_floor : Floor 17 153 := by
  have f8 := eight_floor signed_eight
  have f9 : Floor 9 3 := next_floor (by decide : 5 ≤ 8) f8 (by
    intro m h;change 9*1 ≤ m*4 at h;omega)
  have f10 : Floor 10 6 := next_floor (by decide : 5 ≤ 9) f9 (by
    intro m h;change 10*3 ≤ m*5 at h;omega)
  have f11 : Floor 11 11 := next_floor (by decide : 5 ≤ 10) f10 (by
    intro m h;change 11*6 ≤ m*6 at h;omega)
  have f12 : Floor 12 19 := next_floor (by decide : 5 ≤ 11) f11 (by
    intro m h;change 12*11 ≤ m*7 at h;omega)
  have f13 : Floor 13 31 := next_floor (by decide : 5 ≤ 12) f12 (by
    intro m h;change 13*19 ≤ m*8 at h;omega)
  have f14 : Floor 14 49 := next_floor (by decide : 5 ≤ 13) f13 (by
    intro m h;change 14*31 ≤ m*9 at h;omega)
  have f15 : Floor 15 74 := next_floor (by decide : 5 ≤ 14) f14 (by
    intro m h;change 15*49 ≤ m*10 at h;omega)
  have f16 : Floor 16 108 := next_floor (by decide : 5 ≤ 15) f15 (by
    intro m h;change 16*74 ≤ m*11 at h;omega)
  have f17 : Floor 17 153 := next_floor (by decide : 5 ≤ 16) f16 (by
    intro m h;change 17*108 ≤ m*12 at h;omega)
  exact f17

theorem at_34_on_conic : QuadraticAt 34 4896 :=
  quadratic_of_standard_at (standard_even (by decide) seventeen_floor)

theorem at_60_direct {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    4563 ≤ (distinctFives X).card := by
  classical
  by_contra! small
  have geom := CircumradiusColour.cap gp
  have cross := Erdos827Bound.degree_six_cut_bound (F:=LinkWedges.poor4 CircumradiusColour.rad X)
    Erdos827Bound.poor4_subset (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have small' : (distinctFives X).card<4896 := by omega
  have wedge := wedge_if_few (K:=29) at_34_on_conic gp small'
  have many := cap29_sixty geom sz cross wedge
  rw [← distinctFives_eq_colours gp] at many
  omega

end GPMagnitude
