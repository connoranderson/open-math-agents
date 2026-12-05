import Erdos827Bound.ConicGrowth
import SignedTransfer
import HyperbolaPosition

/-! Integer lower bounds for rainbow fives on a nonunit magnitude set, in particular on either single signed branch. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine ConicGrowth
namespace SharpHyperbola.OneSide

def Safe (Y : Finset Plane) : Prop := ∀ k (t : Fin k → ℝ), (∀i,point (t i)∈Y) →
  StrictMono (fun i => (t i)^2) → Signed.Nonunit (fun i => (t i)^2)

theorem safe_mono {S Y : Finset Plane} (h : Safe S) (sub : Y⊆S) : Safe Y :=
  fun k t ht ord => h k t (fun i => sub (ht i)) ord

theorem safe_one_side (T : Finset ℝ) (nz : ∀ t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane))
    (side : (∀ t∈T,0≤t) ∨ (∀ t∈T,t<0)) : Safe (T.image point) := by
  intro k t ht ord a b c d ab ac ad bc bd cd eq
  have mem (i : Fin k) : t i∈T := by
    obtain ⟨r,hr,he⟩ := mem_image.mp (ht i)
    rwa [point_injective he] at hr
  have pos : 0≤t a*t b*(t c*t d) := by
    rcases side with plus|minus
    · exact mul_nonneg (mul_nonneg (plus _ (mem a)) (plus _ (mem b)))
        (mul_nonneg (plus _ (mem c)) (plus _ (mem d)))
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (minus _ (mem a)).le (minus _ (mem b)).le)
        (mul_nonneg_of_nonpos_of_nonpos (minus _ (mem c)).le (minus _ (mem d)).le)
  have sq : (t a*t b*t c*t d)^2=(1:ℝ)^2 := by simpa only [mul_pow,one_pow] using eq
  have nn : 0≤t a*t b*t c*t d := by simpa only [mul_assoc] using pos
  have one : t a*t b*t c*t d=1 := by
    simpa only [abs_of_nonneg nn,abs_one] using (sq_eq_sq_iff_abs_eq_abs _ _).mp sq
  exact ConicSigns.exclude_one nz gp (mem a) (mem b) (mem c) (mem d)
    (ord.injective.ne ab) (ord.injective.ne ac) (ord.injective.ne ad)
    (ord.injective.ne bc) (ord.injective.ne bd) (ord.injective.ne cd) one

def Floor (n b : ℕ) : Prop := ∀ (S Y : Finset Plane), Y⊆S → Y.card=n →
  (∀p∈Y,p 0*p 1=1) → Set.InjOn sqCoord (Y:Set Plane) → Safe Y →
  b≤((distinctFives S).filter (·⊆Y)).card

theorem seven_floor (h : Signed.MagnitudeBound 7) : Floor 7 1 := by
  intro S Y sub sz curve distinct safe
  obtain ⟨t,pts,nz,ord⟩ := enumerate sz curve distinct
  obtain ⟨f,fi,good⟩ := h _ (fun i => sq_pos_of_ne_zero (nz i)) ord (safe _ t pts ord)
  exact card_pos.mpr ⟨_,selected_mem sub pts nz ord fi good⟩

theorem lift_floor {n k b : ℕ} (h5 : 5≤n) (h : Floor n k)
    (round : ∀ m : ℕ, (n+1).choose n*k ≤ m*(n+1-5).choose (n-5) → b ≤ m) : Floor (n+1) b := by
  classical
  intro S Y sub sz curve distinct safe
  have grow := MagnitudeGrowth.grow (distinctFives S)
    (fun Z hz => (mem_powersetCard.mp (mem_filter.mp hz).1).2) h5 (S:=Y) (fun A ha => by
      obtain ⟨ay,ac⟩ := mem_powersetCard.mp ha
      exact h S A (ay.trans sub) ac (fun p hp => curve p (ay hp))
        (distinct.mono (coe_subset.mpr ay)) (safe_mono safe ay))
  rw [sz] at grow
  exact round _ grow

theorem floor_8 (h : Signed.MagnitudeBound 7) : Floor 8 3 :=
  lift_floor (by decide : 5≤7) (seven_floor h) (by intro m h; change 8*1 ≤ m*3 at h; omega)

theorem floor_9 (h : Signed.MagnitudeBound 7) : Floor 9 7 :=
  lift_floor (by decide : 5≤8) (floor_8 h) (by intro m h; change 9*3 ≤ m*4 at h; omega)

theorem floor_10 (h : Signed.MagnitudeBound 7) : Floor 10 14 :=
  lift_floor (by decide : 5≤9) (floor_9 h) (by intro m h; change 10*7 ≤ m*5 at h; omega)

theorem floor_11 (h : Signed.MagnitudeBound 7) : Floor 11 26 :=
  lift_floor (by decide : 5≤10) (floor_10 h) (by intro m h; change 11*14 ≤ m*6 at h; omega)

theorem floor_12 (h : Signed.MagnitudeBound 7) : Floor 12 45 :=
  lift_floor (by decide : 5≤11) (floor_11 h) (by intro m h; change 12*26 ≤ m*7 at h; omega)

theorem floor_13 (h : Signed.MagnitudeBound 7) : Floor 13 74 :=
  lift_floor (by decide : 5≤12) (floor_12 h) (by intro m h; change 13*45 ≤ m*8 at h; omega)

theorem floor_14 (h : Signed.MagnitudeBound 7) : Floor 14 116 :=
  lift_floor (by decide : 5≤13) (floor_13 h) (by intro m h; change 14*74 ≤ m*9 at h; omega)

theorem floor_15 (h : Signed.MagnitudeBound 7) : Floor 15 174 :=
  lift_floor (by decide : 5≤14) (floor_14 h) (by intro m h; change 15*116 ≤ m*10 at h; omega)

theorem floor_16 (h : Signed.MagnitudeBound 7) : Floor 16 254 :=
  lift_floor (by decide : 5≤15) (floor_15 h) (by intro m h; change 16*174 ≤ m*11 at h; omega)

theorem floor_17 (h : Signed.MagnitudeBound 7) : Floor 17 360 :=
  lift_floor (by decide : 5≤16) (floor_16 h) (by intro m h; change 17*254 ≤ m*12 at h; omega)

theorem floor_18 (h : Signed.MagnitudeBound 7) : Floor 18 499 :=
  lift_floor (by decide : 5≤17) (floor_17 h) (by intro m h; change 18*360 ≤ m*13 at h; omega)

theorem floor_19 (h : Signed.MagnitudeBound 7) : Floor 19 678 :=
  lift_floor (by decide : 5≤18) (floor_18 h) (by intro m h; change 19*499 ≤ m*14 at h; omega)

theorem floor_20 (h : Signed.MagnitudeBound 7) : Floor 20 904 :=
  lift_floor (by decide : 5≤19) (floor_19 h) (by intro m h; change 20*678 ≤ m*15 at h; omega)

theorem floor_21 (h : Signed.MagnitudeBound 7) : Floor 21 1187 :=
  lift_floor (by decide : 5≤20) (floor_20 h) (by intro m h; change 21*904 ≤ m*16 at h; omega)

theorem floor_22 (h : Signed.MagnitudeBound 7) : Floor 22 1537 :=
  lift_floor (by decide : 5≤21) (floor_21 h) (by intro m h; change 22*1187 ≤ m*17 at h; omega)

theorem floor_23 (h : Signed.MagnitudeBound 7) : Floor 23 1964 :=
  lift_floor (by decide : 5≤22) (floor_22 h) (by intro m h; change 23*1537 ≤ m*18 at h; omega)

theorem floor_24 (h : Signed.MagnitudeBound 7) : Floor 24 2481 :=
  lift_floor (by decide : 5≤23) (floor_23 h) (by intro m h; change 24*1964 ≤ m*19 at h; omega)

theorem floor_25 (h : Signed.MagnitudeBound 7) : Floor 25 3102 :=
  lift_floor (by decide : 5≤24) (floor_24 h) (by intro m h; change 25*2481 ≤ m*20 at h; omega)

theorem floor_26 (h : Signed.MagnitudeBound 7) : Floor 26 3841 :=
  lift_floor (by decide : 5≤25) (floor_25 h) (by intro m h; change 26*3102 ≤ m*21 at h; omega)

theorem floor_27 (h : Signed.MagnitudeBound 7) : Floor 27 4714 :=
  lift_floor (by decide : 5≤26) (floor_26 h) (by intro m h; change 27*3841 ≤ m*22 at h; omega)

theorem floor_28 (h : Signed.MagnitudeBound 7) : Floor 28 5739 :=
  lift_floor (by decide : 5≤27) (floor_27 h) (by intro m h; change 28*4714 ≤ m*23 at h; omega)

theorem floor_29 (h : Signed.MagnitudeBound 7) : Floor 29 6935 :=
  lift_floor (by decide : 5≤28) (floor_28 h) (by intro m h; change 29*5739 ≤ m*24 at h; omega)

theorem floor_30 (h : Signed.MagnitudeBound 7) : Floor 30 8322 :=
  lift_floor (by decide : 5≤29) (floor_29 h) (by intro m h; change 30*6935 ≤ m*25 at h; omega)

theorem floor_31 (h : Signed.MagnitudeBound 7) : Floor 31 9923 :=
  lift_floor (by decide : 5≤30) (floor_30 h) (by intro m h; change 31*8322 ≤ m*26 at h; omega)

theorem floor_32 (h : Signed.MagnitudeBound 7) : Floor 32 11761 :=
  lift_floor (by decide : 5≤31) (floor_31 h) (by intro m h; change 32*9923 ≤ m*27 at h; omega)

theorem floor_33 (h : Signed.MagnitudeBound 7) : Floor 33 13862 :=
  lift_floor (by decide : 5≤32) (floor_32 h) (by intro m h; change 33*11761 ≤ m*28 at h; omega)

theorem floor_34 (h : Signed.MagnitudeBound 7) : Floor 34 16252 :=
  lift_floor (by decide : 5≤33) (floor_33 h) (by intro m h; change 34*13862 ≤ m*29 at h; omega)

theorem on_branch_25 (h : Signed.MagnitudeBound 7) (T : Finset ℝ) (sz : 25≤T.card)
    (nz : ∀t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (side : (∀ t∈T,0≤t) ∨ (∀ t∈T,t<0)) : 3102≤(distinctFives (T.image point)).card := by
  classical
  obtain ⟨A,sub,ac⟩ := exists_subset_card_eq sz
  have sub' := image_subset_image (f:=point) sub
  have count : (A.image point).card=25 := (card_image_of_injective _ point_injective).trans ac
  have curve (p) (hp : p∈A.image point) : p 0*p 1=1 := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mul_inv_cancel₀ (nz _ (sub ht))
  have inj : Set.InjOn sqCoord (A.image point : Set Plane) := by
    intro p hp q hq eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    have ab : |a|=|b| := (sq_eq_sq_iff_abs_eq_abs _ _).mp eq
    apply congrArg point
    rcases side with plus|minus
    · simpa only [abs_of_nonneg (plus _ (sub ha)),abs_of_nonneg (plus _ (sub hb))] using ab
    · simpa only [abs_of_neg (minus _ (sub ha)),abs_of_neg (minus _ (sub hb)),neg_inj] using ab
  exact (floor_25 h _ _ sub' count curve inj (safe_mono (safe_one_side T nz gp side) sub')).trans
    (card_le_card (filter_subset _ _))

end SharpHyperbola.OneSide
