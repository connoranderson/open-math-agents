import Erdos827Bound.TransversalMultiplicity
import Erdos827Bound.HyperbolaFifteen
import ConicTwentyOne

/-! Ninety-six rainbow five-sets on 25 points of a rectangular hyperbola. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
namespace ManyOnConic
theorem on_standard_ninetysix (S : Finset Plane) (size : 25≤S.card) (onH : ∀ p∈S,p 0*p 1=1) :
    96≤(distinctFives S).card := by
  classical
  let coord := fun (p : Plane) => p 0
  let g := fun (p : Plane) => (p 0)^2
  have he {p : Plane} (hp : p∈S) : point (p 0)=p := by
    have h := onH _ hp
    have hn : p 0≠0 := by intro zero;simp [zero] at h
    ext i
    fin_cases i
    · rfl
    · change (p 0)⁻¹=p 1
      field_simp
      linarith [mul_comm (p 0) (p 1)]
  obtain ⟨X,hXS,hX⟩ := exists_subset_card_eq size
  have cap : MagnitudeCounting.FiberCap g X := by
    intro k
    let F := X.filter (fun p => g p=k)
    by_cases h : F.Nonempty
    · obtain ⟨q,hq⟩ := h
      have bound : F⊆{q,point (-(q 0))} := by
        intro p hp
        obtain ⟨hx,eq⟩ := mem_filter.mp hp
        have hh : (p 0)^2=(q 0)^2 := eq.trans (mem_filter.mp hq).2.symm
        rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hh with h|h
        · exact mem_insert_self _ _ |> fun hm => ((he (hXS hx)).symm.trans
            ((congrArg point h).trans (he (hXS (mem_filter.mp hq).1)))) ▸ hm
        · exact Finset.mem_insert_of_mem (mem_singleton.mpr ((he (hXS hx)).symm.trans (congrArg point h)))
      exact (card_le_card bound).trans (card_le_two ..)
    · change F.card≤2
      simp [not_nonempty_iff_eq_empty.mp h]
  apply MagnitudeCounting.twentyfive_ninetysix cap hX (distinctFives S)
    (fun Y hY => (mem_powersetCard.mp (mem_filter.mp hY).1).2)
  intro Y hY
  obtain ⟨hYX,h7,hinj⟩ := MagnitudeCounting.mem_sel.mp hY
  have hYS := hYX.trans hXS
  let T := Y.image coord
  have eqY : T.image point=Y := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      exact (he (hYS hq)).symm ▸ hq
    · intro hp
      exact mem_image.mpr ⟨coord p,mem_image_of_mem _ hp,he (hYS hp)⟩
  have nz : ∀ t∈T,t≠0 := by
    intro t ht eq
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have zero : q 0=0 := eq
    simpa [zero] using onH _ (hYS hq)
  have hmany : 11 ≤ (T.image (fun t => t^2)).card := by
    change 11 ≤ ((Y.image coord).image (fun t => t^2)).card
    rw [image_image]
    change 11≤(Y.image g).card
    rw [card_image_of_injOn hinj,h7]
  have found := from_distinct_squares T nz hmany
  rw [eqY] at found
  obtain ⟨Z,hZ,hZ5,hgood⟩ := found
  exact ⟨Z,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hZ.trans hYS,hZ5⟩,hgood⟩,hZ⟩

theorem quadratic_ninetysix (S : Finset Plane) (origin w : ℂ) (b : ℝ)
    (hw : w ≠ 0) (hb : b ≠ 0) (size : 25 ≤ S.card)
    (onC : ∀ p∈S, (w*(toComplex p-origin)^2).im=b) :
    96≤(distinctFives S).card := by
  classical
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ) * w : ℂ) (by decide : 0<2)
  have hm0 : m ≠ 0 := by
    intro zero
    simp [zero,hb,hw] at hm
  let e := simMap m (-(m*origin)) hm0
  apply le_trans _ (count_preimage e ‖m‖ (sim_scale m _ hm0) S)
  apply on_standard_ninetysix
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


end ManyOnConic
