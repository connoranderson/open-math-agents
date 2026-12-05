import Erdos827Bound.Multiple
import Erdos827Bound.MagnitudeFifteen

/-! Fifteen distinct rainbow five-sets on every rectangular hyperbola containing 25 points. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
namespace ManyOnConic

private theorem five_inv (v : Fin 5 → ℝ) :
    FiveGood (fun i => (v i)⁻¹) ↔ FiveGood v := by simp [FiveGood, F_inv]

private theorem large_half {α : Type*} (S : Finset α) (P : α → Prop) (n : ℕ) (hn : 2*n-1 ≤ S.card) :
    ∃ A ⊆ S, n ≤ A.card ∧ ((∀ x ∈ A, P x) ∨ (∀ x ∈ A, ¬ P x)) := by
  classical
  have h := S.card_filter_add_card_filter_not P
  by_cases k : n ≤ (S.filter P).card
  · exact ⟨_,Finset.filter_subset _ _,k,Or.inl (fun x hx => (Finset.mem_filter.mp hx).2)⟩
  · exact ⟨S.filter (fun x => ¬ P x),Finset.filter_subset _ _,by omega,
      Or.inr (fun x hx => (Finset.mem_filter.mp hx).2)⟩

private theorem from_seven (T : Finset ℝ) (nz : ∀ t∈T, t≠0)
    (g : ℝ → ℝ) (lower : ∀ t∈T, 1≤g t) (enough : 7 ≤ (T.image g).card)
    (mode : (∀ t, g t=t^2) ∨ (∀ t, g t=(t^2)⁻¹)) :
    ∃ Y ⊆ T.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨S,sub,hcard⟩ := Finset.exists_subset_card_eq enough
  let v := S.orderEmbOfFin hcard
  have hpre (i : Fin 7) : ∃ t ∈ T, g t=v i :=
    Finset.mem_image.mp (sub (S.orderEmbOfFin_mem hcard i))
  choose t ht hv using hpre
  have htinj : Function.Injective t := by
    intro i j e
    exact v.injective ((hv i).symm.trans ((congrArg g e).trans (hv j)))
  obtain ⟨sel,hsel,good⟩ := seven_good v (fun i => (hv i) ▸ lower _ (ht i)) v.strictMono
  let u (i : Fin 5) := t (sel i)
  have hu : Function.Injective u := htinj.comp hsel.injective
  have inT (i : Fin 5) : u i∈T := ht _
  have formula : FiveGood (fun i => (u i)^2) := by
    change FiveGood (fun i => v (sel i)) at good
    rcases mode with direct | reciprocal
    · have he : (fun i => v (sel i)) = (fun i => (u i)^2) :=
        funext (fun i => (hv (sel i)).symm.trans (direct _))
      rwa [he] at good
    · have he : (fun i => v (sel i)) = (fun i => ((u i)^2)⁻¹) :=
        funext (fun i => (hv (sel i)).symm.trans (reciprocal _))
      rw [he] at good
      exact (five_inv _).mp good
  refine ⟨Finset.univ.image (fun i => point (u i)), ?_, ?_, squared_parameters_good u
    (fun i => nz _ (inT i)) hu formula⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (inT i)
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j e
      exact hu (congrArg (fun (p : Plane) => p 0) e)


theorem card_monotone {A B : Finset Plane} (h : A⊆B) : (distinctFives A).card≤(distinctFives B).card :=
  card_le_card (filter_subset_filter _ (powersetCard_mono h))

theorem on_standard_fifteen (S : Finset Plane) (size : 25≤S.card) (onH : ∀ p∈S,p 0*p 1=1) :
    15≤(distinctFives S).card := by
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
  obtain ⟨B,hB,large,side⟩ := large_half S (fun p => 1≤g p) 13 size
  obtain ⟨X,hXB,hX⟩ := exists_subset_card_eq large
  have hXS := hXB.trans hB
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
  apply MagnitudeCounting.thirteen_fifteen hX cap (distinctFives S)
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
  have hmany : 7 ≤ (T.image (fun t => t^2)).card := by
    change 7 ≤ ((Y.image coord).image (fun t => t^2)).card
    rw [image_image]
    change 7≤(Y.image g).card
    rw [card_image_of_injOn hinj,h7]
  have found : ∃ Z⊆T.image point, Z.card=5 ∧ HasDistinctCircumradii Z := by
    rcases side with h|h
    · apply from_seven T nz (fun t => t^2) _ hmany (Or.inl (fun _ => rfl))
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      exact h q (hXB (hYX hq))
    · apply from_seven T nz (fun t => (t^2)⁻¹) _ _ (Or.inr (fun _ => rfl))
      · intro t ht
        apply (one_le_inv₀ (sq_pos_of_ne_zero (nz t ht))).mpr
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
        exact le_of_not_ge (h q (hXB (hYX hq)))
      · have ee : T.image (fun t => (t^2)⁻¹)=(T.image (fun t => t^2)).image (fun x => x⁻¹) := by
          exact Finset.image_image.symm
        rwa [ee,card_image_of_injective _ inv_injective]
  rw [eqY] at found
  obtain ⟨Z,hZ,hZ5,hgood⟩ := found
  exact ⟨Z,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hZ.trans hYS,hZ5⟩,hgood⟩,hZ⟩

theorem count_preimage (e : Plane ≃ Plane) (k : ℝ)
    (scale : ∀x y,dist (e x) (e y)=k*dist x y) (S : Finset Plane) :
    (distinctFives (S.image e)).card ≤ (distinctFives S).card := by
  classical
  let f := fun Y : Finset Plane => Y.image e.symm
  have sub : (distinctFives (S.image e)).image f ⊆ distinctFives S := by
    intro Z hZ
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hZ
    obtain ⟨hy,good⟩ := mem_filter.mp hY
    obtain ⟨hys,h5⟩ := mem_powersetCard.mp hy
    have back : (f Y).image e=Y := by simp [f,image_image]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(image_subset_image_iff e.injective).mp (by simpa only [back] using hys),
      by simpa [f,card_image_of_injective _ e.symm.injective] using h5⟩,?_⟩
    exact rainbow_preimage e k scale _ (by simpa only [back] using good)
  have cnt := card_le_card sub
  rwa [card_image_of_injective _ (image_injective e.symm.injective)] at cnt

theorem quadratic_fifteen (S : Finset Plane) (origin w : ℂ) (b : ℝ)
    (hw : w ≠ 0) (hb : b ≠ 0) (size : 25 ≤ S.card)
    (onC : ∀ p∈S, (w*(toComplex p-origin)^2).im=b) :
    15≤(distinctFives S).card := by
  classical
  obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (((2:ℝ)/b:ℝ) * w : ℂ) (by decide : 0<2)
  have hm0 : m ≠ 0 := by
    intro zero
    simp [zero,hb,hw] at hm
  let e := simMap m (-(m*origin)) hm0
  apply le_trans _ (count_preimage e ‖m‖ (sim_scale m _ hm0) S)
  apply on_standard_fifteen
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
