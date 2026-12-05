import SignedDoubles

/-! Extracting eight nondegenerate magnitudes from thirteen signed parameters whenever eight distinct squares occur. -/
open Finset Erdos827 EuclideanGeometry
open ConicSigns (squares)
namespace RectangularCircumradii.Signed

theorem clean_magnitudes_of_count {k : ℕ} {T : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (sz : 2*k≤T.card+3) (mag : k≤(squares T).card) :
    ∃ W⊆squares T, W.card=k ∧ Clean W := by
  classical
  let D := doubles T
  let U := squares T
  let S := U \ D
  let d := min D.card k
  let r := k-d
  have hD : D⊆U := doubles_subset T
  have md := card_le_card hD
  have unionCard : S.card + D.card = U.card := by
    dsimp [S]
    rw [card_sdiff_of_subset hD]
    omega
  have budget : T.card≤2*D.card+S.card := signed_count T
  change k≤U.card at mag
  have dcap : d ≤ D.card := min_le_left _ _
  have ddef : d = D.card ∨ d = k := min_choice _ _
  have d8 : d≤k := min_le_right _ _
  have rs : r≤S.card := by dsimp [r];omega
  have enough : 4≤r → 2*r≤S.card+3 := by dsimp [r];omega
  have hp (s : ℝ) (hs : s∈S) : 0<s := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show s∈U from sdiff_subset hs)
    exact sq_pos_of_ne_zero (nz _ ht)
  obtain ⟨A,sa,ac,clean⟩ := clean_selection S hp rs enough
  obtain ⟨B,sb,bc⟩ := exists_subset_card_eq dcap
  have ds : Disjoint D S := disjoint_sdiff
  refine ⟨B∪A,union_subset (sb.trans hD) (sa.trans sdiff_subset),?_,
    clean_with_doubles nz gp sb (sa.trans sdiff_subset) clean⟩
  rw [card_union_of_disjoint (ds.mono sb sa),ac,bc]
  dsimp [r]
  omega

theorem rainbow_of_clean {k : ℕ} (hyp : MagnitudeBound k) {T W : Finset ℝ}
    (nz : ∀t∈T,t≠0) (sub : W⊆squares T) (size : W.card=k) (clean : Clean W) :
    ∃ Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  let x := W.orderEmbOfFin size
  have hx (i : Fin k) : x i∈W := W.orderEmbOfFin_mem size i
  have pre (i : Fin k) : ∃t∈T,t^2=x i := mem_image.mp (sub (hx i))
  choose t ht hsq using pre
  have hp (i : Fin k) : 0<x i := hsq i ▸ sq_pos_of_ne_zero (nz _ (ht i))
  have nu : Nonunit x := fun a b c d ab ac ad bc bd cd =>
    clean _ (hx a) _ (hx b) _ (hx c) _ (hx d) (x.injective.ne ab) (x.injective.ne ac)
      (x.injective.ne ad) (x.injective.ne bc) (x.injective.ne bd) (x.injective.ne cd)
  obtain ⟨f,fi,good⟩ := hyp x hp x.strictMono nu
  have ti : Function.Injective t := fun a b eq => x.injective
    ((hsq a).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (hsq b)))
  let u := t ∘ f
  have ui : Function.Injective u := ti.comp fi
  have hu (i : Fin 5) := ht (f i)
  have form : (fun i : Fin 5 => (u i)^2)=x ∘ f := funext (fun i => hsq (f i))
  refine ⟨univ.image (fun i => point (u i)), ?_, ?_,
    squared_parameters_good u (fun i => nz _ (hu i)) ui (form ▸ good)⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (hu i)
  · rw [card_image_of_injective]
    · simp
    · exact fun i j eq => ui (congrArg (fun p : Plane => p 0) eq)

theorem rainbow_of_magnitudes_and_count {k : ℕ} {T : Finset ℝ} (hyp : MagnitudeBound k)
    (nz : ∀t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (sz : 2*k≤T.card+3) (mag : k≤(squares T).card) :
    ∃ Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨W,hw,hc,clean⟩ := clean_magnitudes_of_count nz gp sz mag
  exact rainbow_of_clean hyp nz hw hc clean

theorem thirteen_if_eight {T : Finset ℝ} (hyp : MagnitudeBound 8)
    (nz : ∀t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (sz : 13≤T.card) (mag : 8≤(squares T).card) :
    ∃ Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y := by
  exact rainbow_of_magnitudes_and_count hyp nz gp (by omega) mag

end RectangularCircumradii.Signed
