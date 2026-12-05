import SevenMixedLift
import SevenMixedInitial13

/-! Multiplicity of distinct-circumradius five-sets on a general-position hyperbola. -/
open Classical Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine
namespace SharpHyperbola.Mixed

theorem yield_of_floor {N b : ℕ} (bound : ∀d p n : ℕ,2*d+p+n=N → Floor4 ℝ d 0 p n b)
    (seven : Signed.MagnitudeBound 7) (T : Finset ℝ) (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (size : N≤T.card) :
    b≤(distinctFives (T.image point)).card := by
  obtain ⟨U,ut,uc⟩ := exists_subset_card_eq size
  have nzU : ∀t∈U,t≠0 := fun t h => nz t (ut h)
  have subset : U.image point⊆T.image point := image_subset_image ut
  have gpU : NoFourConcyclic (U.image point : Set Plane) :=
    fun Q hQ four => gp Q (Set.Subset.trans hQ (by exact_mod_cast subset)) four
  let W := ConicSigns.squares U
  let c := tag U
  let q (j : Fin 4) := (cell W c j).card
  have q1 : q 1=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun t _ => tag_ne_one U t))
  have count := sum_cell_cards W c
  change (∑i,q i)=W.card at count
  rw [Fin.sum_univ_four] at count
  have tagged := tag_size U nzU
  change W.card+q 0=U.card at tagged
  have cards (j : Fin 4) : (cell W c j).card=![q 0,0,q 2,q 3] j := by
    change q j=_
    fin_cases j <;> first | rfl | exact q1
  have low := bound (q 0) (q 2) (q 3) (by omega) (goodLabels W) W c
    (fun _ hy => labels_five hy) (geometric_cover seven nzU gpU) cards
  refine (low.trans (score_lift nzU)).trans (card_le_card ?_)
  intro Y hY
  obtain ⟨ys,hh⟩ := mem_filter.mp hY
  obtain ⟨sub,cy⟩ := mem_powersetCard.mp ys
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans subset,cy⟩,hh⟩

theorem mixed13 (seven : Signed.MagnitudeBound 7) (T : Finset ℝ) (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (size : 13≤T.card) :
    16≤(distinctFives (T.image point)).card :=
  yield_of_floor initial13 seven T nz gp size

end SharpHyperbola.Mixed
