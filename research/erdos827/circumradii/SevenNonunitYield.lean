import SevenOneSideYield

/-! Magnitude fibers of size two still give 1904 rainbow fives when the ambient square set is nonunit. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine ConicGrowth
namespace SharpHyperbola.OneSide

theorem nonunit_25 (h : Signed.MagnitudeBound 7) (S : Finset Plane)
    (size : 25≤S.card) (curve : ∀ p∈S,p 0*p 1=1) (safe : Safe S) :
    1904≤(distinctFives S).card := by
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
  change 16*(45+74)≤(distinctFives S).card
  apply MagnitudeGrowth.twentyfive_floor (k:=26) cap hX (distinctFives S)
    (fun Z hZ => (mem_powersetCard.mp (mem_filter.mp hZ).1).2) _ (by intro m h; omega) (by intro m h; omega)
  intro Y hY
  obtain ⟨ys,card,inj⟩ := MagnitudeCounting.mem_sel.mp hY
  exact floor_11 h S Y (ys.trans hXS) card (fun p hp => curve p (hXS (ys hp))) inj (safe_mono safe (ys.trans hXS))


end SharpHyperbola.OneSide
