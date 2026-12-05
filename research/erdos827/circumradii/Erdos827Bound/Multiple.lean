import FiftyNineFull
import Erdos827Bound.Quantitative
import Erdos827Bound.WedgeQuantitative

/-! Quantitative circumradius bounds obtained by deleting one point from each rainbow five-set. -/

open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosFiftyNine

/-- The five-point subsets of X on which the ten circumradii are distinct. -/
noncomputable def distinctFives (X : Finset Plane) := (X.powersetCard 5).filter HasDistinctCircumradii

theorem distinctFives_eq_colours {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane)) :
    distinctFives X=Erdos827Bound.rainbowFives rad X := by
  ext Y
  simp only [distinctFives,Erdos827Bound.rainbowFives,mem_filter]
  apply and_congr_right
  intro hY
  have sub := (mem_powersetCard.mp hY).1
  constructor
  · intro good T ht U hu ht3 hu3 eq
    by_contra ne
    exact good T ht U hu ht3 hu3 ne (rad T) (on_rad gp (ht.trans sub) ht3)
      (eq ▸ on_rad gp (hu.trans sub) hu3)
  · intro good T ht U hu ht3 hu3 ne r tc uc
    exact ne (good T ht U hu ht3 hu3 ((rad_agrees gp (ht.trans sub) ht3 tc).trans
      (rad_agrees gp (hu.trans sub) hu3 uc).symm))

/-- Preserve any fixed quartet while deleting at most one point of each rainbow five-set.
The set left over contains no rainbow five-set, so it contributes at most twenty apices. -/
theorem apex_count_with_rainbows {X Q : Finset Plane} (gp : InGeneralPosition (X : Set Plane))
    (hQ : Q∈X.powersetCard 4) :
    (X.filter (cycleApex rad Q)).card ≤ 20+(distinctFives X).card := by
  classical
  let R := distinctFives X
  have extra (Y : Finset Plane) (hy : Y∈R) : (Y\Q).Nonempty := by
    have h5 := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    have h4 := (mem_powersetCard.mp hQ).2
    by_contra! h
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    have le := card_le_card h
    omega
  let pick (Y : Finset Plane) := if hy : Y∈R then (extra Y hy).choose else 0
  have prop {Y : Finset Plane} (hy : Y∈R) : pick Y∈Y\Q := by
    simpa only [pick,dif_pos hy] using (extra Y hy).choose_spec
  let D := R.image pick
  let Z := X\D
  have hzx : Z⊆X := sdiff_subset
  have hqz : Q⊆Z := by
    intro q hq
    refine mem_sdiff.mpr ⟨(mem_powersetCard.mp hQ).1 hq,?_⟩
    intro hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    exact (mem_sdiff.mp (prop hy)).2 hq
  have bad : ¬ ∃ Y ⊆ Z,Y.card=5 ∧ HasDistinctCircumradii Y := by
    rintro ⟨Y,hy,h5,g⟩
    have hr : Y∈R := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hy.trans hzx,h5⟩,g⟩
    have incl := hy (mem_sdiff.mp (prop hr)).1
    exact (mem_sdiff.mp incl).2 (mem_image_of_mem pick hr)
  have sub : (Z : Set Plane) ⊆ (X : Set Plane) := Finset.coe_subset.mpr hzx
  have gz : InGeneralPosition (Z : Set Plane) :=
    ⟨Set.Triplewise.mono sub gp.1,fun T ht h4 => gp.2 T (ht.trans sub) h4⟩
  have bounded := CircumradiusCycles.cycleApex_count gz (rad:=rad)
    (fun _ h h3 => on_rad gz h h3) (mem_powersetCard.mpr ⟨hqz,(mem_powersetCard.mp hQ).2⟩) bad
  have inc : X.filter (cycleApex rad Q) ⊆ (Z.filter (cycleApex rad Q)) ∪ D := by
    intro a ha
    obtain ⟨ax,cy⟩ := mem_filter.mp ha
    by_cases hd : a∈D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ax,hd⟩,cy⟩)
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add bounded card_image_le))

private theorem geometric_wedge_with_rainbows {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane))
    (k : ℕ) (hk : (distinctFives X).card≤k) :
    20*(samePairs rad X 4).card ≤ 5*(covered rad X).card+
      (10*(20+k)+12)*((samePairs rad X 4).card-(poor4 rad X).card)+15*(X.powersetCard 3).card := by
  have geom := CircumradiusColour.cap gp
  have hr : ∀ T⊆X, T.card=3 → OnCircleOfRadius T (rad T) := fun _ ht h3 => on_rad gp ht h3
  exact aggregate_wedge_bound_cap _ geom
    (fun Q hQ => quartet_local rad Q (mem_powersetCard.mp hQ).2)
    (fun _ hY => quintet_local (mem_powersetCard.mp hY).2
      (Erdos827Bound.pairCap_restrict geom (mem_powersetCard.mp hY).1))
    (fun _ hQ => (apex_count_with_rainbows gp hQ).trans (Nat.add_le_add_left hk 20))
    (fun _ hQ _ ha cy => CircumradiusCycles.cycleApex_two_bad_pairs gp.2 hr ha hQ cy)

/-- Fifty-nine points in general position contain at least two different rainbow five-sets. -/
theorem at_least_two_rainbows {X : Finset Plane} (size : X.card=59)
    (gp : InGeneralPosition (X : Set Plane)) : 2 ≤ (distinctFives X).card := by
  by_contra! h
  have w := geometric_wedge_with_rainbows gp 1 (by omega)
  have geom := CircumradiusColour.cap gp
  have crossing := Erdos827Bound.degree_six_cut_bound (F:=poor4 rad X) Erdos827Bound.poor4_subset
    (fun _ hB => Erdos827Bound.nine_good_quartets_global geom hB)
    (fun _ hB _ hA hg => JohnsonNine.expansion hB hA hg)
  have sh := Erdos827Bound.shadow59_strengthened size Erdos827Bound.poor4_subset crossing
  have cover := Erdos827Bound.count_bad_fives rad X
  have ed := Erdos827Bound.edge_sharp59 geom size
  have fa := Erdos827Bound.fan_sharp59 geom size
  have hD : (poor4 rad X).card ≤ (samePairs rad X 4).card := card_image_le
  have h3 : (X.powersetCard 3).card=32509 := by rw [card_powersetCard,size];rfl
  have h5 : (X.powersetCard 5).card=5006386 := by rw [card_powersetCard,size];rfl
  rw [h3] at sh w
  rw [h5,← distinctFives_eq_colours gp] at cover
  omega

/-- Sixty points in general position contain at least three different rainbow five-sets. -/
theorem at_least_three_rainbows {X : Finset Plane} (size : X.card=60)
    (gp : InGeneralPosition (X : Set Plane)) : 3 ≤ (distinctFives X).card := by
  by_contra! h
  have w := geometric_wedge_with_rainbows gp 2 (by omega)
  have geom := CircumradiusColour.cap gp
  have sh := Erdos827Bound.shadow60 size (Erdos827Bound.poor4_subset (c:=rad))
  have cover := Erdos827Bound.count_bad_fives rad X
  have ed := Erdos827Bound.edge_pairs60 geom size
  have fa := Erdos827Bound.common_vertex_budget60 geom size
  have hD : (poor4 rad X).card ≤ (samePairs rad X 4).card := card_image_le
  have h3 : (X.powersetCard 3).card=34220 := by rw [card_powersetCard,size];rfl
  have h5 : (X.powersetCard 5).card=5461512 := by rw [card_powersetCard,size];rfl
  rw [h3] at sh w
  rw [h5,← distinctFives_eq_colours gp] at cover
  omega

end ErdosFiftyNine
