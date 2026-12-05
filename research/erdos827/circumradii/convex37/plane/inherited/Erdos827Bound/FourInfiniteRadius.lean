import Erdos827Bound.FourWeakGeometry

/-! Equivalence with the convention assigning an infinite circumradius to a collinear triple. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
namespace ErdosFourDirections

theorem exists_circle_iff {T : Finset Plane} (sz : T.card=3) :
    (∃r,OnCircleOfRadius T r) ↔ ¬Collinear ℝ (T:Set Plane) := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp sz
  simp only [coe_insert,coe_singleton]
  constructor
  · rintro ⟨r,o,hr⟩
    have sp : Cospherical ({a,b,c}:Set Plane) := ⟨o,r,fun p hp=>hr p (by simpa using hp)⟩
    exact affineIndependent_iff_not_collinear_set.mp (sp.affineIndependent_of_ne ab ac bc)
  · intro hc
    have ind : AffineIndependent ℝ ![a,b,c] := affineIndependent_iff_not_collinear_set.mpr hc
    obtain ⟨cs,⟨_,hcs⟩,_⟩:=ind.existsUnique_dist_eq
    refine ⟨cs.radius,cs.center,fun p hp=>?_⟩
    have mem : p∈Set.range ![a,b,c] := by
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    exact hcs mem

noncomputable def extendedRadius (T : Finset Plane) : WithTop ℝ :=
  if ∃r,OnCircleOfRadius T r then (rad T:WithTop ℝ) else ⊤

theorem extendedRadius_eq_top {T : Finset Plane} (sz : T.card=3) :
    extendedRadius T=⊤ ↔ Collinear ℝ (T:Set Plane) := by
  classical
  rw [extendedRadius,exists_circle_iff sz]
  by_cases h : Collinear ℝ (T:Set Plane) <;> simp [h]

private theorem two_missing {Y T U : Finset Plane} (y4 : Y.card=4)
    (ht : T∈Y.powersetCard 3) (hu : U∈Y.powersetCard 3)
    (ct : Collinear ℝ (T:Set Plane)) (cu : Collinear ℝ (U:Set Plane))
    (notLine : ¬Collinear ℝ (Y:Set Plane)) : T=U := by
  classical
  by_contra different
  obtain ⟨ts,t3⟩:=mem_powersetCard.mp ht
  obtain ⟨us,u3⟩:=mem_powersetCard.mp hu
  have un : T∪U=Y := by
    have lo:=card_le_card (subset_union_left (s₁:=T) (s₂:=U))
    apply eq_of_subset_of_card_le (union_subset ts us)
    by_contra! small
    have t:=eq_of_subset_of_card_le (subset_union_left (s₁:=T) (s₂:=U)) (by omega)
    have u:=eq_of_subset_of_card_le (subset_union_right (s₁:=T) (s₂:=U)) (by omega)
    exact different (t.trans u.symm)
  have size:=card_union_add_card_inter T U
  rw [un,y4,t3,u3] at size
  obtain ⟨a,b,ab,pair⟩:=card_eq_two.mp (show (T∩U).card=2 by omega)
  have am : a∈T∩U := by rw [pair];simp
  have bm : b∈T∩U := by rw [pair];simp
  obtain ⟨atT,atU⟩:=mem_inter.mp am
  obtain ⟨btT,btU⟩:=mem_inter.mp bm
  have span : affineSpan ℝ (Y:Set Plane)=affineSpan ℝ (T:Set Plane) := by
    rw [←ct.affineSpan_eq_of_ne atT btT ab]
    apply le_antisymm
    · apply affineSpan_le.mpr
      intro z hz
      rw [←un] at hz
      rcases mem_union.mp hz with inT|inU
      · exact ct.mem_affineSpan_of_mem_of_ne atT btT inT ab
      · exact cu.mem_affineSpan_of_mem_of_ne atU btU inU ab
    · apply affineSpan_mono
      exact Set.insert_subset_iff.mpr ⟨ts atT,Set.singleton_subset_iff.mpr (ts btT)⟩
  apply notLine
  unfold Collinear at *
  rwa [←direction_affineSpan,span,direction_affineSpan]

theorem distinct_iff_extended {Y : Finset Plane} (y4 : Y.card=4)
    (notLine : ¬Collinear ℝ (Y:Set Plane)) :
    HasDistinctCircumradii Y ↔ Set.InjOn extendedRadius (↑(Y.powersetCard 3):Set (Finset Plane)) := by
  classical
  constructor
  · intro good T ht U hu equal
    obtain ⟨ts,t3⟩:=mem_powersetCard.mp ht
    obtain ⟨us,u3⟩:=mem_powersetCard.mp hu
    by_cases tc : ∃r,OnCircleOfRadius T r
    · obtain ⟨r,tr⟩:=tc
      have te : extendedRadius T=(r:WithTop ℝ) := by simp [extendedRadius,show ∃s,OnCircleOfRadius T s from ⟨r,tr⟩,rad_of_realized t3 tr]
      rw [te] at equal
      by_cases uc : ∃r,OnCircleOfRadius U r
      · obtain ⟨s,ur⟩:=uc
        have ue : extendedRadius U=(s:WithTop ℝ) := by simp [extendedRadius,show ∃v,OnCircleOfRadius U v from ⟨s,ur⟩,rad_of_realized u3 ur]
        rw [ue] at equal
        have rs : r=s := WithTop.coe_injective equal
        by_contra diff
        exact good T ts U us t3 u3 diff r tr (rs ▸ ur)
      · simp [extendedRadius,uc] at equal
    · have te : extendedRadius T=⊤:=by simp [extendedRadius,tc]
      have ue : extendedRadius U=⊤:=equal ▸ te
      exact two_missing y4 ht hu ((extendedRadius_eq_top t3).mp te) ((extendedRadius_eq_top u3).mp ue) notLine
  · intro unique T ts U us t3 u3 diff r tr ur
    apply diff
    apply unique (mem_powersetCard.mpr ⟨ts,t3⟩) (mem_powersetCard.mpr ⟨us,u3⟩)
    simp [extendedRadius,show ∃s,OnCircleOfRadius T s from ⟨r,tr⟩,
      show ∃s,OnCircleOfRadius U s from ⟨r,ur⟩,rad_of_realized t3 tr,rad_of_realized u3 ur]

#print axioms extendedRadius_eq_top
#print axioms distinct_iff_extended
end ErdosFourDirections
