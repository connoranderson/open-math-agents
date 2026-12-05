import QuartetForbidden

/-! Counting genuine plane quartets using the injective parametrization x ↦ (x,1/x). -/
open Classical Finset MagnitudeCounting RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaQuartets

noncomputable def rainbows (X : Finset Plane) : Finset (Finset Plane) :=
  (X.powersetCard 4).filter HasDistinctCircumradii

theorem rainbows_eq (T : Finset ℝ) (nz : ∀t∈T,t≠0) :
    rainbows (T.image point)=((sel square T 4)\excluded T).image (Finset.image point) := by
  classical
  ext Y
  constructor
  · intro hy
    obtain ⟨h4,good⟩:=mem_filter.mp hy
    obtain ⟨sub,size⟩:=mem_powersetCard.mp h4
    let Q:=T.filter (fun t=>point t∈Y)
    have eq : Q.image point=Y := by
      ext p
      constructor
      · rintro h
        obtain ⟨t,ht,rfl⟩:=mem_image.mp h
        exact (mem_filter.mp ht).2
      · intro h
        obtain ⟨t,ht,rfl⟩:=mem_image.mp (sub h)
        exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩,rfl⟩
    have q4 : Q.card=4 := by rw [←card_image_of_injective Q point_injective,eq,size]
    have qt : Q⊆T:=filter_subset _ _
    obtain ⟨inj,nu⟩:=(rainbow_iff q4 (fun t h=>nz t (qt h))).mp (eq ▸ good)
    have selQ:=mem_sel.mpr ⟨qt,q4,inj⟩
    exact mem_image.mpr ⟨Q,mem_sdiff.mpr ⟨selQ,fun e=>nu (mem_filter.mp e).2⟩,eq⟩
  · intro h
    obtain ⟨Q,hq,rfl⟩:=mem_image.mp h
    obtain ⟨yes,no⟩:=mem_sdiff.mp hq
    obtain ⟨sub,q4,inj⟩:=mem_sel.mp yes
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_image sub,(card_image_of_injective _ point_injective).trans q4⟩,?_⟩
    exact (rainbow_iff q4 (fun t h=>nz t (sub h))).mpr ⟨inj,fun e=>no (mem_filter.mpr ⟨yes,e⟩)⟩

theorem circle_count (T : Finset ℝ) (nz : ∀t∈T,t≠0) : (rainbows (T.image point)).card=
    ((sel square T 4)\excluded T).card := by
  rw [rainbows_eq T nz,card_image_of_injective _ (Finset.image_injective point_injective)]

theorem lower_bound (T : Finset ℝ) (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane))
    (m r : ℕ) (hr : r≤1) (size : T.card=2*m+r) :
    minimum m r ≤ (rainbows (T.image point)).card := by
  rw [circle_count T nz]
  exact selection_lower square T (singles square T) (square_cap T) (singles_card square T (square_cap T))
    (excluded T) (filter_subset ..) (excluded_singles nz gp) (excluded_packing nz gp) m r hr size

#print axioms lower_bound
end HyperbolaQuartets
