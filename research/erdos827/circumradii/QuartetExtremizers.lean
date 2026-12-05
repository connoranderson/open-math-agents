import QuartetCount

/-! Explicit extremizers: paired parameters ±2,…,±(m+1), followed by an
optional singleton m+2 on the positive branch. -/
open Classical Finset MagnitudeCounting RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaQuartets

noncomputable def positives (n : ℕ) : Finset ℝ := (range n).image (fun i : ℕ=>(i:ℝ)+2)
noncomputable def extreme (m r : ℕ) : Finset ℝ := positives (m+r) ∪ (positives m).image Neg.neg

private theorem positive_size (n : ℕ) : (positives n).card=n := by
  rw [positives,card_image_of_injective _ (by intro i j h; exact_mod_cast add_right_cancel h),card_range]

private theorem large {n : ℕ} {x : ℝ} (h : x∈positives n) : 1<x := by
  obtain ⟨i,_,rfl⟩:=mem_image.mp h
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem extreme_size (m r : ℕ) : (extreme m r).card=2*m+r := by
  classical
  have dis : Disjoint (positives (m+r)) ((positives m).image Neg.neg) := by
    apply disjoint_left.mpr
    rintro x h h'
    obtain ⟨z,hz,rfl⟩:=mem_image.mp h'
    linarith [large h,large hz]
  rw [extreme,card_union_of_disjoint dis,card_image_of_injective _ neg_injective,positive_size,positive_size]
  omega

theorem extreme_magnitudes (m r : ℕ) : ((extreme m r).image square).card=m+r := by
  classical
  have eq : (extreme m r).image square=(positives (m+r)).image square := by
    ext u
    constructor
    · intro h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      rcases mem_union.mp hx with p|n
      · exact mem_image_of_mem _ p
      · obtain ⟨z,hz,rfl⟩:=mem_image.mp n
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
        have h : i∈range (m+r):=mem_range.mpr (by have:=mem_range.mp hi;omega)
        exact mem_image.mpr ⟨(i:ℝ)+2,mem_image_of_mem _ h,by unfold square;ring⟩
    · exact fun h=>image_subset_image (subset_union_left (s₁:=positives (m+r)) (s₂:=(positives m).image Neg.neg)) h
  rw [eq,card_image_of_injOn,positive_size]
  intro x hx y hy same
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp same).resolve_right (by linarith [large hx,large hy])

theorem extreme_large {m r : ℕ} {x : ℝ} (h : x∈extreme m r) : 1 < |x| := by
  rcases mem_union.mp h with h|h
  · have p:=large h; rwa [abs_of_pos (by linarith : 0<x)]
  · obtain ⟨z,hz,rfl⟩:=mem_image.mp h
    have p:=large hz
    simpa [abs_of_pos (by linarith : 0<z)] using p

theorem extreme_general (m r : ℕ) : InGeneralPosition ((extreme m r).image point : Set Plane) := by
  have sub : ((extreme m r).image point : Set Plane)⊆point '' {t : ℝ | 1 < |t|} := by
    intro p hp;obtain ⟨t,ht,rfl⟩:=mem_image.mp hp
    exact ⟨t,extreme_large ht,rfl⟩
  exact ⟨big_hyperbola_general.1.mono sub,fun Q h=>big_hyperbola_general.2 Q (h.trans sub)⟩

theorem extreme_nz {m r : ℕ} {x : ℝ} (h : x∈extreme m r) : x≠0 := by
  rintro rfl;have:=extreme_large h;norm_num at this

theorem extreme_count (m r : ℕ) (hr : r≤1) :
    (rainbows ((extreme m r).image point)).card=minimum m r := by
  have empty : excluded (extreme m r)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro Q h
    obtain ⟨yes,unit⟩:=mem_filter.mp h
    obtain ⟨sub,size,_⟩:=mem_sel.mp yes
    have p (x) (hx : x∈Q) : 1<square x:=(one_lt_sq_iff_one_lt_abs x).mpr (extreme_large (sub hx))
    have non : Q.Nonempty:=card_pos.mp (by omega)
    have lt : 1<weight Q := by
      simpa [weight] using prod_lt_prod_of_nonempty (f:=fun _ : ℝ=>(1:ℝ)) (g:=square)
        (fun _ _=>one_pos) p non
    exact lt.ne' unit
  rw [circle_count _ (fun _=>extreme_nz),empty,sdiff_empty,sel_card square _ (square_cap _),
    extreme_size,extreme_magnitudes,show 2*(m+r)-(2*m+r)=r by omega,show 2*m+r-(m+r)=m by omega,attainment m r hr]

theorem minimum_normalized (m r : ℕ) (hr : r≤1) :
    IsLeast {k : ℕ | ∃ T : Finset ℝ,T.card=2*m+r ∧ (∀t∈T,t≠0) ∧
        InGeneralPosition (T.image point : Set Plane) ∧ (rainbows (T.image point)).card=k}
      (minimum m r) := by
  refine ⟨⟨extreme m r,extreme_size m r,fun _=>extreme_nz,extreme_general m r,extreme_count m r hr⟩,?_⟩
  rintro _ ⟨T,sz,nz,gp,rfl⟩
  exact lower_bound T nz gp.2 m r hr sz

#print axioms minimum_normalized
end HyperbolaQuartets
