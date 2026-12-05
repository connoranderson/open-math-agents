import CycleOrders

/-! The two diagonal pairs of equiradial triangles in a parallelogram. -/

open EuclideanGeometry Erdos827 Finset LinkWedges
namespace CircumradiusCycles

private theorem face_radius_unique {T : Finset ℝ²} (hT : T.card=3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r=s := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hT
  obtain ⟨c,hc⟩ := hr
  obtain ⟨d,hd⟩ := hs
  have xc := hc x (by simp)
  have xd := hd x (by simp)
  by_cases e : c=d
  · simpa only [e, xd] using xc.symm
  · rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) e hxy xc
      (hc y (by simp)) (hc z (by simp)) xd (hd y (by simp)) (hd z (by simp))
      with h|h
    · exact (hxz h.symm).elim
    · exact (hyz h.symm).elim

theorem two_bad_pairs_of_parallelogram {X Q : Finset ℝ²} {rad : Finset ℝ² → ℝ}
    (hr : ∀ T ⊆ X, T.card=3 → OnCircleOfRadius T (rad T))
    (hQ : Q ∈ X.powersetCard 4) (q : Fin 4 → ℝ²) (hq : Q=outer q)
    (hd : q 0+q 2=q 1+q 3) :
    2 ≤ ((samePairs rad X 4).filter (fun p => support p=Q)).card := by
  classical
  have four := (mem_powersetCard.mp hQ).2
  have inj := injective_of_outer_four (hq ▸ four)
  have qm (i : Fin 4) : q i ∈ Q := hq ▸ mem_image_of_mem q (mem_univ i)
  let T (i : Fin 4) := Q.erase (q i)
  have sub (i : Fin 4) : T i ⊆ X := (erase_subset _ _).trans (mem_powersetCard.mp hQ).1
  have card (i : Fin 4) : (T i).card=3 := by simp [T,card_erase_of_mem (qm i),four]
  have t_inj : Function.Injective T := by
    intro i j e
    by_contra h
    have h1 : q i ∈ T j := mem_erase.mpr ⟨inj.ne h,qm i⟩
    rw [←e] at h1
    exact (mem_erase.mp h1).1 rfl
  let s := q 0+q 2
  have symm_q (i : Fin 4) : s-q i = q (i+2) := by
    apply sub_eq_iff_eq_add.mpr
    fin_cases i
    · exact add_comm _ _
    · exact hd.trans (add_comm _ _)
    · rfl
    · exact hd
  have opp (i : Fin 4) : i ≠ i+2 := by decide +revert
  have antip (i : Fin 4) : i+2+2=i := by decide +revert
  have colors (i : Fin 4) : rad (T i)=rad (T (i+2)) := by
    obtain ⟨c,hc⟩ := hr (T i) (sub i) (card i)
    apply face_radius_unique (card (i+2)) _ (hr _ (sub _) (card _))
    refine ⟨s-c,fun x hx => ?_⟩
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    rw [hq] at hm
    obtain ⟨j,-,rfl⟩ := mem_image.mp hm
    have ne : q (j+2)≠q i := by
      intro e
      have congr := congrArg (fun k : Fin 4 => k+2) (inj e)
      exact hn (congrArg q ((antip j).symm.trans congr))
    have hdist := hc (q (j+2)) (mem_erase.mpr ⟨ne,qm _⟩)
    rw [dist_eq_norm] at hdist ⊢
    rw [← symm_q] at hdist
    rw [show q j-(s-c) = -(s-q j-c) by abel, norm_neg, hdist]
  let p (i : Fin 4) : Finset (Finset ℝ²) := {T i,T (i+2)}
  have su (i : Fin 4) : support (p i)=Q := by
    ext x
    simp only [support,p,biUnion_insert,singleton_biUnion,id_eq,mem_union,T,mem_erase]
    have hne := inj.ne (opp i)
    by_cases he : x=q i
    · simp [he,hne]
    · simp [he]
  have member (i : Fin 4) : p i ∈ (samePairs rad X 4).filter (fun u => support u=Q) := by
    apply mem_filter.mpr
    refine ⟨mem_samePairs.mpr ⟨?_,card_pair (t_inj.ne (opp i)),?_,by rw [su,four]⟩,su i⟩
    · intro U hU
      rcases mem_insert.mp hU with e|e
      · exact e ▸ ⟨sub i,card i⟩
      · exact (mem_singleton.mp e) ▸ ⟨sub _,card _⟩
    · intro U hU V hV
      have col {Z : Finset ℝ²} (h : Z ∈ p i) : rad Z=rad (T i) := by
        rcases mem_insert.mp h with e|e
        · rw [e]
        · rw [mem_singleton.mp e, ←colors i]
      exact (col hU).trans (col hV).symm
  apply one_lt_card.mpr
  refine ⟨p 0,member 0,p 1,member 1,?_⟩
  intro e
  have h : T 0 ∈ p 1 := e ▸ mem_insert_self _ _
  rcases mem_insert.mp h with k|k
  · exact (by decide : (0:Fin 4)≠1) (t_inj k)
  · exact (by decide : (0:Fin 4)≠1+2) (t_inj (mem_singleton.mp k))

theorem cycleApex_two_bad_pairs {X Q : Finset ℝ²} {rad : Finset ℝ² → ℝ}
    (hx : NoFourConcyclic (X : Set ℝ²))
    (hr : ∀ T ⊆ X, T.card=3 → OnCircleOfRadius T (rad T))
    {a : ℝ²} (ha : a ∈ X) (hQ : Q ∈ X.powersetCard 4)
    (hcycle : cycleApex rad Q a) :
    2 ≤ ((samePairs rad X 4).filter (fun p => support p=Q)).card := by
  obtain ⟨q,_,hq,hd,_⟩ := cycleApex_geometry hx hr ha hQ hcycle
  exact two_bad_pairs_of_parallelogram hr hQ q hq hd

end CircumradiusCycles
