import CycleGeometry

/-! Reindexing equal-radius cycles by their unique opposite vertex pairs. -/

open EuclideanGeometry Erdos827 Finset
namespace CircumradiusCycles
noncomputable section

theorem outer_repr (q : Fin 4 → ℝ²) : outer q={q 0,q 1,q 2,q 3} := by
  ext x
  simp only [outer, mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem injective_of_outer_four {q : Fin 4 → ℝ²} (h : (outer q).card=4) :
    Function.Injective q := by
  apply fun i j e => Finset.injOn_of_card_image_eq (s:=univ) (f:=q) (by simpa [outer] using h)
    (by simp : i ∈ univ) (by simp : j ∈ univ) e

theorem cycleApex_geometry {X Q : Finset ℝ²} {rad : Finset ℝ² → ℝ}
    (hx : NoFourConcyclic (X : Set ℝ²))
    (hr : ∀ T ⊆ X, T.card=3 → OnCircleOfRadius T (rad T))
    {a : ℝ²} (ha : a ∈ X) (hQ : Q ∈ X.powersetCard 4)
    (hcycle : LinkWedges.cycleApex rad Q a) :
    ∃ (q : Fin 4 → ℝ²) (r : ℝ), Q=outer q ∧ q 0+q 2=q 1+q 3 ∧
      ∀ i, OnCircleOfRadius (triangle a q i) r := by
  rcases hcycle with ⟨ho,b,d,e,f,hQb,h0,h1,h2⟩
  let q : Fin 4 → ℝ² := ![b,d,e,f]
  have he : Q=outer q := hQb.trans (outer_repr q).symm
  have inj := injective_of_outer_four (he ▸ (mem_powersetCard.mp hQ).2)
  have qm (i : Fin 4) : q i ∈ Q := he ▸ mem_image_of_mem q (mem_univ i)
  have hn (i : Fin 4) : a ≠ q i := fun e => ho (e ▸ qm i)
  have hqm (i : Fin 4) : q i ∈ X := (mem_powersetCard.mp hQ).1 (qm i)
  have ne (i : Fin 4) : i ≠ i+1 := by decide +revert
  have spec (i : Fin 4) : OnCircleOfRadius (triangle a q i) (rad (triangle a q i)) := by
    apply hr
    · simp [triangle,insert_subset_iff,ha,hqm]
    · simp [triangle,hn,inj.ne (ne i)]
  have same (i : Fin 4) : rad (triangle a q i) = rad {a,b,d} := by
    fin_cases i
    · rfl
    · exact h0.symm
    · exact (h0.trans h1).symm
    · exact ((h0.trans h1).trans h2).symm
  have circles (i : Fin 4) : OnCircleOfRadius (triangle a q i) (rad {a,b,d}) := same i ▸ spec i
  exact ⟨q,_,he,parallelogram_of_circles hx ha hqm inj hn circles,circles⟩

private def ij (a b : Fin 4) : Finset (Fin 4) := {a,b}

set_option maxRecDepth 8192 in
private theorem bad_orders (f : Fin 4 → Fin 4) (h : Function.Injective f) (hn : f 0+2 ≠ f 2) :
    (ij (f 0) (f 2)=ij 0 1 ∧ ij (f 1) (f 3)=ij 2 3) ∨
    (ij (f 0) (f 2)=ij 2 3 ∧ ij (f 1) (f 3)=ij 0 1) ∨
    (ij (f 0) (f 2)=ij 0 3 ∧ ij (f 1) (f 3)=ij 1 2) ∨
    (ij (f 0) (f 2)=ij 1 2 ∧ ij (f 1) (f 3)=ij 0 3) := by
  decide +revert +kernel

set_option maxRecDepth 8192 in
private theorem same_edges (f : Fin 4 → Fin 4) (h : Function.Injective f) (ho : f 0+2=f 2)
    (i : Fin 4) : ∃ j, ij (f i) (f (i+1))=ij j (j+1) := by decide +revert +kernel

private theorem only_opposites (q : Fin 4 → ℝ²) (h : Function.Injective q) (f : Fin 4 → Fin 4)
    (hf : Function.Injective f) (hg : q 0+q 2=q 1+q 3)
    (hg' : q (f 0)+q (f 2)=q (f 1)+q (f 3)) : f 0+2=f 2 := by
  have sum {i j k l : Fin 4} (ne : i≠j) (ne' : k≠l) (e : ij i j=ij k l) :
      q i + q j = q k + q l := by
    simpa [ij,ne,ne'] using congrArg (fun s : Finset (Fin 4) => ∑ t ∈ s, q t) e
  have e02 := hf.ne (by decide : (0 : Fin 4)≠2)
  have e13 := hf.ne (by decide : (1 : Fin 4)≠3)
  have impossible {x y z w : ℝ²} (e : x+z=y+w) (g : x+y=z+w) : y=z := by
    ext i
    have he := congrArg (fun p : ℝ² => p i) e
    have hg := congrArg (fun p : ℝ² => p i) g
    change x i+z i=y i+w i at he
    change x i+y i=z i+w i at hg
    linarith
  have no1 : q 0+q 1≠q 2+q 3 := fun eq => h.ne (by decide : (1:Fin 4)≠2) (impossible hg eq)
  have no2 : q 0+q 3≠q 1+q 2 := by
    intro eq
    apply h.ne (by decide : (3:Fin 4)≠2)
    apply impossible (x:=q 0) (w:=q 1)
    · simpa only [add_comm (q 3)] using hg
    · simpa only [add_comm (q 2)] using eq
  by_contra hn
  rcases bad_orders f hf hn with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  all_goals rw [sum e02 (by decide) l,sum e13 (by decide) r] at hg'
  · exact no1 hg'
  · exact no1 hg'.symm
  · exact no2 hg'
  · exact no2 hg'.symm

theorem cycleApex_ordered {X Q : Finset ℝ²} {rad : Finset ℝ² → ℝ}
    (hx : NoFourConcyclic (X : Set ℝ²))
    (hr : ∀ T ⊆ X, T.card=3 → OnCircleOfRadius T (rad T))
    {a : ℝ²} (ha : a ∈ X) (hQ : Q ∈ X.powersetCard 4)
    (hcycle : LinkWedges.cycleApex rad Q a) (q : Fin 4 → ℝ²)
    (hQq : Q=outer q) (hdiag : q 0+q 2=q 1+q 3) :
    ∃ r : ℝ, ∀ i, OnCircleOfRadius (triangle a q i) r := by
  obtain ⟨v,r,hv,hd,hc⟩ := cycleApex_geometry hx hr ha hQ hcycle
  have hc4 := (mem_powersetCard.mp hQ).2
  have vI := injective_of_outer_four (hv ▸ hc4)
  have qI := injective_of_outer_four (hQq ▸ hc4)
  have e (i : Fin 4) : ∃ j, v j=q i := by
    have m : q i ∈ outer v := (hQq.symm.trans hv) ▸ mem_image_of_mem q (mem_univ i)
    simpa [outer] using m
  choose f hf using e
  have fI : Function.Injective f := fun i j h => qI ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  have opp := only_opposites v vI f fI hd (by simpa only [hf] using hdiag)
  refine ⟨r,fun i => ?_⟩
  obtain ⟨j,hj⟩ := same_edges f fI opp i
  have side : ({q i,q (i+1)} : Finset ℝ²)={v j,v (j+1)} := by
    simpa [ij,hf] using congrArg (Finset.image v) hj
  simpa only [triangle,side] using hc j

set_option maxRecDepth 8192 in
private theorem dihedral_patterns (f : Fin 4 → Fin 4) (inj : Function.Injective f)
    (h : f 0+2=f 2) :
    (∀ i, f i=f 0+i) ∨ (∀ i, f i=f 0-i) := by decide +revert +kernel

/-- The cyclic ordering of the vertices of a parallelogram is unique up to a
rotation or a reversal followed by a rotation. -/
theorem ordering_dihedral {q v : Fin 4 → ℝ²} (four : (outer q).card=4)
    (eq : outer q=outer v) (dq : q 0+q 2=q 1+q 3) (dv : v 0+v 2=v 1+v 3) :
    ∃ k : Fin 4, (∀ i, q i=v (k+i)) ∨ (∀ i, q i=v (k-i)) := by
  have vI := injective_of_outer_four (eq ▸ four)
  have qI := injective_of_outer_four four
  have e (i : Fin 4) : ∃ j, v j=q i := by
    have hm : q i ∈ outer v := eq ▸ mem_image_of_mem q (mem_univ i)
    simpa [outer] using hm
  choose f hf using e
  have fI : Function.Injective f := fun i j h => qI ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  have h := only_opposites v vI f fI dv (by simpa only [hf] using dq)
  refine ⟨f 0,?_⟩
  rcases dihedral_patterns f fI h with pos|neg
  · exact Or.inl fun i => (hf i).symm.trans (congrArg v (pos i))
  · exact Or.inr fun i => (hf i).symm.trans (congrArg v (neg i))

end
end CircumradiusCycles
