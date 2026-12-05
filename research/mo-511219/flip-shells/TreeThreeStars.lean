import TreeStarPairs

/-! In a tree, three pairwise touching distinct edges share one common vertex.
For degree at most three, its incident set is the whole three-edge star. -/
open Finset SimpleGraph AssocDual
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem common_three (tree : G.IsTree) {a b c : G.edgeSet}
    (ab : G.lineGraph.Adj a b) (ac : G.lineGraph.Adj a c) (bc : G.lineGraph.Adj b c) :
    ∃v : V,v∈a.val ∧ v∈b.val ∧ v∈c.val := by
  obtain ⟨_,x,xa,xb⟩:=lineGraph_adj_iff_exists.mp ab
  obtain ⟨_,y,ya,yc⟩:=lineGraph_adj_iff_exists.mp ac
  obtain ⟨_,z,zb,zc⟩:=lineGraph_adj_iff_exists.mp bc
  by_cases xy : x=y
  · exact ⟨x,xa,xb,xy ▸ yc⟩
  by_cases xz : x=z
  · exact ⟨x,xa,xb,xz ▸ zc⟩
  by_cases yz : y=z
  · exact ⟨y,ya,yz ▸ zb,yc⟩
  have e₁ := (Sym2.mem_and_mem_iff xy).mp ⟨xa,ya⟩
  have e₂ := (Sym2.mem_and_mem_iff xz).mp ⟨xb,zb⟩
  have e₃ := (Sym2.mem_and_mem_iff yz).mp ⟨yc,zc⟩
  have h₁ : G.Adj x y := G.mem_edgeSet.mp (e₁ ▸ a.prop)
  have h₂ : G.Adj x z := G.mem_edgeSet.mp (e₂ ▸ b.prop)
  have h₃ : G.Adj y z := G.mem_edgeSet.mp (e₃ ▸ c.prop)
  have bound:=tree.dist_eq_dist_add_one_of_adj x h₃
  rw [dist_eq_one_iff_adj.mpr h₁,dist_eq_one_iff_adj.mpr h₂] at bound
  omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem pairs_full {P : Finset G.edgeSet} (sz : P.card=3) :
    (meetingPairs G P).card=3 ↔ ∀a∈P,∀b∈P,a≠b → G.lineGraph.Adj a b := by
  classical
  have sub : meetingPairs G P⊆P.powersetCard 2:=filter_subset _ _
  have pcard : (P.powersetCard 2).card=3 := by rw [card_powersetCard,sz];decide
  constructor
  · intro ct a ha b hb ne
    have eq:=eq_of_subset_of_card_le sub (ct ▸ pcard.le)
    have h : {a,b}∈meetingPairs G P := by
      rw [eq]
      exact mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne⟩
    exact (adjacent_two G ..).mp (mem_filter.mp h).2
  · intro all
    have eq : meetingPairs G P=P.powersetCard 2 := by
      apply Subset.antisymm sub
      intro Q h
      refine mem_filter.mpr ⟨h,?_⟩
      obtain ⟨inc,two⟩:=mem_powersetCard.mp h
      obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp two
      exact (adjacent_two G ..).mpr (all _ (inc (by simp)) _ (inc (by simp)) ab)
    rwa [eq]

theorem triples_are_stars (tree : G.IsTree) :
    (((univ : Finset G.edgeSet).powersetCard 3).filter (fun P=>(meetingPairs G P).card=3))=stars G 3 := by
  classical
  ext P
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and,mem_stars]
  constructor
  · rintro ⟨sz,full⟩
    refine ⟨sz,?_⟩
    have pair:=(pairs_full G sz).mp full
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp sz
    obtain ⟨v,va,vb,vc⟩:=common_three G tree (pair _ (by simp) _ (by simp) ab)
      (pair _ (by simp) _ (by simp) ac) (pair _ (by simp) _ (by simp) bc)
    exact ⟨v,by simpa using And.intro va (And.intro vb vc)⟩
  · rintro ⟨sz,v,all⟩
    exact ⟨sz,(pairs_full G sz).mpr (fun a ha b hb ne=>lineGraph_adj_iff_exists.mpr ⟨ne,v,all _ ha,all _ hb⟩)⟩

/-- On a subcubic tree, the inverse of the center map sends a degree-three
vertex to its complete set of incident edges. -/
theorem branch_image (tree : G.IsTree) (cap : ∀v,G.degree v≤3) :
    (univ.filter (fun v=>G.degree v=3)).image (incident G)=
    (((univ : Finset G.edgeSet).powersetCard 3).filter (fun P=>(meetingPairs G P).card=3)) := by
  classical
  rw [triples_are_stars G tree]
  ext P
  rw [mem_stars]
  constructor
  · intro hp
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hp
    exact ⟨(incident_card G v).trans (mem_filter.mp hv).2,v,fun e he=>(mem_incident G v e).mp he⟩
  · rintro ⟨size,v,all⟩
    have sub : P⊆incident G v:=fun e he=>(mem_incident G v e).mpr (all e he)
    have eq := eq_of_subset_of_card_le sub ((incident_card G v).le.trans (size ▸ cap v))
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,eq.symm⟩
    rw [←incident_card G v,←eq,size]

theorem branch_inj : Set.InjOn (incident G) {v | G.degree v=3} := by
  intro v hv w _ eq
  by_contra ne
  have c : 1<(incident G v).card:=by rw [incident_card G v,hv];decide
  obtain ⟨a,ha,b,hb,ab⟩:=one_lt_card.mp c
  exact ab (Subtype.ext (Sym2.eq_of_ne_mem ne ((mem_incident G v _).mp ha) ((mem_incident G w _).mp (eq ▸ ha))
    ((mem_incident G v _).mp hb) ((mem_incident G w _).mp (eq ▸ hb))))

theorem three_contacts_card (tree : G.IsTree) (cap : ∀v,G.degree v≤3) :
    (((univ : Finset G.edgeSet).powersetCard 3).filter (fun P=>(meetingPairs G P).card=3)).card=branchCount G := by
  classical
  rw [triples_are_stars G tree,stars_card G (by decide)]
  change ∑v : V,(G.degree v).choose 3=(univ.filter (fun v=>G.degree v=3)).card
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro v _
  have h:=cap v
  interval_cases z:G.degree v <;> decide

#print axioms three_contacts_card
end AssocThird.Tree
