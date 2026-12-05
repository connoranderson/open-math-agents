import DualLineGraph
import SubcubicCounts

/-! Counting families of tree edges that have one common endpoint. -/
open Finset SimpleGraph AssocDual
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def incident (v : V) : Finset G.edgeSet := univ.filter (fun e=>v∈e.val)

@[simp] theorem mem_incident (v : V) (e : G.edgeSet) : e∈incident G v ↔ v∈e.val := by
  simp [incident]

theorem incident_card (v : V) : (incident G v).card=G.degree v := by
  let lift : G.edgeSet ↪ Sym2 V:=Function.Embedding.subtype _
  have eq : (incident G v).map lift=G.incidenceFinset v := by
    ext e
    rw [G.mem_incidenceFinset v e]
    constructor
    · intro h;obtain ⟨f,hf,rfl⟩:=mem_map.mp h
      exact ⟨f.prop,(mem_incident G v f).mp hf⟩
    · rintro ⟨he,hv⟩
      exact mem_map.mpr ⟨⟨e,he⟩,(mem_incident G v _).mpr hv,rfl⟩
  rw [←card_map (f:=lift),eq,G.card_incidenceFinset_eq_degree]

def stars (k : ℕ) : Finset (Finset G.edgeSet) := univ.biUnion (fun v=>(incident G v).powersetCard k)

theorem mem_stars {k : ℕ} {P : Finset G.edgeSet} :
    P∈stars G k ↔ P.card=k ∧ ∃v,∀e∈P,v∈e.val := by
  simp only [stars,mem_biUnion,mem_univ,true_and,mem_powersetCard]
  constructor
  · rintro ⟨v,sub,sz⟩
    exact ⟨sz,v,fun e he=>(mem_incident G v e).mp (sub he)⟩
  · rintro ⟨sz,v,h⟩
    exact ⟨v,(fun e he=>(mem_incident G v e).mpr (h e he)),sz⟩

theorem stars_card {k : ℕ} (large : 2≤k) :
    (stars G k).card=∑v : V,(G.degree v).choose k := by
  classical
  unfold stars
  rw [card_biUnion]
  · simp only [card_powersetCard,incident_card]
  · intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro P pv pw
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp pv
    obtain ⟨sub',_⟩:=mem_powersetCard.mp pw
    obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp (show 1<P.card by omega)
    exact ab (Subtype.ext (Sym2.eq_of_ne_mem ne ((mem_incident G v a).mp (sub ha))
      ((mem_incident G w a).mp (sub' ha)) ((mem_incident G v b).mp (sub hb)) ((mem_incident G w b).mp (sub' hb))))

omit [Fintype V] [DecidableRel G.Adj] in
theorem adjacent_two (a b : G.edgeSet) : adjacentPair G {a,b} ↔ G.lineGraph.Adj a b := by
  simp [adjacentPair,SimpleGraph.adj_comm]

theorem pairs_are_stars : meetingPairs G univ=stars G 2 := by
  classical
  ext P
  rw [mem_stars]
  change P∈(univ.powersetCard 2).filter (adjacentPair G) ↔ _
  rw [mem_filter,mem_powersetCard]
  simp only [subset_univ,true_and]
  constructor
  · rintro ⟨two,adj⟩
    obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp two
    obtain ⟨_,v,va,vb⟩:=lineGraph_adj_iff_exists.mp ((adjacent_two G a b).mp adj)
    exact ⟨two,v,by simpa using And.intro va vb⟩
  · rintro ⟨two,v,h⟩
    refine ⟨two,?_⟩
    obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp two
    exact (adjacent_two G a b).mpr (lineGraph_adj_iff_exists.mpr ⟨ab,v,h _ (by simp),h _ (by simp)⟩)

theorem meetingPairs_card : (meetingPairs G univ).card=adjacentPairs G := by
  rw [pairs_are_stars,stars_card G (by decide)]
  rfl

#print axioms meetingPairs_card
end AssocThird.Tree
