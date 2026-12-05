import DualTree
import LocalShellStats
import LabeledPieces

/-! The native conflict graph is the line graph of the dual. Its induced number
of edges on every marked set is precisely the missing-diagonal statistic h. -/
open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts AssocFar
namespace AssocDual
attribute [-instance] PolygonShell.crossDec
variable {n : ℕ}

noncomputable def conflictGraph (T : Tri n) : SimpleGraph ↥T.val where
  Adj a b := Crosses (replacement T a.val) (replacement T b.val)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _=>by simp [Crosses]⟩

theorem cross_iff_line (T : Tri n) (a b : T.val) :
    Crosses (replacement T a.val) (replacement T b.val) ↔
    (graph T).lineGraph.Adj (edgeEquiv T a) (edgeEquiv T b) := by
  by_cases eq : a=b
  · subst b;simp [Crosses]
  · rw [←pair_conflict_iff a.prop b.prop (fun h=>eq (Subtype.ext h)),edges_meet_iff eq,
      SimpleGraph.lineGraph_adj_iff_exists,and_iff_right ((edgeEquiv T).injective.ne eq)]

noncomputable def lineIso (T : Tri n) : conflictGraph T ≃g (graph T).lineGraph where
  toEquiv := edgeEquiv T
  map_rel_iff' := (cross_iff_line T _ _).symm

noncomputable def back (T : Tri n) : (graph T).edgeSet ↪ Diag n :=
  (edgeEquiv T).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem back_mem (T : Tri n) (e : (graph T).edgeSet) : back T e∈T.val := ((edgeEquiv T).symm e).prop

theorem cross_back (T : Tri n) (a b : (graph T).edgeSet) :
    Crosses (replacement T (back T a)) (replacement T (back T b)) ↔ (graph T).lineGraph.Adj a b := by
  rw [←(edgeEquiv T).apply_symm_apply a,←(edgeEquiv T).apply_symm_apply b]
  simpa [back] using cross_iff_line T ((edgeEquiv T).symm a) ((edgeEquiv T).symm b)

theorem all_edges (T : Tri n) : (univ : Finset (graph T).edgeSet).map (back T)=T.val := by
  ext d
  constructor
  · intro h
    obtain ⟨e,_,rfl⟩:=mem_map.mp h
    exact back_mem T e
  · intro h
    exact mem_map.mpr ⟨edgeEquiv T ⟨d,h⟩,mem_univ _,by simp [back]⟩

def adjacentPair {V : Type*} (G : SimpleGraph V) (P : Finset G.edgeSet) :=
  ∃a∈P,∃b∈P,G.lineGraph.Adj a b

noncomputable def meetingPairs {V : Type*} (G : SimpleGraph V) (S : Finset G.edgeSet) : Finset (Finset G.edgeSet) :=
  (S.powersetCard 2).filter (adjacentPair G)

theorem pair_map_iff (T : Tri n) {P : Finset (graph T).edgeSet} (p2 : P.card=2) :
    P.map (back T)∈conflictPairs T ↔ adjacentPair (graph T) P := by
  classical
  obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp p2
  rw [map_insert,map_singleton,pair_conflict_iff (back_mem T a) (back_mem T b) ((back T).injective.ne ne),
    cross_back]
  simp [adjacentPair,SimpleGraph.adj_comm]

theorem conflict_family (T : Tri n) (S : Finset (graph T).edgeSet) :
    (conflictPairs T).filter (·⊆S.map (back T))=
      (meetingPairs (graph T) S).map (mapEmbedding (back T)).toEmbedding := by
  classical
  ext A
  constructor
  · intro h
    obtain ⟨pair,sub⟩:=mem_filter.mp h
    have p2 : A.card=2:=(mem_powersetCard.mp (mem_filter.mp pair).1).2
    have mem := mem_powersetCard.mpr ⟨sub,p2⟩
    rw [powersetCard_map] at mem
    obtain ⟨P,hp,rfl⟩:=mem_map.mp mem
    exact mem_map_of_mem _ (mem_filter.mpr ⟨hp,(pair_map_iff T (mem_powersetCard.mp hp).2).mp pair⟩)
  · intro h
    obtain ⟨P,hp,rfl⟩:=mem_map.mp h
    obtain ⟨mem,adj⟩:=mem_filter.mp hp
    obtain ⟨sub,size⟩:=mem_powersetCard.mp mem
    exact mem_filter.mpr ⟨(pair_map_iff T size).mpr adj,map_subset_map.mpr sub⟩

theorem h_of_edges (T : Tri n) (S : Finset (graph T).edgeSet) :
    PolygonShell.h T (S.map (back T))=(meetingPairs (graph T) S).card := by
  rw [PolygonShell.h,AssocMarked.RankThree.count,conflict_family,card_map]

#print axioms lineIso
#print axioms h_of_edges
attribute [instance] PolygonShell.crossDec
end AssocDual
