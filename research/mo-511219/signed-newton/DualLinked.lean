import DualLineGraph
import TripleSums

/-! Carry connected marked sets and the triple/four-edge population statistics
to the actual triangle dual. -/
open Classical Finset OMA.S_mo_511219 AssocCuts
namespace AssocDual
attribute [-instance] PolygonShell.crossDec
variable {n : ℕ}

def edgeLinked {V : Type*} (G : SimpleGraph V) [DecidableEq G.edgeSet] (E : Finset G.edgeSet) : Prop :=
  E.Nonempty ∧ ∀ L R : Finset G.edgeSet,L∪R=E → Disjoint L R → L.Nonempty → R.Nonempty →
    ∃x∈L,∃y∈R,G.lineGraph.Adj x y

private theorem pull_subset {α β : Type*} [DecidableEq β] (f : α ↪ β) {S : Finset α} {R : Finset β}
    (sub : R⊆S.map f) : ∃ Q : Finset α,Q.map f=R := by
  classical
  refine ⟨S.filter (fun x=>f x∈R),?_⟩
  ext y
  constructor
  · intro h;obtain ⟨x,hx,rfl⟩:=mem_map.mp h;exact (mem_filter.mp hx).2
  · intro h;obtain ⟨x,hx,rfl⟩:=mem_map.mp (sub h)
    exact mem_map_of_mem _ (mem_filter.mpr ⟨hx,h⟩)

theorem linked_of_edges (T : Tri n) (E : Finset (graph T).edgeSet) :
    AssocCuts.linked T (E.map (back T)) ↔ edgeLinked (graph T) E := by
  classical
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨map_nonempty.mp ne,?_⟩
    intro L R all dis ln rn
    have cover : L.map (back T)∪R.map (back T)=E.map (back T) := by rw [←map_union,all]
    obtain ⟨x,hx,y,hy,hit⟩:=h _ _ cover ((disjoint_map _).mpr dis) ln.map rn.map
    obtain ⟨a,ha,rfl⟩:=mem_map.mp hx
    obtain ⟨b,hb,rfl⟩:=mem_map.mp hy
    exact ⟨a,ha,b,hb,(cross_back T a b).mp hit⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne.map,?_⟩
    intro L R cover dis ln rn
    obtain ⟨A,rfl⟩:=pull_subset (back T) (show L⊆E.map (back T) by rw [←cover];exact subset_union_left)
    obtain ⟨B,rfl⟩:=pull_subset (back T) (show R⊆E.map (back T) by rw [←cover];exact subset_union_right)
    rw [←map_union] at cover
    have cov : A∪B=E:=(map_injective _ cover)
    obtain ⟨a,ha,b,hb,hit⟩:=h A B cov ((disjoint_map _).mp dis) (map_nonempty.mp ln) (map_nonempty.mp rn)
    exact ⟨_,mem_map_of_mem _ ha,_,mem_map_of_mem _ hb,(cross_back T a b).mpr hit⟩

private theorem count_via {α β : Type*} (f : α ↪ β) (S : Finset α) (k : ℕ)
    (p : Finset β→Prop) (q : Finset α→Prop) [DecidablePred p] [DecidablePred q]
    (matchPred : ∀ R,p (R.map f) ↔ q R) :
    (((S.map f).powersetCard k).filter p).card=((S.powersetCard k).filter q).card := by
  have same : ((S.map f).powersetCard k).filter p =
      ((S.powersetCard k).filter q).map (mapEmbedding f).toEmbedding := by
    ext A
    rw [powersetCard_map]
    constructor
    · intro h
      obtain ⟨m,yes⟩:=mem_filter.mp h
      obtain ⟨R,hr,rfl⟩:=mem_map.mp m
      exact mem_map_of_mem _ (mem_filter.mpr ⟨hr,(matchPred R).mp yes⟩)
    · intro h
      obtain ⟨R,hr,rfl⟩:=mem_map.mp h
      obtain ⟨m,yes⟩:=mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_map_of_mem _ m,(matchPred R).mpr yes⟩
  rw [same,card_map]

theorem tripleClass_eq (T : Tri n) (j : ℕ) : PolygonShell.tripleClass T j=
    (((univ : Finset (graph T).edgeSet).powersetCard 3).filter (fun R=>(meetingPairs (graph T) R).card=j)).card := by
  rw [PolygonShell.tripleClass,←all_edges T]
  apply count_via
  intro R;rw [h_of_edges]

theorem fourPaths_eq (T : Tri n) : PolygonShell.fourPaths T=
    (((univ : Finset (graph T).edgeSet).powersetCard 4).filter (fun R=>
      edgeLinked (graph T) R ∧ (meetingPairs (graph T) R).card=3)).card := by
  rw [PolygonShell.fourPaths,←all_edges T]
  apply count_via
  intro R;rw [h_of_edges,linked_of_edges]

theorem all_pairs (T : Tri n) : (AssocFar.conflictPairs T).card=(meetingPairs (graph T) univ).card := by
  have h:=h_of_edges T univ
  rw [all_edges,PolygonShell.h,AssocMarked.RankThree.count] at h
  have eq := filter_true_of_mem (fun P (hP : P∈AssocFar.conflictPairs T)=>(mem_powersetCard.mp (PolygonShell.conflicts_two T hP)).1)
  exact eq ▸ h

theorem edge_count (T : Tri n) : Fintype.card (graph T).edgeSet=T.val.card := by
  rw [←Fintype.card_congr (edgeEquiv T),Fintype.card_coe]

theorem face_count (hn : 3≤n) (T : Tri n) : Fintype.card (Face T)=n-2 := by
  have hc:=(SimpleGraph.isTree_iff_connected_and_card.mp (isTree hn T)).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,edge_count,AssocEnum.size_tri (by omega)] at hc
  omega

#print axioms linked_of_edges
#print axioms tripleClass_eq
#print axioms fourPaths_eq
#print axioms all_pairs
attribute [instance] PolygonShell.crossDec
end AssocDual
