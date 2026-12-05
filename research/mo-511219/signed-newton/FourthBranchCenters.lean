import FourthDualClass
import ModelStats

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocCuts AssocThird.Tree
namespace AssocDual

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def centers (S : Finset G.edgeSet) : Finset V :=
  univ.filter (fun v => G.degree v = 3 ∧ incident G v ⊆ S)

noncomputable def selectedStars (S : Finset G.edgeSet) : Finset (Finset G.edgeSet) :=
  (S.powersetCard 3).filter (fun R => (meetingPairs G R).card = 3)

theorem centers_card (tree : G.IsTree) (cap : ∀v, G.degree v ≤ 3) (S : Finset G.edgeSet) :
    (centers G S).card = (selectedStars G S).card := by
  classical
  have eq : (centers G S).image (incident G) = selectedStars G S := by
    ext R
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨dg,sub⟩ := (mem_filter.mp hv).2
      have global : incident G v ∈ (univ.filter (fun z => G.degree z = 3)).image (incident G) :=
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,dg⟩)
      rw [branch_image G tree cap] at global
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,(incident_card G v).trans dg⟩,(mem_filter.mp global).2⟩
    · intro h
      obtain ⟨m,ct⟩ := mem_filter.mp h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
      have global : R ∈ ((univ : Finset G.edgeSet).powersetCard 3).filter
          (fun P => (meetingPairs G P).card = 3) := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,ct⟩
      rw [← branch_image G tree cap] at global
      obtain ⟨v,hv,rfl⟩ := mem_image.mp global
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,sub⟩,rfl⟩
  rw [← eq, card_image_of_injOn]
  intro a ha b hb same
  exact branch_inj G (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 same

noncomputable def nativeStars {n : ℕ} (T : Tri n) (S : Finset (Diag n)) :=
  (S.powersetCard 3).filter (fun R => PolygonShell.h T R = 3)

theorem native_stars_local {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (S : Finset (Diag n))
    (sub : S ⊆ T.val) (conn : AssocCuts.linked T S) :
    PolygonShell.h T S = S.card - 1 + (nativeStars T S).card := by
  classical
  obtain ⟨m,U,f,dim,labels,model⟩ := AssocCuts.connected_model n hn T S sub conn
  have pos := card_pos.mpr conn.1
  have incidence := (incidence_budget (by omega : 4 ≤ m) U).1
  have total : PolygonShell.h U U.val = (AssocFar.conflictPairs U).card := by
    unfold PolygonShell.h AssocMarked.RankThree.count
    rw [filter_true_of_mem (fun P (hp : P ∈ AssocFar.conflictPairs U) => (mem_powersetCard.mp (PolygonShell.conflicts_two U hp)).1)]
  have matchCard : (nativeStars T S).card = PolygonShell.tripleClass U 3 := by
    rw [← labels]
    simp only [nativeStars, PolygonShell.tripleClass, powersetCard_map, filter_map, card_map]
    apply congrArg Finset.card
    apply filter_congr
    intro R hr
    change (PolygonShell.h T (R.map f) = 3) ↔ _
    rw [model.h_eq (mem_powersetCard.mp hr).1]
  rw [matchCard, ← labels, card_map, model.h_eq (Subset.rfl), total, incidence]

theorem contacts_centers {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (S : Finset (graph T).edgeSet)
    (conn : edgeLinked (graph T) S) : (meetingPairs (graph T) S).card =
    S.card - 1 + (centers (graph T) S).card := by
  classical
  have sub : S.map (back T) ⊆ T.val := fun x hx => by
    obtain ⟨e,_,rfl⟩ := mem_map.mp hx
    exact back_mem T e
  have result := native_stars_local hn T _ sub ((linked_of_edges T S).mpr conn)
  rw [h_of_edges, card_map] at result
  rw [centers_card _ (isTree hn T) (subcubic T)]
  convert result using 2
  simp only [selectedStars,nativeStars,powersetCard_map,filter_map,card_map]
  apply congrArg Finset.card
  apply filter_congr
  intro R _
  change _ ↔ PolygonShell.h T (R.map (back T)) = 3
  rw [h_of_edges]

end AssocDual

#print axioms AssocDual.contacts_centers
