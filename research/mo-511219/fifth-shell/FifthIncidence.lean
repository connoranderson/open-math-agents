import FifthLow
import ConflictTripleBounds

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts
namespace PolygonShell.Fifth

private theorem edge_degree {n : ℕ} (T : Tri n) {x : Diag n} (hx : x∈T.val) :
    ((conflictPairs T).filter (x∈·)).card≤4 := by
  let N:=T.val.filter (fun y=>Crosses (replacement T x) (replacement T y))
  have sub : (conflictPairs T).filter (x∈·)⊆N.image (fun y=>{x,y}) := by
    intro E he
    obtain ⟨edge,xe⟩:=mem_filter.mp he
    obtain ⟨inside,sz⟩:=mem_powersetCard.mp (conflicts_two T edge)
    obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp sz
    have ha:=inside (mem_insert_self a _)
    have hb:=inside (mem_insert_of_mem (mem_singleton_self b))
    have cross:=(pair_conflict_iff ha hb ab).mp edge
    rcases mem_insert.mp xe with rfl|second
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,cross⟩,rfl⟩
    · obtain rfl := mem_singleton.mp second
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,cross.symm⟩,pair_comm ..⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  convert conflict_degree T _ (exclusive T) x hx using 1
  · rfl
  · congr 1; ext y; simp only [N,mem_filter]

noncomputable def touched {n : ℕ} (T : Tri n) (S : Finset (Diag n)) :=
  ((conflictPairs T).filter (fun E=>¬Disjoint E S)).card

theorem touched_bounds {n : ℕ} (T : Tri n) {S : Finset (Diag n)} (sub : S⊆T.val) :
    h T S≤touched T S ∧ touched T S+h T S≤4*S.card := by
  let G:=conflictPairs T
  have edge {E} (e : E∈G) := (mem_powersetCard.mp (conflicts_two T e)).2
  have single (E : Finset (Diag n)) (e : E∈G) :
      (if ¬Disjoint E S then 1 else 0)+(if E⊆S then 1 else 0)=(E∩S).card := by
    have size:=edge e
    have le:=card_le_card (inter_subset_left (s₁:=E) (s₂:=S))
    by_cases full : E⊆S
    · have nz : (E∩S).Nonempty:=by rw [inter_eq_left.mpr full];exact card_pos.mp (by omega)
      rw [if_pos full,if_pos (fun d=>by rw [disjoint_iff_inter_eq_empty.mp d] at nz;exact not_nonempty_empty nz),inter_eq_left.mpr full,size]
    · have lt : (E∩S).card<E.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_left,fun eq=>full (inter_eq_left.mp eq)⟩)
      by_cases d : Disjoint E S
      · simp [full,d,disjoint_iff_inter_eq_empty.mp d]
      · have p : 0<(E∩S).card := card_pos.mpr (by
          obtain ⟨x,hx,hs⟩:=not_disjoint_iff.mp d
          exact ⟨x,mem_inter.mpr ⟨hx,hs⟩⟩)
        rw [if_pos d,if_neg full];omega
  constructor
  · apply card_le_card
    intro E he
    obtain ⟨e,inc⟩:=mem_filter.mp he
    apply mem_filter.mpr;refine ⟨e,?_⟩
    obtain ⟨x,xe⟩:=card_pos.mp (show 0<E.card by rw [edge e];decide)
    exact not_disjoint_iff.mpr ⟨x,xe,inc xe⟩
  have counts : touched T S+h T S=∑E∈G,(E∩S).card := by
    change (G.filter _).card+(G.filter _).card=_
    simp only [card_filter,←sum_add_distrib]
    exact sum_congr rfl single
  have inter_count (E : Finset (Diag n)) : (E∩S).card=∑x∈S,if x∈E then 1 else 0 := by
    rw [←card_filter]
    congr 1;ext x;simp [and_comm]
  rw [counts];simp_rw [inter_count];rw [sum_comm]
  calc
    _ ≤ ∑_x∈S,4 := by
      apply sum_le_sum
      intro x hx
      rw [←card_filter]
      exact edge_degree T (sub hx)
    _ = _ := by simp [mul_comm]

theorem mixed_point {n : ℕ} (hn : 3≤n) (T : Tri n) {S : Finset (Diag n)} (sub : S⊆T.val) (sz : S.card=3) :
    (tripleCorrection T S)*(((conflictPairs T).card:ℤ)-touched T S) ≤
      (((conflictPairs T).card:ℤ)-2)*tripleCorrection T S+7*flag (h T S=3) := by
  obtain ⟨low,high⟩:=touched_bounds T sub
  rw [sz] at high
  have j:=joint_triples hn T S sub sz
  unfold tripleRows at j
  rcases j with e|e|e|e|e
  all_goals simp only [Prod.mk.injEq] at e
  all_goals simp only [tripleCorrection,e.1,e.2.1,flag] at *
  all_goals norm_num at * <;> omega

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.mixed_point
