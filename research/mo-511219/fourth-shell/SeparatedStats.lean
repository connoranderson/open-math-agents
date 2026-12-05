import JointTriples
import MatchingSum
import ConflictGround

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell

def separated {n : ℕ} (T : Tri n) (L R : Finset (Diag n)) :=
  ∀a∈L,∀b∈R,¬Crosses (replacement T a) (replacement T b)

theorem h_bound {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : h T S≤S.card.choose 2 := by
  classical
  rw [←card_powersetCard (s:=S)]
  apply card_le_card
  intro P hp
  obtain ⟨edge,sub⟩:=mem_filter.mp hp
  exact mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (conflicts_two T edge)).2⟩

theorem h_pair {n : ℕ} (T : Tri n) (S : Finset (Diag n)) (sz : S.card=2) :
    h T S=if S∈conflictPairs T then 1 else 0 := by
  classical
  have eq : (conflictPairs T).filter (·⊆S) = ({S}:Finset _).filter (·∈conflictPairs T) := by
    ext P
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨e,sub⟩
      have size:=(mem_powersetCard.mp (conflicts_two T e)).2
      exact ⟨eq_of_subset_of_card_le sub (by omega),e⟩
    · rintro ⟨rfl,e⟩;exact ⟨e,Subset.rfl⟩
  unfold h RankThree.count
  rw [eq]
  by_cases hit : S∈conflictPairs T <;> simp [filter_singleton,hit]

theorem minimum_small {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val)
    (small : S.card≤2) : minimum T S=1+h T S := by
  have bound:=h_bound T S
  interval_cases sz : S.card
  · obtain rfl:=card_eq_zero.mp sz
    norm_num at bound
    simpa [min_empty] using (by omega : 1=1+h T ∅)
  · obtain ⟨a,rfl⟩:=card_eq_one.mp sz
    rw [min_single hn (sub (mem_singleton_self _))]
    norm_num at bound
    omega
  · obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp sz
    rw [min_pair (by omega) (sub (mem_insert_self ..)) (sub (mem_insert_of_mem (mem_singleton_self _))) ab,
      h_pair _ _ (card_pair ab)]

namespace separated
variable {n : ℕ} {T : Tri n} {L R : Finset (Diag n)} (sep : separated T L R)
include sep

theorem symm : separated T R L := fun b hb a ha c=>sep a ha b hb c.symm

theorem mono {A B : Finset (Diag n)} (a : A⊆L) (b : B⊆R) : separated T A B :=
  fun _ hx _ hy=>sep _ (a hx) _ (b hy)

theorem pure_edge {e : Finset (Diag n)} (edge : e∈conflictPairs T) (sub : e⊆L∪R) : e⊆L ∨ e⊆R := by
  classical
  obtain ⟨live,sz⟩:=mem_powersetCard.mp (conflicts_two T edge)
  obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp sz
  have ma:=mem_insert_self a {b}
  have mb : b∈({a,b}:Finset _) := mem_insert_of_mem (mem_singleton_self b)
  have c:=(pair_conflict_iff (live ma) (live mb) ab).mp edge
  rcases mem_union.mp (sub ma) with al|ar <;> rcases mem_union.mp (sub mb) with bl|br
  · exact Or.inl (insert_subset al (singleton_subset_iff.mpr bl))
  · exact False.elim (sep a al b br c)
  · exact False.elim (sep b bl a ar c.symm)
  · exact Or.inr (insert_subset ar (singleton_subset_iff.mpr br))

theorem h_add (dis : Disjoint L R) : h T (L∪R)=h T L+h T R := by
  classical
  have eq : (conflictPairs T).filter (·⊆L∪R) =
      (conflictPairs T).filter (·⊆L)∪(conflictPairs T).filter (·⊆R) := by
    ext e
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨edge,sub⟩
      exact (sep.pure_edge edge sub).imp (And.intro edge) (And.intro edge)
    · rintro (⟨edge,sub⟩|⟨edge,sub⟩)
      · exact ⟨edge,sub.trans subset_union_left⟩
      · exact ⟨edge,sub.trans subset_union_right⟩
  have dd : Disjoint ((conflictPairs T).filter (·⊆L)) ((conflictPairs T).filter (·⊆R)) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨edge,el⟩:=mem_filter.mp he
    have sz:=(mem_powersetCard.mp (conflicts_two T edge)).2
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0<e.card)
    exact disjoint_left.mp dis (el hx) ((mem_filter.mp hf).2 hx)
  simp only [h,RankThree.count,eq,card_union_of_disjoint dd]

theorem pure_triple (dis : Disjoint L R) {P : Finset (Diag n)} (sub : P⊆L∪R) (sz : P.card=3)
    (two : 2≤h T P) : P⊆L ∨ P⊆R := by
  let A:=P∩L
  let B:=P∩R
  have a : A⊆L:=inter_subset_right
  have b : B⊆R:=inter_subset_right
  have cover : A∪B=P := by
    ext x
    simp only [A,B,mem_union,mem_inter]
    exact ⟨fun h=>h.elim And.left And.left,fun h=>(mem_union.mp (sub h)).imp (And.intro h) (And.intro h)⟩
  have dd:=dis.mono a b
  have sizes:=card_union_of_disjoint dd
  rw [cover,sz] at sizes
  have hs := (sep.mono a b).h_add dd
  rw [cover] at hs
  by_cases ea : A=∅
  · exact .inr (cover ▸ (by simpa [ea] using b : A∪B⊆R))
  by_cases eb : B=∅
  · exact .inl (cover ▸ (by simpa [eb] using a : A∪B⊆L))
  have pa:=card_pos.mpr (nonempty_iff_ne_empty.mpr ea)
  have pb:=card_pos.mpr (nonempty_iff_ne_empty.mpr eb)
  have x:=h_bound T A
  have y:=h_bound T B
  have cases : (A.card=1 ∧ B.card=2) ∨ (A.card=2 ∧ B.card=1) := by omega
  rcases cases with ⟨aa,bb⟩|⟨aa,bb⟩ <;> rw [aa] at x <;> rw [bb] at y <;> norm_num at x y <;> omega

end separated
end PolygonShell
#print axioms PolygonShell.separated.h_add
#print axioms PolygonShell.separated.pure_triple
