import GlobalShellSums

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar AssocMarked
namespace PolygonShell
namespace Incidence
variable {α : Type*} [DecidableEq α] {X : Finset α} {E : Finset (Finset α)}

private theorem joint_size {P : Finset (Finset α)} (edges : E⊆X.powersetCard 2)
    (hp : P∈E.powersetCard 2) :
    P.biUnion id⊆X ∧ ((P.biUnion id).card=3 ∨ (P.biUnion id).card=4) := by
  classical
  obtain ⟨sub,sz⟩:=mem_powersetCard.mp hp
  obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp sz
  obtain ⟨ax,ac⟩:=mem_powersetCard.mp (edges (sub (mem_insert_self a _)))
  obtain ⟨bx,bc⟩:=mem_powersetCard.mp (edges (sub (mem_insert_of_mem (mem_singleton_self b))))
  simp only [biUnion_insert,singleton_biUnion,id_eq]
  refine ⟨union_subset ax bx,?_⟩
  have up:=card_union_le a b
  have lo:=card_le_card (s:=a) (subset_union_left (s₂:=b))
  have neq : (a∪b).card≠2 := by
    intro e
    have ea : a=a∪b := eq_of_subset_of_card_le subset_union_left (by omega)
    have eb : b=a∪b := eq_of_subset_of_card_le subset_union_right (by omega)
    exact ne (ea.trans eb.symm)
  omega

def pairUnion (E : Finset (Finset α)) (S : Finset α) :=
  ((E.powersetCard 2).filter (fun p=>p.biUnion id=S)).card

theorem partition_pairs (edges : E⊆X.powersetCard 2) :
    (∑S∈X.powersetCard 3,pairUnion E S)+(∑S∈X.powersetCard 4,pairUnion E S)=E.card.choose 2 := by
  classical
  have dist : Disjoint (X.powersetCard 3) (X.powersetCard 4) := by
    apply disjoint_left.mpr
    intro _ h k
    have :=(mem_powersetCard.mp h).2
    have :=(mem_powersetCard.mp k).2
    omega
  rw [←sum_union dist,←card_powersetCard (s:=E)]
  symm
  apply card_eq_sum_card_fiberwise
  intro P hp
  obtain ⟨sub,three|four⟩:=joint_size edges hp
  · exact mem_union_left _ (mem_powersetCard.mpr ⟨sub,three⟩)
  · exact mem_union_right _ (mem_powersetCard.mpr ⟨sub,four⟩)

theorem three_pairUnion (edges : E⊆X.powersetCard 2) (S : Finset α) (sz : S.card=3) :
    pairUnion E S=(RankThree.count E S).choose 2 := by
  classical
  unfold pairUnion RankThree.count
  rw [←card_powersetCard (s:=E.filter (·⊆S))]
  apply congrArg Finset.card
  ext P
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,psz⟩,eq⟩
    exact ⟨fun p hp=>mem_filter.mpr ⟨sub hp, fun x hx=>eq ▸ mem_biUnion.mpr ⟨p,hp,hx⟩⟩,psz⟩
  · rintro ⟨sub,psz⟩
    have hp : P∈E.powersetCard 2 := mem_powersetCard.mpr ⟨sub.trans (filter_subset ..),psz⟩
    have contained : P.biUnion id⊆S := by
      intro x hx
      obtain ⟨p,pP,px⟩:=mem_biUnion.mp hx
      exact (mem_filter.mp (sub pP)).2 px
    have szUnion:=(joint_size edges hp).2
    exact ⟨mem_powersetCard.mp hp,eq_of_subset_of_card_le contained (by omega)⟩

theorem edges_over_rank (edges : E⊆X.powersetCard 2) (r : ℕ) (hr : 2≤r) :
    (∑S∈X.powersetCard r,RankThree.count E S)=(X.card-2).choose (r-2)*E.card := by
  classical
  unfold RankThree.count
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑_e∈E,(X.card-2).choose (r-2) := by
      apply sum_congr rfl
      intro e he
      obtain ⟨sub,sz⟩:=mem_powersetCard.mp (edges he)
      rw [Finset.sum_boole,card_filter_powersetCard_subset e X r sub (by omega),sz]
      rfl
    _ = _ := by simp [Nat.mul_comm]

end Incidence
end PolygonShell
#print axioms PolygonShell.Incidence.partition_pairs
#print axioms PolygonShell.Incidence.three_pairUnion
