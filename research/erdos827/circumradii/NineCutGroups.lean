import NineCutBase

/-! Partition degree-six triples into groups with identical nine-point neighborhoods. -/

open Finset
namespace Erdos827Bound.NineCut
variable {α : Type*} [DecidableEq α] {X B T : Finset α} {F : Finset (Finset α)}

def group (X : Finset α) (F : Finset (Finset α)) (B : Finset α) :=
  (B.powersetCard 3).filter (fun T => block X F T=B)

def six (X : Finset α) (F : Finset (Finset α)) :=
  (X.powersetCard 3).filter (fun T => shadowUp F T=6)

theorem sum_groups (hf : F ⊆ X.powersetCard 4) (w : Finset α → ℕ) :
    (∑ B∈X.powersetCard 9, ∑ T∈group X F B, w T) = ∑ T∈six X F, w T := by
  have eq (B) (hB : B∈X.powersetCard 9) :
      group X F B = (six X F).filter (fun T => block X F T=B) := by
    ext T
    simp only [group,six,mem_filter,mem_powersetCard]
    obtain ⟨bx,b9⟩ := mem_powersetCard.mp hB
    constructor
    · rintro ⟨⟨sub,t3⟩,e⟩
      have h := block_card (T:=T) hf t3
      rw [e,b9] at h
      exact ⟨⟨⟨sub.trans bx,t3⟩,by omega⟩,e⟩
    · rintro ⟨⟨⟨_,t3⟩,_⟩,e⟩
      exact ⟨⟨e ▸ self_subset_block,t3⟩,e⟩
  calc
    _ = ∑ B∈X.powersetCard 9,∑ T∈(six X F).filter (fun T => block X F T=B),w T :=
      sum_congr rfl fun B h => by rw [eq B h]
    _ = _ := by
      apply sum_fiberwise_of_maps_to
      intro T ht
      obtain ⟨ht,h6⟩ := mem_filter.mp ht
      obtain ⟨tx,t3⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨block_subset tx,by rw [block_card hf t3,h6]⟩

theorem group_avoids_good (X : Finset α) :
    B.powersetCard 4 \ F ⊆ (B.powersetCard 4).filter
      (fun Q => ∀ T∈Q.powersetCard 3,T∉group X F B) := by
  intro Q hQ
  obtain ⟨qB,nq⟩ := mem_sdiff.mp hQ
  refine mem_filter.mpr ⟨qB,fun T hT ht => ?_⟩
  obtain ⟨_,be⟩ := mem_filter.mp ht
  obtain ⟨tQ,t3⟩ := mem_powersetCard.mp hT
  obtain ⟨qb,q4⟩ := mem_powersetCard.mp qB
  obtain ⟨x,hx,e⟩ := single_extension tQ (by omega)
  have xb : x∈block X F T := be ▸ qb (mem_sdiff.mp hx).1
  exact nq (e ▸ ((mem_block_of_notMem (mem_sdiff.mp hx).2).mp xb).2)

/-- An oriented cut edge is charged when its starting triple has degree six
and its two endpoint neighborhoods differ. -/
def charge (A B : Finset α) : ℕ := if A.card=9 ∧ A≠B then 1 else 0

def outgoing (X : Finset α) (F : Finset (Finset α)) (T : Finset α) : ℕ :=
  ∑ Q∈F, if T∈Q.powersetCard 3 then ∑ U∈Q.powersetCard 3, charge (block X F T) (block X F U) else 0

theorem group_cut_le (hB : B∈X.powersetCard 9) (hT : T ∈ group X F B) :
    (((B.powersetCard 3)\group X F B).filter (fun U => (T∩U).card=2)).card ≤ outgoing X F T := by
  let V := ((B.powersetCard 3)\group X F B).filter (fun U => (T∩U).card=2)
  obtain ⟨tb,be⟩ := mem_filter.mp hT
  obtain ⟨ts,t3⟩ := mem_powersetCard.mp tb
  have bb : (block X F T).card=9 := by rw [be,(mem_powersetCard.mp hB).2]
  have maps (U) (hu : U∈V) : T∪U∈F := by
    obtain ⟨hU,hi⟩ := mem_filter.mp hu
    obtain ⟨us,u3⟩ := mem_powersetCard.mp (mem_sdiff.mp hU).1
    have h := card_union_add_card_inter T U
    obtain ⟨x,hx,e⟩ := single_extension (subset_union_left (s₁:=T) (s₂:=U)) (by omega)
    have xb : x∈block X F T := be ▸ union_subset ts us (mem_sdiff.mp hx).1
    exact e ▸ ((mem_block_of_notMem (mem_sdiff.mp hx).2).mp xb).2
  change V.card ≤ _
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_le_sum
  intro Q _
  change ((V.filter (fun U => T∪U=Q)).card) ≤ if T∈Q.powersetCard 3 then _ else _
  by_cases ht : T∈Q.powersetCard 3
  · rw [if_pos ht]
    have incl : V.filter (fun U => T∪U=Q) ⊆ (Q.powersetCard 3).filter
        (fun U => (block X F T).card=9 ∧ block X F T≠block X F U) := by
      intro U mem
      obtain ⟨hu,e⟩ := mem_filter.mp mem
      obtain ⟨hB',_⟩ := mem_filter.mp hu
      obtain ⟨ub,ng⟩ := mem_sdiff.mp hB'
      have ne : block X F T ≠ block X F U := fun h =>
        ng (mem_filter.mpr ⟨ub,h.symm.trans be⟩)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨e ▸ subset_union_right,(mem_powersetCard.mp ub).2⟩,bb,ne⟩
    simpa only [card_filter,charge] using card_le_card incl
  · rw [if_neg ht]
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr fun U h => ?_
    obtain ⟨_,e⟩ := mem_filter.mp h
    exact ht (mem_powersetCard.mpr ⟨e ▸ subset_union_left,t3⟩)

theorem sum_outgoing (hf : F ⊆ X.powersetCard 4) :
    (∑ T∈six X F, outgoing X F T) ≤
      ∑ Q∈F, ∑ T∈Q.powersetCard 3, ∑ U∈Q.powersetCard 3,
        charge (block X F T) (block X F U) := by
  calc
    _ ≤ ∑ T∈X.powersetCard 3, outgoing X F T := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := by
      unfold outgoing
      rw [sum_comm]
      refine sum_congr rfl fun Q hQ => ?_
      rw [sum_ite_mem,inter_eq_right.mpr]
      exact powersetCard_mono (mem_powersetCard.mp (hf hQ)).1

end Erdos827Bound.NineCut
