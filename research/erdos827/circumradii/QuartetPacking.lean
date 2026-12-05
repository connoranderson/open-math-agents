import QuartetNumbers
open Finset MagnitudeCounting
namespace HyperbolaQuartets
variable {α : Type*} [DecidableEq α]

/-- The four triples in each forbidden quartet are distinct across quartets. -/
theorem packing_allowance (S : Finset α) (B : Finset (Finset α))
    (incl : B ⊆ S.powersetCard 4)
    (unique : ∀ Q∈B,∀ Q'∈B,∀ U : Finset α,U.card=3 → U⊆Q → U⊆Q' → Q=Q') :
    4*B.card≤allowance S.card := by
  classical
  by_cases large : 4 ≤ S.card
  · rw [allowance,if_pos large]
    have dis : (B : Set (Finset α)).PairwiseDisjoint (fun Q=>Q.powersetCard 3) := by
      intro Q hQ Q' hQ' ne
      apply disjoint_left.mpr
      intro U h h'
      exact ne (unique Q hQ Q' hQ' U (mem_powersetCard.mp h).2
        (mem_powersetCard.mp h).1 (mem_powersetCard.mp h').1)
    have sub : (B.biUnion fun Q=>Q.powersetCard 3) ⊆ S.powersetCard 3 := by
      intro U hu
      obtain ⟨Q,hQ,h⟩:=mem_biUnion.mp hu
      exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans (mem_powersetCard.mp (incl hQ)).1,
        (mem_powersetCard.mp h).2⟩
    have bound:=card_le_card sub
    rw [card_biUnion dis,card_powersetCard] at bound
    have e : (∑Q∈B,(Q.powersetCard 3).card)=B.card*4 := by
      calc
        _ = ∑Q∈B,4 := sum_congr rfl fun Q h=>by rw [card_powersetCard,(mem_powersetCard.mp (incl h)).2];decide
        _ = _ := by simp
    omega
  · have e : B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro Q h
      obtain ⟨sub,size⟩:=mem_powersetCard.mp (incl h)
      exact large (size ▸ card_le_card sub)
    simp [e]

theorem lower_of_packing (s d r k : ℕ) (hr : r≤1) (hs : s=2*k+r)
    (good bad : ℕ) (split : good+bad=ways s d 4) (pack : 4*bad≤allowance s) :
    minimum (d+k) r≤good := by
  subst s
  have bound:=packed_count k r d hr
  omega

/-- The only quartets excluded from selections with distinct labels lie in the
singleton set S. A triple of representatives determines at most one exclusion. -/
theorem selection_lower {κ : Type*} [DecidableEq κ] (g : α → κ) (T S : Finset α)
    (cap : FiberCap g T) (sSize : S.card=2*(T.image g).card-T.card)
    (B : Finset (Finset α)) (inSel : B⊆sel g T 4) (incl : B⊆S.powersetCard 4)
    (unique : ∀ Q∈B,∀ Q'∈B,∀ U : Finset α,U.card=3 → U⊆Q → U⊆Q' → Q=Q')
    (m r : ℕ) (hr : r≤1) (size : T.card=2*m+r) :
    minimum m r ≤ (sel g T 4 \ B).card := by
  have lo : (T.image g).card≤T.card:=card_image_le
  have hi : T.card≤2*(T.image g).card:=card_le_mul_card_image _ _ (fun c _ => cap c)
  let d:=T.card-(T.image g).card
  let k:=m-d
  have dsize : d+k=m := by dsimp [d,k];omega
  have ssize : S.card=2*k+r := by dsimp [d,k];omega
  rw [←dsize]
  apply lower_of_packing S.card d r k hr ssize _ B.card
  · rw [card_sdiff_add_card_eq_card inSel,sel_card g T cap,sSize]
  · exact packing_allowance S B incl unique
#print axioms selection_lower
end HyperbolaQuartets
