import Mathlib

namespace HuchtParity
open Finset

abbrev IndexSets := Finset ℕ × Finset ℕ

/-- Split a set into its even and odd members, dividing the even or odd
coordinate by two. The inverse reconstructs 2a and 2b+1. -/
def split : Finset ℕ ≃ IndexSets :=
  Equiv.natSumNatEquivNat.symm.finsetCongr.trans Finset.sumEquiv.toEquiv

def merge (ev od : Finset ℕ) : Finset ℕ := split.symm (ev,od)

@[simp] theorem split_merge (ev od : Finset ℕ) : split (merge ev od) = (ev,od) :=
  split.apply_symm_apply _

@[simp] theorem merge_split (s : Finset ℕ) : merge (split s).1 (split s).2 = s :=
  split.symm_apply_apply _

theorem merge_map (ev od : Finset ℕ) :
    merge ev od = (ev.disjSum od).map Equiv.natSumNatEquivNat.toEmbedding := rfl

@[simp] theorem card_merge (ev od : Finset ℕ) : (merge ev od).card = ev.card+od.card := by
  simp [merge_map]

def weight (s : Finset ℕ) := ∑ i ∈ s, i

theorem weight_merge (ev od : Finset ℕ) :
    weight (merge ev od) = 2*weight ev+2*weight od+od.card := by
  simp [weight,merge_map,Finset.sum_map,Finset.sum_disjSum,Equiv.natSumNatEquivNat_apply,
    Finset.sum_add_distrib,Finset.mul_sum,add_assoc]

/-- Rectangular arrays select one square minor when their two index sets have equal size. -/
abbrev Minor := {p : IndexSets // p.1.card=p.2.card}

/-- Frobenius arm and leg sets whose even arms pair with odd legs and whose
odd arms pair with even legs. This entails equal total cardinalities. -/
abbrev Balanced := {p : IndexSets // (split p.1).1.card=(split p.2).2.card ∧
  (split p.2).1.card=(split p.1).2.card}

theorem balanced_cards (p : Balanced) : p.val.1.card=p.val.2.card := by
  obtain ⟨⟨a,b⟩,h₁,h₂⟩ := p
  have ra := card_merge (split a).1 (split a).2
  have rb := card_merge (split b).1 (split b).2
  rw [merge_split] at ra rb
  dsimp at h₁ h₂ ⊢
  omega

def blocks : Balanced ≃ Minor × Minor where
  toFun p := (⟨((split p.val.1).1,(split p.val.2).2),p.property.1⟩,
                ⟨((split p.val.2).1,(split p.val.1).2),p.property.2⟩)
  invFun p := ⟨(merge p.1.val.1 p.2.val.2,merge p.2.val.1 p.1.val.2), by
    simp only [split_merge]
    exact ⟨p.1.property,p.2.property⟩⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by simp

/-- Frobenius diagram size from arms and legs. On minor indices this is the
total power of q in the Cauchy minor with entries q^(i+j+1). -/
def degree (p : IndexSets) := p.1.card+weight p.1+weight p.2

theorem degree_blocks (p : Balanced) :
    degree p.val = 2*(degree (blocks p).1.val+degree (blocks p).2.val) := by
  obtain ⟨⟨k,l⟩,rfl⟩ := blocks.symm.surjective p
  rw [blocks.apply_symm_apply]
  change degree (merge k.val.1 l.val.2,merge l.val.1 k.val.2) = _
  simp only [degree,card_merge,weight_merge]
  have hk := k.property
  have hl := l.property
  omega

end HuchtParity
#print axioms HuchtParity.blocks
#print axioms HuchtParity.degree_blocks
