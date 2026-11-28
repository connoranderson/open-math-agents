import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! Truncated mixed-radix products of modular progression-free digit sets. -/

namespace Erdos142Nroot
open Finset

/-- An exactly k-element progression-free set of zero-based integers of maximum
at most w. Its enclosing interval has length w+1. -/
def Pack (k w : ℕ) : Prop :=
  ∃ W : Finset ℕ, W.card=k ∧ (∀ x∈W, x≤w) ∧ ThreeAPFree (W : Set ℕ)

theorem Pack.roth {k w : ℕ} (h : Pack k w) : k ≤ rothNumberNat (w+1) := by
  obtain ⟨A,hc,hm,hf⟩ := h
  exact hf.le_rothNumberNat _ (fun x hx => Nat.lt_succ_of_le (hm x hx)) hc

/-- A modular digit alphabet, including the repeated-endpoint convention for
even moduli. -/
def Modular (m : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a∈A, ∀ b∈A, ∀ c∈A, (a+c) % m=(b+b) % m → a=b

theorem product_truncated {m k w u : ℕ} (hm : 0 < m) (D S : Finset ℕ)
    (hD : ∀ x∈D, x < m) (hS : S ⊆ D) (hu : ∀ x∈S, x≤u)
    (hmod : Modular m D) (hp : Pack (k+1) w) :
    Pack (k*D.card+S.card) (m*w+u) := by
  classical
  obtain ⟨W,hcard,hw,hfree⟩ := hp
  have hne : W.Nonempty := card_pos.mp (by omega)
  let top := W.max' hne
  have ht : top∈W := max'_mem W hne
  let enc (t : ℕ × ℕ) := m*t.1+t.2
  have digit {t : ℕ × ℕ} (h : t.2∈D) : enc t % m = t.2 := by
    dsimp [enc]
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hD _ h)]
  have inj {a b : ℕ×ℕ} (ha : a.2∈D) (hb : b.2∈D) (he : enc a=enc b) : a=b := by
    have e : a.2=b.2 := (digit ha).symm.trans ((congrArg (· % m) he).trans (digit hb))
    have eq : m*a.1=m*b.1 := by dsimp [enc] at he; omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm eq) e
  let P := ((W.erase top) ×ˢ D) ∪ ({top} ×ˢ S)
  have dest {a : ℕ×ℕ} (ha : a∈P) : a.1∈W ∧ a.2∈D := by
    rcases mem_union.mp ha with h|h
    · exact ⟨mem_of_mem_erase (mem_product.mp h).1,(mem_product.mp h).2⟩
    · obtain ⟨h₁,h₂⟩ := mem_product.mp h
      exact ⟨(mem_singleton.mp h₁) ▸ ht,hS h₂⟩
  have hdis : Disjoint ((W.erase top) ×ˢ D) ({top} ×ˢ S) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_erase.mp (mem_product.mp ha).1).1 (mem_singleton.mp (mem_product.mp hb).1)
  refine ⟨P.image enc,?_,?_,?_⟩
  · rw [card_image_of_injOn (fun a ha b hb h => inj (dest ha).2 (dest hb).2 h)]
    dsimp [P]
    rw [card_union_of_disjoint hdis,card_product,card_product,card_erase_of_mem ht,hcard]
    simp
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp ha with h|h
    · obtain ⟨h₁,h₂⟩ := mem_product.mp h
      have hlt : a.1<top := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase h₁)) (mem_erase.mp h₁).1
      have hh := Nat.mul_le_mul_left m (show a.1+1≤w by have := hw _ ht; omega)
      have hd := hD _ h₂
      dsimp [enc]
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    · obtain ⟨h₁,h₂⟩ := mem_product.mp h
      have htop := hw _ ht
      have le := Nat.mul_le_mul_left m htop
      have hlow := hu _ h₂
      change m*a.1+a.2 ≤ _
      rw [mem_singleton.mp h₁]
      omega
  · intro x hx y hy z hz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have em := congrArg (· % m) he
    simp only [Nat.add_mod (enc _) (enc _) m, digit (dest ha).2, digit (dest hb).2,
      digit (dest hc).2] at em
    have ab := hmod _ (dest ha).2 _ (dest hb).2 _ (dest hc).2 em
    have ce : (c.2+a.2) % m=(b.2+b.2) % m := by rwa [Nat.add_comm c.2] 
    have cb := hmod _ (dest hc).2 _ (dest hb).2 _ (dest ha).2 ce
    have left : m*(a.1+c.1)=m*(b.1+b.1) := by
      dsimp [enc] at he
      rw [Nat.mul_add,Nat.mul_add]
      omega
    have hi := hfree (dest ha).1 (dest hb).1 (dest hc).1 (Nat.eq_of_mul_eq_mul_left hm left)
    exact congrArg enc (Prod.ext hi ab)

end Erdos142Nroot

#print axioms Erdos142Nroot.product_truncated
