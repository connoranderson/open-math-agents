import CyclicCore
import CyclicCheck
import Interval
import Transfer

namespace Erdos142Cyclic
open Finset

/-- The largest 7-term-progression-free subset of the cyclic group of
order 49 has 36 points. The second clause gives an explicit maximizing set. -/
theorem cyclic49 : (∀ S : Finset (ZMod 49), safe 7 S → S.card≤36) ∧
    digits49.card=36 ∧ safe 7 digits49 :=
  ⟨card49_of_check normalized_impossible,digits49_spec⟩

def digitPrefix (q t : ℕ) := (Icc 1 (49*q+t)).filter fun x => ((x-1:ℕ):ZMod 49)∈digits49

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma prefix_size :
    ∀ q : Fin 6, ∀ t : Fin 7, (digitPrefix q.val t.val).card=36*q.val+t.val := by decide

/-- For the first six full 49-blocks and the first six residue positions
of a final block the cyclic safe-support ceiling is attained. -/
theorem sharp_prefix {q t : ℕ} (hq : q<6) (ht : t<7) :
    (∀ (S : Finset (ZMod 49)) (A : Finset ℕ), safe 7 S → A⊆Icc 1 (49*q+t) →
      (∀ x∈A, ((x-1:ℕ):ZMod 49)∈S) → A.card≤36*q+t) ∧
    (digitPrefix q t).card=36*q+t ∧ ((digitPrefix q t : Finset ℕ):Set ℕ).IsAPOfLengthFree 7 ∧
    (∀ x∈digitPrefix q t, ((x-1:ℕ):ZMod 49)∈digits49) := by
  have hp : ∀ x∈digitPrefix q t, ((x-1:ℕ):ZMod 49)∈digits49 := fun x hx => (mem_filter.mp hx).2
  refine ⟨?_,prefix_size ⟨q,hq⟩ ⟨t,ht⟩,?_,hp⟩
  · intro S A hS hA hs
    have hb := interval_support_bound q t S A hA hs
    have hcard := cyclic49.1 S hS
    have hm := Nat.mul_le_mul_left q hcard
    simpa only [Nat.mul_comm q 36] using hb.trans (Nat.add_le_add_right hm t)
  · apply short_interval_free (m:=49) (by decide) (by omega) digits49 cyclic49.2.2 _ (filter_subset _ _) hp

/-- Every 111-point witness in [1,149], or 112-point witness in [1,150],
has a seven-term nonconstant modular progression in its residue support
modulo 49. The integer points need not form a progression. -/
theorem forced_cyclic_pattern {N : ℕ} (hn : N=149 ∨ N=150) (A : Finset ℕ)
    (ha : A⊆Icc 1 N) (hc : N-38≤A.card) :
    ∃ a d : ZMod 49, d≠0 ∧ ∀ i : Fin 7, ∃ x∈A,
      ((x-1:ℕ):ZMod 49) = a+(i.val:ZMod 49)*d := by
  let S := A.image fun x => ((x-1:ℕ):ZMod 49)
  have hS : ¬ safe 7 S := by
    intro h
    have hh : ∀ x∈A, ((x-1:ℕ):ZMod 49)∈S := fun _ hx => mem_image_of_mem _ hx
    rcases hn with rfl | rfl
    · have := (sharp_prefix (q:=3) (t:=2) (by decide) (by decide)).1 S A h ha hh
      omega
    · have := (sharp_prefix (q:=3) (t:=3) (by decide) (by decide)).1 S A h ha hh
      omega
  unfold safe at hS
  push Not at hS
  obtain ⟨a,d,hd,h⟩ := hS
  exact ⟨a,d,hd, fun i => mem_image.mp (h i)⟩

end Erdos142Cyclic

#print axioms Erdos142Cyclic.cyclic49
#print axioms Erdos142Cyclic.sharp_prefix
#print axioms Erdos142Cyclic.forced_cyclic_pattern
