import RefAll
import Whole

namespace Erdos142December
open Erdos142Nroot Erdos142Graded

set_option exponentiation.threshold 8000

/-- Every positive cardinality has a three-free packing with (span+1)^400 ≤ n^599. -/
theorem all_sizes (n : ℕ) (hn : 1≤n) : Bound n := by
  by_cases h : Erdos142Graded.Good n
  · exact Erdos142Graded.all_sizes n hn h
  unfold Erdos142Graded.Good at h
  refine ⟨400317979,pack_shrink Whole.gap_pack (by omega),?_⟩
  exact (by decide : (400317979+1)^400≤555337^599).trans (Nat.pow_le_pow_left (by omega) 599)

/-- A positive-integer witness with exactly the requested cardinality. -/

theorem one_based {n : ℕ} (hn : 1≤n) :
    ∃ A : Finset ℕ, A.card=n ∧ (∀ x∈A, 1≤x ∧ x^400≤n^599) ∧ ThreeAPFree (A : Set ℕ) := by
  obtain ⟨w,⟨A,hc,hw,hf⟩,hbound⟩ := Erdos142December.all_sizes n hn
  let f : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  refine ⟨A.map f,by simpa using hc,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    change 1≤a+1 ∧ (a+1)^400≤n^599
    exact ⟨by omega,(Nat.pow_le_pow_left (Nat.succ_le_succ (hw a ha)) 400).trans hbound⟩
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hz
    change (a+1)+(c+1)=(b+1)+(b+1) at eq
    exact congrArg f (hf ha hb hc (by omega))


open Finset

/-- The corresponding quantitative lower bound for the event extremal function. -/
theorem uniform_erdos142 {n N k : ℕ} (hn : 1≤n) (hk : 3≤k) (size : n^599≤N^400) :
    n≤Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A,hc,hw,hf⟩ := Erdos142December.one_based hn
  have sub : A⊆Icc 1 N := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hw x hx
    refine mem_Icc.mpr ⟨hlo,?_⟩
    exact (Nat.pow_le_pow_iff_left (by decide : 400≠0)).mp (hhi.trans size)
  unfold Set.IsAPOfLengthFree.maxCard
  rw [← hc]
  refine le_csSup ?_ ⟨A,sub,progression_free_from_three hf hk,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨B,hB,_,rfl⟩
  exact card_le_card hB


end Erdos142December
#print axioms Erdos142December.all_sizes
#print axioms Erdos142December.one_based
#print axioms Erdos142December.uniform_erdos142
