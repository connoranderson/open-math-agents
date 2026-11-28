import Tail
import Mathlib.Tactic.Linarith

namespace Erdos142Nroot

/-- Convert the extremal-function form to an actual set inside a zero-based interval. -/
theorem rootBound_of_roth {n L : ℕ} (hn : 0<n) (hc : n≤rothNumberNat L)
    (hl : L^2≤n^3) : RootBound n := by
  obtain ⟨A,ha,hcard,hfree⟩ := rothNumberNat_spec L
  have hL : 0<L := lt_of_lt_of_le hn (hc.trans (rothNumberNat_le L))
  have pack : Pack (rothNumberNat L) (L-1) := by
    exact ⟨A,hcard,fun x hx => by have := Finset.mem_range.mp (ha hx); omega,hfree⟩
  refine ⟨L-1,pack_shrink pack hc,?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1≤L)]

/-- Translate a zero-based witness into the one-based interval [1, floor(n√n)].
Squaring the endpoint removes any dependence on real-valued rounding. -/
theorem RootBound.one_based {n : ℕ} (h : RootBound n) :
    ∃ A : Finset ℕ, A.card=n ∧ (∀ x∈A, 1≤x ∧ x^2≤n^3) ∧ ThreeAPFree (A : Set ℕ) := by
  obtain ⟨w,⟨A,hc,hw,hf⟩,hbound⟩ := h
  let f : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  refine ⟨A.map f,by simpa using hc,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    change 1≤a+1 ∧ (a+1)^2≤n^3
    exact ⟨by omega,(Nat.pow_le_pow_left (Nat.succ_le_succ (hw a ha)) 2).trans hbound⟩
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hz
    change (a+1)+(c+1)=(b+1)+(b+1) at eq
    exact congrArg f (hf ha hb hc (by omega))

theorem RootBound.in_interval {n N : ℕ} (h : RootBound n) (hn : n^3≤N^2) :
    n≤rothNumberNat N := by
  obtain ⟨w,hw,hineq⟩ := h
  have le : w+1≤N := by
    by_contra! hbad
    nlinarith only [hineq,hn,Nat.mul_self_lt_mul_self hbad]
  exact hw.roth.trans (rothNumberNat.monotone le)

end Erdos142Nroot

#print axioms Erdos142Nroot.rootBound_of_roth
#print axioms Erdos142Nroot.RootBound.one_based
#print axioms Erdos142Nroot.RootBound.in_interval
