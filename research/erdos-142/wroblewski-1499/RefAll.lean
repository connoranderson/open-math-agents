import RefFinite
import EventBoundCore

namespace Erdos142Refined
open Erdos142Nroot
set_option exponentiation.threshold 8000
set_option maxHeartbeats 12000000

/-- A uniform exponent below three halves, including every small cardinality. -/
theorem all_sizes (n : ℕ) (hmin : 1≤n) : Bound n := by
  obtain ⟨D,hcard,hspan,hfree⟩ := sphere_digits
  have modfree : Modular 6131066257801 D := by
    intro a ha b hb c hc eq
    have ha' := hspan _ ha
    have hb' := hspan _ hb
    have hc' := hspan _ hc
    rw [Nat.mod_eq_of_lt (show a+c<6131066257801 by omega),
        Nat.mod_eq_of_lt (show b+b<6131066257801 by omega)] at eq
    exact hfree ha hb hc eq
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤2409308504186880
    · exact finite_bound n hmin small
    let q : ℕ := (n+344186879)/344186880
    have le : 1≤q := by dsimp [q]; omega
    have lt : q<n := by dsimp [q]; omega
    have room : 344186830*q≤n := by dsimp [q]; omega
    have enough : n≤344186880*q := by dsimp [q]; omega
    obtain ⟨w,pw,hw⟩ := ih q lt le
    have pq : Pack ((q-1)+1) w := by
      have eq : q-1+1=q := by omega
      simpa only [eq] using pw
    have prod := product_truncated (m:=6131066257801) (u:=3065533128900)
      (by decide) D D (fun x hx => by have := hspan x hx; omega) (fun _ h => h)
      hspan modfree pq
    rw [hcard] at prod
    have big : n≤(q-1)*344186880+344186880 := by omega
    refine ⟨_,pack_shrink prod big,?_⟩
    calc
      (6131066257801*w+3065533128900+1)^1000 ≤ (6131066257801*(w+1))^1000 := by exact Nat.pow_le_pow_left (by omega) 1000
      _ = 6131066257801^1000*(w+1)^1000 := Nat.mul_pow _ _ _
      _ ≤ 6131066257801^1000*q^1499 := Nat.mul_le_mul_left _ hw
      _ ≤ 344186830^1499*q^1499 := Nat.mul_le_mul_right _ (by decide)
      _ = (344186830*q)^1499 := (Nat.mul_pow _ _ _).symm
      _ ≤ n^1499 := Nat.pow_le_pow_left room 1499


/-- The points in the original one-based interval. -/
theorem one_based {n : ℕ} (hn : 1≤n) :
    ∃ A : Finset ℕ, A.card=n ∧ (∀ x∈A, 1≤x ∧ x^1000≤n^1499) ∧ ThreeAPFree (A : Set ℕ) := by
  obtain ⟨w,⟨A,hc,hw,hf⟩,hbound⟩ := all_sizes n hn
  let f : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  refine ⟨A.map f,by simpa using hc,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    change 1≤a+1 ∧ (a+1)^1000≤n^1499
    exact ⟨by omega,(Nat.pow_le_pow_left (Nat.succ_le_succ (hw a ha)) 1000).trans hbound⟩
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hz
    change (a+1)+(c+1)=(b+1)+(b+1) at eq
    exact congrArg f (hf ha hb hc (by omega))


open Finset

/-- The corresponding quantitative lower bound for the event extremal function. -/
theorem uniform_erdos142 {n N k : ℕ} (hn : 1≤n) (hk : 3≤k) (size : n^1499≤N^1000) :
    n≤Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A,hc,hw,hf⟩ := one_based hn
  have sub : A⊆Icc 1 N := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hw x hx
    refine mem_Icc.mpr ⟨hlo,?_⟩
    exact (Nat.pow_le_pow_iff_left (by decide : 1000≠0)).mp (hhi.trans size)
  unfold Set.IsAPOfLengthFree.maxCard
  rw [← hc]
  refine le_csSup ?_ ⟨A,sub,progression_free_from_three hf hk,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨B,hB,_,rfl⟩
  exact card_le_card hB


end Erdos142Refined
#print axioms Erdos142Refined.all_sizes
#print axioms Erdos142Refined.one_based
#print axioms Erdos142Refined.uniform_erdos142
