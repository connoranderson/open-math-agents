import RefFinite
import EventBoundCore

namespace Erdos142Graded
open Erdos142Nroot
set_option exponentiation.threshold 8000
set_option maxHeartbeats 12000000

/-- The exponent 599/400 for every positive cardinality outside the specified finite interval. -/
theorem all_sizes (n : ℕ) (hmin : 1≤n) (hg : Good n) : Bound n := by
  have digit_row : Pack 447000576 4324877929687 :=
    packed_full [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] 26 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨D,hcard,hspan,hfree⟩ := digit_row
  have modfree : Modular 8649755859375 D := by
    intro a ha b hb c hc eq
    have ha' := hspan _ ha
    have hb' := hspan _ hb
    have hc' := hspan _ hc
    rw [Nat.mod_eq_of_lt (show a+c<8649755859375 by omega),
        Nat.mod_eq_of_lt (show b+b<8649755859375 by omega)] at eq
    exact hfree ha hb hc eq
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤3129004479000576
    · exact finite_bound n hmin small hg
    let q : ℕ := (n+447000575)/447000576
    have le : 1≤q := by dsimp [q]; omega
    have lt : q<n := by dsimp [q]; omega
    have room : 447000512*q≤n := by dsimp [q]; omega
    have enough : n≤447000576*q := by dsimp [q]; omega
    obtain ⟨w,pw,hw⟩ := ih q lt le (Or.inr (by dsimp [q]; omega))
    have pq : Pack ((q-1)+1) w := by
      have eq : q-1+1=q := by omega
      simpa only [eq] using pw
    have prod := product_truncated (m:=8649755859375) (u:=4324877929687)
      (by decide) D D (fun x hx => by have := hspan x hx; omega) (fun _ h => h)
      hspan modfree pq
    rw [hcard] at prod
    have big : n≤(q-1)*447000576+447000576 := by omega
    refine ⟨_,pack_shrink prod big,?_⟩
    calc
      (8649755859375*w+4324877929687+1)^400 ≤ (8649755859375*(w+1))^400 := by exact Nat.pow_le_pow_left (by omega) 400
      _ = 8649755859375^400*(w+1)^400 := Nat.mul_pow _ _ _
      _ ≤ 8649755859375^400*q^599 := Nat.mul_le_mul_left _ hw
      _ ≤ 447000512^599*q^599 := Nat.mul_le_mul_right _ (by decide)
      _ = (447000512*q)^599 := (Nat.mul_pow _ _ _).symm
      _ ≤ n^599 := Nat.pow_le_pow_left room 599


/-- The points in the original one-based interval. -/
theorem one_based {n : ℕ} (hn : 1≤n) (hg : Good n) :
    ∃ A : Finset ℕ, A.card=n ∧ (∀ x∈A, 1≤x ∧ x^400≤n^599) ∧ ThreeAPFree (A : Set ℕ) := by
  obtain ⟨w,⟨A,hc,hw,hf⟩,hbound⟩ := all_sizes n hn hg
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
theorem uniform_erdos142 {n N k : ℕ} (hn : 1≤n) (hk : 3≤k) (hg : Good n) (size : n^599≤N^400) :
    n≤Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A,hc,hw,hf⟩ := one_based hn hg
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


end Erdos142Graded
#print axioms Erdos142Graded.all_sizes
#print axioms Erdos142Graded.one_based
#print axioms Erdos142Graded.uniform_erdos142
