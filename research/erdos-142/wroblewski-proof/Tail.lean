import Modular

namespace Erdos142Nroot
open Finset

def RootBound (n : ℕ) : Prop := ∃ w : ℕ, Pack n w ∧ (w+1)^2 ≤ n^3

theorem pack_shrink {k n w : ℕ} (hk : Pack k w) (hn : n≤k) : Pack n w := by
  obtain ⟨A,ha,hw,hf⟩ := hk
  have le : n≤A.card := ha ▸ hn
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq le
  exact ⟨B,hc,fun x hx => hw x (hB hx),fun _ hx _ hy _ hz eq => hf (hB hx) (hB hy) (hB hz) eq⟩

/-- Bridge a finite range to every larger cardinality using a fixed modular
digit set. Both inputs have independent finite sphere certificates. -/
theorem all_large_of_seed
    (digits : Pack 344186880 3065533128900)
    (seed : ∀ n : ℕ, 7000001≤n → n≤2409308504186880 → RootBound n)
    (n : ℕ) (hmin : 7000001≤n) : RootBound n := by
  obtain ⟨D,hcard,hspan,hfree⟩ := digits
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
    · exact seed n hmin small
    let q : ℕ := (n+344186879)/344186880
    have le : 7000001≤q := by dsimp [q]; omega
    have lt : q<n := by dsimp [q]; omega
    have room : 334983956*q≤n := by dsimp [q]; omega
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
      (6131066257801*w+3065533128900+1)^2 ≤ (6131066257801*(w+1))^2 := by gcongr; omega
      _ = 6131066257801^2*(w+1)^2 := Nat.mul_pow _ _ _
      _ ≤ 6131066257801^2*q^3 := Nat.mul_le_mul_left _ hw
      _ ≤ 334983956^3*q^3 := Nat.mul_le_mul_right _ (by decide)
      _ = (334983956*q)^3 := (Nat.mul_pow _ _ _).symm
      _ ≤ n^3 := Nat.pow_le_pow_left room 3

end Erdos142Nroot

#print axioms Erdos142Nroot.all_large_of_seed
