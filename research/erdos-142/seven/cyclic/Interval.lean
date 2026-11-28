import DigitDef

namespace Erdos142Cyclic
open Finset

/-- Count an arbitrary set supported on S in a one-based interval of
q full blocks and a final block of at most t positions. -/
theorem interval_support_bound {m : ℕ} [NeZero m] (q t : ℕ) (S : Finset (ZMod m))
    (A : Finset ℕ) (ha : A⊆Icc 1 (m * q+t))
    (hs : ∀ x∈A, ((x-1 : ℕ):ZMod m)∈S) : A.card ≤ q * S.card+t := by
  let L := A.filter (fun x => x ≤ m * q)
  let U := A.filter (fun x => ¬ x ≤ m * q)
  let f (x : ℕ) := ((x-1)/m,((x-1 : ℕ):ZMod m))
  have hL : L.card ≤ q * S.card := by
    have sub : L.image f ⊆ range q ×ˢ S := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      have hpos := (mem_Icc.mp (ha (mem_filter.mp hx).1)).1
      have hmax := (mem_filter.mp hx).2
      change x ≤ m * q at hmax
      apply mem_product.mpr
      refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr ?_),hs x (mem_filter.mp hx).1⟩
      rw [Nat.mul_comm]
      omega
    have hc : (L.image f).card=L.card := card_image_of_injOn fun x hx y hy he => by
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg (fun p : ℕ×ZMod m => p.2.val) he
      change (x-1)/m=(y-1)/m at h₁
      change ((x-1:ℕ):ZMod m).val=((y-1:ℕ):ZMod m).val at h₂
      simp only [ZMod.val_natCast] at h₂
      have xpos := (mem_Icc.mp (ha (mem_filter.mp hx).1)).1
      have ypos := (mem_Icc.mp (ha (mem_filter.mp hy).1)).1
      have hh := Nat.mod_add_div (x-1) m
      rw [h₁,h₂,Nat.mod_add_div] at hh
      omega
    simpa only [hc,card_product,card_range] using card_le_card sub
  have hU : U.card≤t := by
    have sub : U⊆Icc (m * q+1) (m * q+t) := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp (ha h₁)).2⟩
    simpa [Nat.card_Icc] using card_le_card sub
  have sum : L.card+U.card=A.card := card_filter_add_card_filter_not ..
  omega


/-- Inside this short interval every nonconstant progression has step
strictly below the modulus, so a cyclic-safe support is enough by itself. -/
theorem short_interval_free {m k N : ℕ} [NeZero m] (hk : 1<k) (hN : N ≤ m * (k-1))
    (S : Finset (ZMod m)) (hS : safe k S) (A : Finset ℕ)
    (ha : A⊆Icc 1 N) (hs : ∀ x∈A, ((x-1:ℕ):ZMod m)∈S) :
    (A:Set ℕ).IsAPOfLengthFree k := by
  apply (Erdos142Seven.free_iff hk _).mpr
  intro a d hd h
  have h0 := mem_Icc.mp (ha (h 0 (by omega)))
  simp only [Nat.zero_mul,Nat.add_zero] at h0
  have hend := mem_Icc.mp (ha (h (k-1) (by omega)))
  have step : d < m := by
    by_contra! hge
    have bad := Nat.mul_le_mul_right (k-1) hge
    rw [Nat.mul_comm d (k-1)] at bad
    omega
  have hn : (d:ZMod m)≠0 := by
    intro hz
    have hb := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d m).mp hz)
    omega
  apply hS ((a-1:ℕ):ZMod m) (d:ZMod m) hn
  intro i
  have hp := hs _ (h i i.isLt)
  have heq : a+i.val * d-1=(a-1)+i.val * d := by omega
  simpa only [heq,Nat.cast_add,Nat.cast_mul] using hp

end Erdos142Cyclic
#print axioms Erdos142Cyclic.interval_support_bound
