import CyclicEdges
import DigitDef

namespace Erdos142Cyclic
open Finset Erdos142Cover

private lemma normalized_card (check : Impossible edge49 (2^49-1) 3 10)
    (T : Finset (ZMod 49)) (ht : safe 7 T) (h0 : 0∉T) (h1 : 1∉T) : T.card ≤ 36 := by
  classical
  let U := univ \ T
  let V := (U.erase 0).erase 1
  let H := V.image ZMod.val
  have hc : H.card = 49 - T.card - 1 - 1 := by
    have h₀ : 0∈U := mem_sdiff.mpr ⟨mem_univ _,h0⟩
    have h₁ : 1∈U.erase 0 := mem_erase.mpr ⟨by decide,mem_sdiff.mpr ⟨mem_univ _,h1⟩⟩
    rw [show H=V.image ZMod.val by rfl, card_image_of_injective _ (ZMod.val_injective 49)]
    dsimp only [V]
    rw [card_erase_of_mem h₁,card_erase_of_mem h₀]
    simp [U,card_sdiff_of_subset]
  by_contra! h
  apply check H (by omega)
  intro e he
  obtain ⟨a,d,hd,hi⟩ := edge_valid e
  obtain ⟨i,hm⟩ := not_forall.mp (ht a d hd)
  let x := a+(i.val:ZMod 49)*d
  have hx := hi i
  change (edge49 e).testBit x.val=true at hx
  have hbit : (3:ℕ).testBit x.val=false := by
    have hb := congrArg (fun m : ℕ => m.testBit x.val) he
    simpa only [Nat.testBit_and, hx, Bool.true_and, Nat.zero_testBit] using hb
  have h₀ : x≠0 := by intro hh; rw [hh] at hbit; contradiction
  have h₁ : x≠1 := by intro hh; rw [hh] at hbit; contradiction
  have hV : x∈V := mem_erase.mpr ⟨h₁,mem_erase.mpr ⟨h₀,mem_sdiff.mpr ⟨mem_univ _,hm⟩⟩⟩
  exact ⟨x.val, mem_image.mpr ⟨x,hV,rfl⟩, hx,(Nat.testBit_two_pow_sub_one 49 x.val).trans (decide_eq_true (ZMod.val_lt x))⟩

private lemma unit_between (i j : Fin 7) :
    ∀ x : ZMod 49, ((1+(j.val:ZMod 49)*7)-(i.val:ZMod 49)*7)*x=0 → x=0 := by
  revert i j
  decide

theorem card49_of_check (check : Impossible edge49 (2^49-1) 3 10)
    (S : Finset (ZMod 49)) (hf : safe 7 S) : S.card ≤ 36 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp (hf 0 7 (by decide))
  obtain ⟨j,hj⟩ := not_forall.mp (hf 1 7 (by decide))
  let a := (i.val:ZMod 49)*7
  let d := (1+(j.val:ZMod 49)*7)-a
  let f (x : ZMod 49) := a+d*x
  have inj : Function.Injective f := by
    intro x y h
    have hxy : d*x=d*y := add_left_cancel h
    apply sub_eq_zero.mp
    apply unit_between i j (x-y)
    change d*(x-y)=0
    rw [mul_sub,hxy,sub_self]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let T := S.map e.symm.toEmbedding
  have mem (x : ZMod 49) : x∈T ↔ f x∈S := mem_map_equiv
  have h0 : 0∉T := fun h => hi (by simpa [f,a] using (mem _).mp h)
  have h1 : 1∉T := fun h => hj (by simpa [f,d] using (mem _).mp h)
  have free : safe 7 T := by
    intro z t ht hs
    apply hf (f z) (d*t) (fun h => ht (unit_between i j t h))
    intro l
    have hmem := (mem _).mp (hs l)
    convert hmem using 1
    dsimp [f]
    ring
  have hcard := normalized_card check T free h0 h1
  simpa [T] using hcard

/-- The Cartesian 6×6 base-seven digit set attains the cyclic bound. -/
def digits49 : Finset (ZMod 49) := univ.filter fun x => x.val%7<6 ∧ x.val/7<6

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem digits49_spec : digits49.card=36 ∧ safe 7 digits49 := by
  constructor
  · decide
  · intro a d hd h
    have num : ∀ a d : Fin 49, d.val≠0 → ∃ i : Fin 7,
        ¬ (((a.val + i.val*d.val)%49)%7 < 6 ∧ ((a.val+i.val*d.val)%49)/7 < 6) := by decide
    obtain ⟨i,hi⟩ := num ⟨a.val,ZMod.val_lt _⟩ ⟨d.val,ZMod.val_lt _⟩
      (fun hh => hd ((ZMod.val_injective 49) hh))
    apply hi
    have hv := (Finset.mem_filter.mp (h i)).2
    change (a+(i.val:ZMod 49)*d).val%7<6 ∧ (a+(i.val:ZMod 49)*d).val/7<6 at hv
    have he : (a+(i.val:ZMod 49)*d).val=(a.val+i.val*d.val)%49 := by
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val d, ← Nat.cast_mul, ← Nat.cast_add,
        ZMod.val_natCast]
      simp
    exact he ▸ hv

end Erdos142Cyclic
