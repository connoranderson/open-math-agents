import DigitDef

namespace Erdos142Cyclic
open Finset Erdos142Seven

/-- Independently choose the higher digits allowed over each residue. -/
def pack {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (A : ZMod m → Finset ℕ) : Finset ℕ :=
  S.biUnion fun j => (A j).image fun x => m*x+j.val

private lemma cast_encoded {m : ℕ} [NeZero m] (x : ℕ) (j : ZMod m) :
    ((m*x+j.val : ℕ) : ZMod m)=j := by simp

private lemma mem_pack {m : ℕ} [NeZero m] {S : Finset (ZMod m)} {A : ZMod m → Finset ℕ} {y : ℕ} :
    y∈pack S A ↔ ∃ j∈S, ∃ x∈A j, m*x+j.val=y := by
  simp [pack]

theorem card_pack {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (A : ZMod m → Finset ℕ) :
    (pack S A).card=∑ j∈S,(A j).card := by
  classical
  unfold pack
  rw [card_biUnion]
  · apply sum_congr rfl
    intro j _
    exact card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (Nat.add_right_cancel h)
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro y hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    have hm := congrArg (fun z : ℕ => (z : ZMod m)) he
    exact hne (by simpa only [cast_encoded] using hm.symm)

/-- On a safe set of low digits, progression avoidance is exactly an
independent condition on each quotient fiber, for every length and radix. -/
theorem pack_free_iff {m k : ℕ} [NeZero m] (hk : 1<k) (S : Finset (ZMod m))
    (hS : safe k S) (A : ZMod m → Finset ℕ) :
    ((pack S A : Finset ℕ):Set ℕ).IsAPOfLengthFree k ↔
      ∀ j∈S, ((A j : Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  constructor
  · intro hp j hj
    apply (free_iff hk _).mpr
    intro a d hd h
    apply (free_iff hk _).mp hp (m*a+j.val) (m*d) (Nat.mul_pos (NeZero.pos m) hd)
    intro i hi
    apply mem_pack.mpr
    exact ⟨j,hj,a+i*d,h i hi,by ring⟩
  · intro hf
    apply (free_iff hk _).mpr
    intro a d hd h
    have rep (i : ℕ) (hi : i<k) := mem_pack.mp (h i hi)
    obtain ⟨j,hj,x,hx,he⟩ := rep 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at he
    have had : (a : ZMod m)=j := by rw [← he,cast_encoded]
    have dz : (d : ZMod m)=0 := by
      by_contra hn
      apply hS a d hn
      intro i
      obtain ⟨l,hl,y,hy,hl'⟩ := rep i i.isLt
      have hh := congrArg (fun z : ℕ => (z : ZMod m)) hl'
      rw [cast_encoded, Nat.cast_add, Nat.cast_mul] at hh
      rwa [← hh]
    obtain ⟨e,hde⟩ := (ZMod.natCast_eq_zero_iff d m).mp dz
    have hepos : 0<e := Nat.pos_of_ne_zero (fun h => by simp [h,hde] at hd)
    apply (free_iff hk _).mp (hf j hj) x e hepos
    intro i hi
    obtain ⟨l,hl,y,hy,hl'⟩ := rep i hi
    have hh := congrArg (fun z : ℕ => (z : ZMod m)) hl'
    rw [cast_encoded,Nat.cast_add,Nat.cast_mul,dz,mul_zero,add_zero,had] at hh
    have hlj : l=j := hh
    subst l
    have eq : m*y+j.val=m*(x+i*e)+j.val := by
      rw [hl',← he,hde]
      ring
    have eq' := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (Nat.add_right_cancel eq)
    simpa only [← eq', Finset.mem_coe] using hy

end Erdos142Cyclic
#print axioms Erdos142Cyclic.pack_free_iff
#print axioms Erdos142Cyclic.card_pack
