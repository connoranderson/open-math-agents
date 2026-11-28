import Mathlib

/-! Translate any reflected pair of integers to one of two canonical centers
while keeping the extension itself free to move outside the canonical interval. -/
namespace Erdos142Symmetric
open Finset

/-- Unordered representations of s by two distinct elements, indexed by the
smaller summand. -/
def pairStarts (A : Finset ℤ) (s : ℤ) : Finset ℤ :=
  A.filter (fun x => x < s-x ∧ s-x ∈ A)

def diameterLE (A : Finset ℤ) (D : ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y-x ≤ D

/-- This states exactly the two normalized finite searches: the lower endpoints
are constrained to the normalized interval, and their extension anywhere in ℤ
is constrained only by diameter. -/
def normalizedBound (D : ℤ) (k M : ℕ) : Prop :=
  ∀ c : ℤ, (c = D-1 ∨ c = D) → ∀ R B : Finset ℤ, R.card=k →
    (∀ x ∈ R, 0 ≤ x ∧ 2*x<c) → (∀ x ∈ R, x∈B ∧ c-x∈B) →
    ThreeAPFree (B : Set ℤ) → diameterLE B D → B.card ≤ M

theorem bound_all_centers {A : Finset ℤ} {k M : ℕ} {D : ℤ}
    (hn : normalizedBound D k M) (hf : ThreeAPFree (A : Set ℤ)) (hd : diameterLE A D)
    (hs : M < A.card) (s : ℤ) : (pairStarts A s).card < k := by
  by_contra! h
  obtain ⟨R,hR,hcard⟩ := exists_subset_card_eq h
  let t := (D-s)/2
  let c := s+2*t
  have hc : c=D-1 ∨ c=D := by dsimp [c,t]; omega
  let f := fun x : ℤ => x+t
  have hinj : Function.Injective f := fun _ _ he => add_right_cancel he
  let B := A.image f
  have bc : B.card = A.card := card_image_of_injective _ hinj
  have inside {x : ℤ} (hx : x∈A) : x+t ∈ B := mem_image_of_mem f hx
  have pair {x : ℤ} (hx : x∈R) : x ∈ A ∧ x < s-x ∧ s-x∈A := mem_filter.mp (hR hx)
  have out := hn c hc (R.image f) B ((card_image_of_injective _ hinj).trans hcard) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hxA,hlt,hyA⟩ := pair hx
    have hspan := hd x hxA (s-x) hyA
    dsimp [f,c,t] at *
    omega) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hxA,_,hyA⟩ := pair hx
    exact ⟨inside hxA, by
      convert inside hyA using 1
      dsimp [f,c]
      ring⟩) (by
    intro a ha b hb d hd' he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd'
    have hxyz : x+z=y+y := by dsimp [f] at he; omega
    exact congrArg f (hf hx hy hz hxyz)) (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hxy := hd x hx y hy
    dsimp [f]
    omega)
  omega

end Erdos142Symmetric

#print axioms Erdos142Symmetric.bound_all_centers
