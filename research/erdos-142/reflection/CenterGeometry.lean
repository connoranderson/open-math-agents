import Mathlib

namespace Erdos142Centers
open Finset

def pairStarts (A : Finset ℤ) (s : ℤ) : Finset ℤ :=
  A.filter (fun x => x < s-x ∧ s-x ∈ A)

def free (k : ℕ) (A : Finset ℤ) : Prop :=
  ∀ a d : ℤ, 0 < d → ∃ j : Fin k, a+(j.val : ℤ)*d ∉ A

def diameterLE (A : Finset ℤ) (D : ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y-x ≤ D

theorem translate_cases (k : ℕ) (A : Finset ℤ) (r s : ℤ)
    (hf : free k A) (hd : diameterLE A (2*r)) :
    ∃ t : ℤ, let B := A.image (fun x => x+t)
             let c := s+2*t
             B.card = A.card ∧ free k B ∧
             (pairStarts B c).card = (pairStarts A s).card ∧
             ((c=2*r-1 ∧ pairStarts B c ⊆ Icc 0 (r-1)) ∨
              (c=2*r ∧ B ⊆ Icc 0 (2*r)) ∨
              (c=2*r ∧ pairStarts B c ⊆ Icc 1 (r-1))) := by
  let t : ℤ := (2*r-s)/2
  let c := s+2*t
  let f := fun x : ℤ => x+t
  let B := A.image f
  have hf_inj : Function.Injective f := fun _ _ e => add_right_cancel e
  have hB : B.card=A.card := card_image_of_injective _ hf_inj
  have bounds : c=2*r-1 ∨ c=2*r := by dsimp [c,t]; omega
  have inside {x : ℤ} (hx : x∈A) : f x∈B := mem_image_of_mem f hx
  have hdiam : diameterLE B (2*r) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hh := hd a ha b hb
    dsimp [f]
    omega
  have shift : (pairStarts A s).image f = pairStarts B c := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hl,hy⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨inside hx, ?_, ?_⟩
      · dsimp [f,c]
        omega
      · have he : c-f x=f (s-x) := by dsimp [f,c]; ring
        exact he ▸ inside hy
    · intro hz
      obtain ⟨hz,hl,hy⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,he⟩ := mem_image.mp hy
      apply mem_image.mpr
      refine ⟨x,mem_filter.mpr ⟨hx,?_,?_⟩,rfl⟩
      · dsimp [f,c] at hl
        omega
      · have eq : y=s-x := by dsimp [f,c] at he; omega
        simpa [eq] using hy
  have hfree : free k B := by
    intro a d hd'
    obtain ⟨j,hj⟩ := hf (a-t) d hd'
    refine ⟨j,?_⟩
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    apply hj
    have ex : x = a-t+(j.val : ℤ)*d := by dsimp [f] at he; omega
    exact ex ▸ hx
  refine ⟨t,hB,hfree,?_,?_⟩
  · change (pairStarts B c).card = _
    rw [← shift, card_image_of_injective _ hf_inj]
  · change (c=2*r-1 ∧ _) ∨ (c=2*r ∧ _) ∨ (c=2*r ∧ _)
    have start {x : ℤ} (hx : x∈pairStarts B c) : 0≤x ∧ x≤r-1 := by
      obtain ⟨hx,hl,hy⟩ := mem_filter.mp hx
      have hh := hdiam x hx (c-x) hy
      omega
    rcases bounds with odd | even
    · exact Or.inl ⟨odd, fun _ hx => mem_Icc.mpr (start hx)⟩
    · by_cases hz : 0∈pairStarts B c
      · obtain ⟨hzero,_,hother⟩ := mem_filter.mp hz
        have hlast : 2*r∈B := by simpa [even] using hother
        refine Or.inr (Or.inl ⟨even, fun x hx => mem_Icc.mpr ⟨?_,?_⟩⟩)
        · have := hdiam x hx (2*r) hlast
          omega
        · have := hdiam 0 hzero x hx
          omega
      · refine Or.inr (Or.inr ⟨even, fun x hx => mem_Icc.mpr ⟨?_,(start hx).2⟩⟩)
        have hn : x≠0 := fun h => hz (h ▸ hx)
        have hh := (start hx).1
        omega

/-- Three normalized restrictions suffice for a bound on every integer pair sum. -/
theorem bound_pair_multiplicity {k m q : ℕ} {r : ℤ}
    (oddCase : ∀ B : Finset ℤ, free k B → pairStarts B (2*r-1) ⊆ Icc 0 (r-1) →
      (pairStarts B (2*r-1)).card < q)
    (fullCase : ∀ B : Finset ℤ, free k B → m ≤ B.card → B ⊆ Icc 0 (2*r) →
      (pairStarts B (2*r)).card < q)
    (narrowCase : ∀ B : Finset ℤ, free k B → pairStarts B (2*r) ⊆ Icc 1 (r-1) →
      (pairStarts B (2*r)).card < q)
    (A : Finset ℤ) (hf : free k A) (hd : diameterLE A (2*r)) (hm : m≤A.card) (s : ℤ) :
    (pairStarts A s).card < q := by
  obtain ⟨t,hcard,hf',hp,hh⟩ := translate_cases k A r s hf hd
  rw [← hp]
  rcases hh with ⟨he,h⟩ | ⟨he,h⟩ | ⟨he,h⟩
  · rw [he] at h ⊢
    exact oddCase _ hf' h
  · rw [he]
    exact fullCase _ hf' (hcard.symm ▸ hm) h
  · rw [he] at h ⊢
    exact narrowCase _ hf' h

end Erdos142Centers

#print axioms Erdos142Centers.translate_cases
#print axioms Erdos142Centers.bound_pair_multiplicity
