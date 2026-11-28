import Mathlib

/-! A structural obstruction to adding a reflected pair to a three-term-free
set, including the resulting counting bound for unrestricted extensions. -/

namespace Erdos142PairMax
open Finset

theorem center_absent {C : Set ℤ} {s : ℤ} (hs : ∀ x ∈ C, s-x ∈ C)
    (hf : ThreeAPFree C) (hn : ∃ a ∈ C, a+a ≠ s) : ∀ z ∈ C, z+z ≠ s := by
  obtain ⟨a,ha,hne⟩ := hn
  intro z hz h
  have eq := hf ha hz (hs a ha) (by omega)
  omega

/-- For a singly admissible point x, the only possible obstruction to
adding its reflection as well is the symmetric pair of extrapolates. -/
theorem pair_iff {C : Set ℤ} {s x : ℤ} (hs : ∀ a ∈ C, s-a ∈ C)
    (hcen : ∀ a ∈ C, a+a ≠ s) (hx : x ≠ s-x)
    (hfree : ThreeAPFree (insert x C)) :
    ThreeAPFree (insert (s-x) (insert x C)) ↔ 3*x-s ∉ C := by
  have hy : ThreeAPFree (insert (s-x) C) := by
    have refl {a : ℤ} (ha : a ∈ insert (s-x) C) : s-a ∈ insert x C := by
      rcases Set.mem_insert_iff.mp ha with he|h
      · exact Set.mem_insert_iff.mpr (Or.inl (by omega))
      · exact Set.mem_insert_iff.mpr (Or.inr (hs a h))
    intro a ha b hb c hc he
    have hh := hfree (refl ha) (refl hb) (refl hc) (by omega)
    omega
  constructor
  · intro both h3
    have hr : s-x ∈ insert (s-x) (insert x C) := Set.mem_insert _ _
    have hl : x ∈ insert (s-x) (insert x C) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have ht : 3*x-s ∈ insert (s-x) (insert x C) := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h3)
    have hh := both hr hl ht (by omega)
    omega
  · intro h3
    have hr3 : 2*s-3*x ∉ C := by
      intro hm
      have h := hs _ hm
      apply h3
      convert h using 1
      ring
    apply threeAPFree_insert.mpr
    refine ⟨hfree,?_,?_⟩
    · intro b hb c hc he
      rcases Set.mem_insert_iff.mp hb with rfl|hbC <;> rcases Set.mem_insert_iff.mp hc with rfl|hcC
      · omega
      · exact False.elim (h3 ((by omega : c=3*b-s) ▸ hcC))
      · exact False.elim (hcen b hbC (by omega))
      · exact hy (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hbC) (Set.mem_insert_of_mem _ hcC) he
    · intro b hb c hc he
      rcases Set.mem_insert_iff.mp hb with rfl|hbC <;> rcases Set.mem_insert_iff.mp hc with rfl|hcC
      · omega
      · exact False.elim (hr3 ((by omega : c=2*s-3*b) ▸ hcC))
      · exact False.elim (hr3 ((by omega : b=2*s-3*c) ▸ hbC))
      · exact hy (Set.mem_insert_of_mem _ hbC) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hcC) he

/-- A pair-maximal symmetric core controls the number of unpaired elements
of every (potentially asymmetric) progression-free extension inside U. -/
theorem extension_bound {U C A : Finset ℤ} {s : ℤ}
    (hs : ∀ a ∈ C, s-a ∈ C) (hcen : ∀ a ∈ C, a+a ≠ s)
    (hmax : ∀ x ∈ U, x ∉ C → ¬ ThreeAPFree (insert (s-x) (insert x (C : Set ℤ))))
    (hCA : C ⊆ A) (hAU : A ⊆ U) (hf : ThreeAPFree (A : Set ℤ)) :
    2 * (A \ C).card ≤ (C.filter (fun c => 3 ∣ c+s)).card := by
  let T := A \ C
  let f := fun x : ℤ => 3*x-s
  let g := fun x : ℤ => 2*s-3*x
  let V := C.filter (fun c => 3 ∣ c+s)
  have hsingle {x : ℤ} (hx : x ∈ A) : ThreeAPFree (insert x (C : Set ℤ)) :=
    hf.mono (Set.insert_subset hx hCA)
  have unpaired {x : ℤ} (hx : x ∈ T) : s-x ∉ A := by
    obtain ⟨hxA,hxC⟩ := mem_sdiff.mp hx
    intro hy
    exact hmax x (hAU hxA) hxC (hf.mono (Set.insert_subset hy (Set.insert_subset hxA hCA)))
  have first {x : ℤ} (hx : x ∈ T) : f x ∈ C := by
    obtain ⟨hxA,hxC⟩ := mem_sdiff.mp hx
    have hne : x ≠ s-x := fun e => unpaired hx (e ▸ hxA)
    by_contra hn
    exact hmax x (hAU hxA) hxC ((pair_iff hs hcen hne (hsingle hxA)).mpr hn)
  have fv {x : ℤ} (hx : x ∈ T) : f x ∈ V :=
    mem_filter.mpr ⟨first hx, ⟨x,by dsimp [f]; ring⟩⟩
  have gv {x : ℤ} (hx : x ∈ T) : g x ∈ V := by
    have reflect := hs _ (first hx)
    have he : g x = s - f x := by dsimp [f,g]; ring
    exact mem_filter.mpr ⟨he ▸ reflect, ⟨s-x,by dsimp [g]; ring⟩⟩
  have sub : T.image f ∪ T.image g ⊆ V := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact fv hx
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact gv hx
  have dis : Disjoint (T.image f) (T.image g) := by
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,he⟩ := mem_image.mp b
    have hxy : y=s-x := by dsimp [f,g] at he; omega
    exact unpaired hx (hxy ▸ (mem_sdiff.mp hy).1)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injective _ (show Function.Injective f by
    intro x y he; dsimp [f] at he; omega), card_image_of_injective _ (show Function.Injective g by
    intro x y he; dsimp [g] at he; omega)] at bound
  change 2*T.card ≤ V.card
  omega

end Erdos142PairMax

#print axioms Erdos142PairMax.center_absent
#print axioms Erdos142PairMax.pair_iff
#print axioms Erdos142PairMax.extension_bound
