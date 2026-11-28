import CenterGeometry

namespace Erdos142Centers
open Finset

theorem pairs_erase_missing (A : Finset ℤ) (s e : ℤ) (h : s-e ∉ A) :
    pairStarts (A.erase e) s = pairStarts A s := by
  ext x
  simp only [pairStarts,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨_,hx⟩,hl,_,hy⟩
    exact ⟨hx,hl,hy⟩
  · rintro ⟨hx,hl,hy⟩
    refine ⟨⟨?_,hx⟩,hl,?_,hy⟩
    · rintro rfl
      exact h hy
    · intro eq
      have he : x=s-e := by omega
      exact h (he ▸ hx)

theorem pairs_erase_le (A : Finset ℤ) (s e : ℤ) :
    (pairStarts A s).card ≤ (pairStarts (A.erase e) s).card+1 := by
  have incl : pairStarts A s ⊆ insert (min e (s-e)) (pairStarts (A.erase e) s) := by
    intro x hx
    obtain ⟨hx,hl,hy⟩ := mem_filter.mp hx
    apply mem_insert.mpr
    by_cases h : x=e
    · left
      omega
    by_cases h' : s-x=e
    · left
      omega
    · exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨h,hx⟩,hl,mem_erase.mpr ⟨h',hy⟩⟩)
  exact (card_le_card incl).trans (card_insert_le _ _)

private theorem after_drop (A : Finset ℤ) (e : ℤ) : A.card ≤ (A.erase e).card+1 := by
  by_cases h : e∈A
  · exact (card_erase_add_one h).symm.le
  · simp [erase_eq_of_notMem h]

/-- Shorten an interval by dropping an endpoint. For a noncentral pair sum
one of the two endpoints has no possible reflected partner in the interval. -/
theorem shorten_for_sum (A : Finset ℤ) (l u s : ℤ) (ha : A⊆Icc l u) :
    ∃ B : Finset ℤ, B⊆A ∧ A.card≤B.card+1 ∧ diameterLE B (u-l-1) ∧
      (pairStarts A s).card ≤ (pairStarts B s).card + (if s=l+u then 1 else 0) := by
  by_cases low : s≤l+u
  · refine ⟨A.erase u,erase_subset _ _,after_drop _ _,?_,?_⟩
    · intro x hx y hy
      obtain ⟨_,hx⟩ := mem_erase.mp hx
      obtain ⟨hy',hy⟩ := mem_erase.mp hy
      have h₁ := mem_Icc.mp (ha hx)
      have h₂ := mem_Icc.mp (ha hy)
      omega
    · by_cases eq : s=l+u
      · simpa [eq] using pairs_erase_le A s u
      · have h : s-u∉A := fun hz => by
          have := (mem_Icc.mp (ha hz)).1
          omega
        simp [eq,pairs_erase_missing A s u h]
  · refine ⟨A.erase l,erase_subset _ _,after_drop _ _,?_,?_⟩
    · intro x hx y hy
      obtain ⟨hx',hx⟩ := mem_erase.mp hx
      obtain ⟨_,hy⟩ := mem_erase.mp hy
      have h₁ := mem_Icc.mp (ha hx)
      have h₂ := mem_Icc.mp (ha hy)
      omega
    · have h : s-l∉A := fun hz => by
        have := (mem_Icc.mp (ha hz)).2
        omega
      have eq : s≠l+u := by omega
      simp [eq,pairs_erase_missing A s l h]

theorem seventy_in_118
    (h69 : ∀ B : Finset ℤ, free 5 B → diameterLE B 116 → 69≤B.card →
      ∀ s, (pairStarts B s).card≤33)
    (A : Finset ℤ) (l : ℤ) (ha : A ⊆ Icc l (l+117))
    (hf : free 5 A) (hc : 70≤A.card) (s : ℤ) :
    (pairStarts A s).card ≤ (if s=2*l+117 then 34 else 33) := by
  obtain ⟨B,hB,hsize,hd,hp⟩ := shorten_for_sum A l (l+117) s ha
  have hh := h69 B (fun a d h => by
    obtain ⟨j,hj⟩ := hf a d h
    exact ⟨j,fun h' => hj (hB h')⟩) (by convert hd using 1; ring) (by omega) s
  by_cases he : s=2*l+117 <;> split_ifs at hp ⊢ <;> omega

end Erdos142Centers

#print axioms Erdos142Centers.shorten_for_sum
#print axioms Erdos142Centers.seventy_in_118
