import JohnsonSwap

/-! Shifting a triple family preserves or increases the number of complete configurations
whose distinct triangles share an edge. -/
open Finset
namespace JohnsonNine
abbrev shifted (i : Fin 8) (F : Finset Vertex) := Slide.sorted (swapV i) mass F

theorem clique_recover (i : Fin 8) {F p : Finset Vertex} (old : p ⊆ F)
    (miss : ¬p ⊆ shifted i F) (cards : ∀ T∈p, T.card=3)
    (adj : ∀ T∈p, ∀ U∈p, T≠U → (T∩U).card=2) :
    (∀ U∈p, swapV i U ∈ shifted i F) ∧ ¬∀ U∈p, swapV i U ∈ F := by
  obtain ⟨T,ht,missing⟩ := not_subset.mp miss
  have hT := old ht
  have ns : swapV i T ∉ F := fun h => missing (Slide.mem_of_both _ _ _ hT h)
  have down : mass (swapV i T) < mass T :=
    lt_of_not_ge fun h => missing (Slide.mem_of_low _ _ _ hT h)
  have dh : mass (swapV i T) < mass (swapV i (swapV i T)) := by simpa using down
  have ⟨r,l⟩ := low_of_mass i dh
  have tr : i.succ∈T := by simpa using r
  have tl : i.castSucc∉T := by simpa using l
  refine ⟨?_, fun all => ns (all T ht)⟩
  intro U hu
  rcases lt_trichotomy (mass (swapV i U)) (mass U) with less|eq|more
  · exact Slide.mate_mem _ _ _ (swapV_swapV i) (old hu) less
  · have fix := fixed_of_mass i eq.symm
    rw [fix]
    exact Slide.mem_of_low _ _ _ (old hu) eq.ge
  · obtain ⟨ul,ur⟩ := low_of_mass i more
    have ne : T≠U := fun h => tl (h ▸ ul)
    exact (ns ((adjacent_mates i (cards T ht) (cards U hu) (adj T ht U hu ne)
      tr tl ul ur).symm ▸ old hu)).elim

/-- Configurations with a missing shifted face can be injected into their transposed images. -/
theorem configuration_count {γ : Type*} [DecidableEq γ] (i : Fin 8) (F : Finset Vertex)
    (D : Finset γ) (s : γ → γ) (inv : Function.Involutive s)
    (closed : ∀ x∈D, s x∈D) (p : γ → Finset Vertex)
    (equiv : ∀ x∈D, ∀ T, T∈p (s x) ↔ swapV i T ∈ p x)
    (cards : ∀ x∈D, ∀ T∈p x, T.card=3)
    (adj : ∀ x∈D, ∀ T∈p x, ∀ U∈p x, T≠U → (T∩U).card=2) :
    (D.filter (fun x => p x ⊆ F)).card ≤ (D.filter (fun x => p x ⊆ shifted i F)).card := by
  classical
  let G := D.filter (fun x => p x ⊆ F)
  let H := D.filter (fun x => p x ⊆ shifted i F)
  let f := fun x => if x∈H then x else s x
  have moved {x} (hx : x∈G) (abs : x∉H) : s x∈H ∧ s x∉G := by
    obtain ⟨xd,good⟩ := mem_filter.mp hx
    obtain ⟨yes,no⟩ := clique_recover i good (fun h => abs (mem_filter.mpr ⟨xd,h⟩))
      (cards x xd) (adj x xd)
    constructor
    · apply mem_filter.mpr
      refine ⟨closed x xd,fun T ht => ?_⟩
      have hm := yes _ ((equiv x xd T).mp ht)
      simpa using hm
    · intro sx
      apply no
      intro U hu
      exact (mem_filter.mp sx).2 ((equiv x xd _).mpr (by simpa using hu))
  change G.card ≤ H.card
  apply card_le_card_of_injOn f
  · intro x hx
    by_cases h : x∈H
    · simpa [f,h] using h
    · simpa [f,h] using (moved hx h).1
  · intro x hx y hy eq
    change x∈G at hx
    change y∈G at hy
    by_cases h : x∈H <;> by_cases g : y∈H
    · simpa [f,h,g] using eq
    · simp only [f,if_pos h,if_neg g] at eq
      exact ((moved hy g).2 (eq ▸ hx)).elim
    · simp only [f,if_neg h,if_pos g] at eq
      exact ((moved hx h).2 (eq ▸ hy)).elim
    · exact inv.injective (by simpa [f,h,g] using eq)

end JohnsonNine
