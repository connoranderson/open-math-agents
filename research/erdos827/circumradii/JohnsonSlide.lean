import JohnsonDefs

/-! Sorting a finite family within the two-element orbits of an involution. -/
open Finset
namespace JohnsonNine
namespace Slide
variable {α : Type*} [DecidableEq α] (s : α → α) (w : α → ℕ)
  (A : Finset α)

def dest (x : α) : α := if w (s x) < w x ∧ s x ∉ A then s x else x
def sorted : Finset α := A.image (dest s w A)

theorem same_dest {x : α} (h : s x ∈ A) : dest s w A x = x := by simp [dest, h]

theorem dest_injective (inv : Function.Involutive s) : Set.InjOn (dest s w A) (↑A : Set α) := by
  intro x hx y hy eq
  change x ∈ A at hx
  change y ∈ A at hy
  by_cases h : w (s x) < w x ∧ s x ∉ A
  · by_cases g : w (s y) < w y ∧ s y ∉ A
    · rw [dest, if_pos h, dest, if_pos g] at eq
      exact inv.injective eq
    · simp only [dest, if_pos h, if_neg g] at eq
      exact False.elim (h.2 (eq ▸ hy))
  · by_cases g : w (s y) < w y ∧ s y ∉ A
    · simp only [dest, if_neg h, if_pos g] at eq
      exact False.elim (g.2 (eq ▸ hx))
    · simpa only [dest, if_neg h, if_neg g] using eq

theorem card_sorted (inv : Function.Involutive s) : (sorted s w A).card = A.card :=
  card_image_of_injOn (dest_injective s w A inv)

theorem mem_of_low {x : α} (hx : x ∈ A) (h : w x ≤ w (s x)) : x ∈ sorted s w A := by
  exact mem_image.mpr ⟨x, hx, by simp [dest, not_lt.mpr h]⟩

theorem mem_of_both {x : α} (hx : x ∈ A) (hs : s x ∈ A) : x ∈ sorted s w A :=
  mem_image.mpr ⟨x, hx, same_dest s w A hs⟩

theorem mate_mem (inv : Function.Involutive s) {x : α} (hx : x ∈ A)
    (h : w (s x) < w x) : s x ∈ sorted s w A := by
  by_cases hm : s x ∈ A
  · apply mem_of_both s w A hm
    rwa [inv x]
  · exact mem_image.mpr ⟨x, hx, by simp [dest, h, hm]⟩

theorem weight_drop (inv : Function.Involutive s) {x : α} (hx : x ∈ A)
    (h : w (s x) < w x) (missing : s x ∉ A) :
    (∑ t ∈ sorted s w A, w t) < ∑ t ∈ A, w t := by
  rw [sorted, sum_image (dest_injective s w A inv)]
  apply sum_lt_sum
  · intro t _
    by_cases g : w (s t) < w t ∧ s t ∉ A
    · simpa [dest, g] using g.1.le
    · simp [dest, g]
  · exact ⟨x, hx, by simpa [dest, h, missing] using h⟩

end Slide
end JohnsonNine
