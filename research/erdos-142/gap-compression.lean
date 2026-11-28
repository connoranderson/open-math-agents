import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! A necessary condition at a jump of the interval Roth number, obtained by
compressing an arbitrary empty gap. Coordinates are zero based. -/

namespace Erdos142Compression
open Finset

/-- Compress the interval [cut, cut+h) to a single cut. -/
def closeGap (cut h x : ℕ) : ℕ := if x < cut then x else x-h

/-- A crossing triple which becomes a progression when the gap is closed. -/
def Blocks (cut h x y z : ℕ) : Prop :=
  x < y ∧ y < z ∧
    ((x < cut ∧ cut+h ≤ y ∧ x+z+h = y+y) ∨
     (y < cut ∧ cut+h ≤ z ∧ x+z = y+y+h))

private lemma gap_strict {cut h x y : ℕ}
    (hx : x < cut ∨ cut+h ≤ x) (hy : y < cut ∨ cut+h ≤ y) (hlt : x < y) :
    closeGap cut h x < closeGap cut h y := by
  unfold closeGap
  split <;> split <;> omega

private lemma closeGap_free {A : Finset ℕ} {cut h : ℕ}
    (gap : ∀ x ∈ A, x < cut ∨ cut+h ≤ x) (free : ThreeAPFree (A : Set ℕ))
    (noBlock : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ Blocks cut h x y z) :
    ThreeAPFree ((A.image (closeGap cut h) : Finset ℕ) : Set ℕ) := by
  intro a ha b hb c hc eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have check (x y z : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hxy : x<y) (hyz : y<z)
      (he : closeGap cut h x + closeGap cut h z = closeGap cut h y + closeGap cut h y) :
      False := by
    have gx := gap x hx
    have gy := gap y hy
    have gz := gap z hz
    have hnormal : x+z ≠ y+y := fun hh => (Nat.ne_of_lt hxy) (free hx hy hz hh)
    have hno := noBlock x hx y hy z hz
    simp only [Blocks, hxy, hyz, true_and] at hno
    unfold closeGap at he
    split at he <;> split at he <;> split at he <;> omega
  rcases lt_trichotomy x y with hxy|hxy|hyx
  · have hxy' := gap_strict (gap x hx) (gap y hy) hxy
    have hyz : y<z := by
      by_contra! hh
      obtain hh|rfl := lt_or_eq_of_le hh
      · have := gap_strict (gap z hz) (gap y hy) hh
        omega
      · omega
    exact False.elim (check x y z hx hy hz hxy hyz eq)
  · rw [hxy]
  · have hyx' := gap_strict (gap y hy) (gap x hx) hyx
    have hzy : z<y := by
      by_contra! hh
      obtain hh|rfl := lt_or_eq_of_le hh
      · have := gap_strict (gap y hy) (gap z hz) hh
        omega
      · omega
    exact False.elim (check z y x hz hy hx hzy hyx (by omega))

/-- Any collection of deleted points hitting all crossing triples, together
with the points occupied in the cut, costs at least the drop in Roth number. -/
theorem compression_bound {A T : Finset ℕ} {N cut h : ℕ}
    (hs : A ⊆ range N) (hend : cut+h ≤ N)
    (free : ThreeAPFree (A : Set ℕ))
    (gap : ∀ x ∈ A \ T, x < cut ∨ cut+h ≤ x)
    (hit : ∀ x ∈ A \ T, ∀ y ∈ A \ T, ∀ z ∈ A \ T, ¬ Blocks cut h x y z) :
    A.card ≤ rothNumberNat (N-h) + T.card := by
  let B := A \ T
  have hBA : B ⊆ A := sdiff_subset
  have hinj : Set.InjOn (closeGap cut h) (B : Set ℕ) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with hlt|heq|hlt
    · exact False.elim ((gap_strict (gap x hx) (gap y hy) hlt).ne eq)
    · exact heq
    · exact False.elim ((gap_strict (gap y hy) (gap x hx) hlt).ne eq.symm)
  have hB : ThreeAPFree ((B.image (closeGap cut h) : Finset ℕ) : Set ℕ) :=
    closeGap_free gap (free.mono hBA) hit
  have hb : B.card ≤ rothNumberNat (N-h) := by
    apply ThreeAPFree.le_rothNumberNat (B.image (closeGap cut h)) hB _ (card_image_of_injOn hinj)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := gap y hy
    have := mem_range.mp (hs (hBA hy))
    unfold closeGap
    split <;> omega
  have hcard := card_le_card (show A ⊆ B ∪ T from by
    intro x hx
    by_cases ht : x ∈ T
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, ht⟩))
  exact hcard.trans ((card_union_le B T).trans (Nat.add_le_add_right hb _))

/-- Every empty gap in a span-minimal set forces a signed midpoint defect. -/
theorem forced_crossing {A : Finset ℕ} {N cut h : ℕ}
    (hs : A ⊆ range N) (hend : cut+h ≤ N)
    (free : ThreeAPFree (A : Set ℕ))
    (gap : ∀ x ∈ A, x < cut ∨ cut+h ≤ x)
    (hj : rothNumberNat (N-h) < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, Blocks cut h x y z := by
  by_contra! hno
  have hle := compression_bound (T := ∅) hs hend free
    (by simpa using gap) (by simpa using hno)
  simp at hle
  omega

end Erdos142Compression
#print axioms Erdos142Compression.forced_crossing
#print axioms Erdos142Compression.compression_bound
