import WedgeLower
open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

noncomputable def neighbors (c : Finset α → κ) (X T : Finset α) :=
  (X.powersetCard 3).filter (fun U => U ≠ T ∧ ({T,U} : Finset (Finset α)) ∈ samePairs c X 4)

omit [DecidableEq κ] in
theorem mem_neighbors {c : Finset α → κ} {X T U : Finset α} :
    U ∈ neighbors c X T ↔ U ∈ X.powersetCard 3 ∧ U ≠ T ∧ {T,U} ∈ samePairs c X 4 := by
  simp [neighbors]

theorem incident_eq_image (c : Finset α → κ) (X T : Finset α) :
    incident c X T = (neighbors c X T).image (fun U => {T,U}) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hed,ht⟩ := mem_filter.mp hp
    obtain ⟨htr,h2,_⟩ := mem_samePairs.mp hed
    obtain ⟨A,B,hne,rfl⟩ := card_eq_two.mp h2
    rcases mem_insert.mp ht with h | h
    · subst T
      exact mem_image.mpr ⟨B,mem_neighbors.mpr ⟨mem_powersetCard.mpr
        (htr B (by simp)),hne.symm,hed⟩,rfl⟩
    · have hh := mem_singleton.mp h
      subst T
      exact mem_image.mpr ⟨A,mem_neighbors.mpr ⟨mem_powersetCard.mpr
        (htr A (by simp)),hne,by simpa [pair_comm] using hed⟩,pair_comm ..⟩
  · rintro hp
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(mem_neighbors.mp hU).2.2, by simp⟩

theorem card_neighbors (c : Finset α → κ) (X T : Finset α) :
    (neighbors c X T).card = (incident c X T).card := by
  rw [incident_eq_image]
  symm
  apply card_image_of_injOn
  intro U hU V hV h
  have hmem : U ∈ ({T,V} : Finset (Finset α)) := by
    change ({T,U} : Finset (Finset α)) = {T,V} at h
    rw [← h]
    simp
  simpa [(mem_neighbors.mp hU).2.1] using hmem

/-- A flag records its middle triangle and its unordered pair of outer triangles. -/
noncomputable def flags (c : Finset α → κ) (X : Finset α) :
    Finset (Finset α × Finset (Finset α)) := by
  classical
  exact ((X.powersetCard 3) ×ˢ (X.powersetCard 3).powersetCard 2).filter
    (fun w => w.2 ⊆ neighbors c X w.1)

theorem mem_flags {c : Finset α → κ} {X : Finset α} {w : Finset α × Finset (Finset α)} :
    w ∈ flags c X ↔ w.1 ∈ X.powersetCard 3 ∧ w.2.card=2 ∧ w.2 ⊆ neighbors c X w.1 := by
  classical
  simp only [flags,mem_filter,mem_product,mem_powersetCard]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.2,h.2⟩
  · rintro ⟨ht,h2,hn⟩
    exact ⟨⟨ht,fun U hu => (mem_neighbors.mp (hn hu)).1,h2⟩,hn⟩

theorem card_flags (c : Finset α → κ) (X : Finset α) :
    (flags c X).card = countWedges c X := by
  classical
  unfold flags countWedges
  rw [card_filter, sum_product]
  refine sum_congr rfl ?_
  intro T hT
  rw [← card_filter, ← card_neighbors, ← card_powersetCard]
  congr 1
  ext p
  simp only [mem_filter, mem_powersetCard]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · rintro ⟨hp,h2⟩
    exact ⟨⟨fun U hu => (mem_neighbors.mp (hp hu)).1,h2⟩,hp⟩

end LinkWedges
