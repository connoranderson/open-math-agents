import WedgeAmbient

/-! Exact support fibers for edge-sharing pairs and cycle-apex incidences. -/

open Finset
namespace LinkWedges
open Classical
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
variable {c : Finset α → κ} {X Q : Finset α}

theorem samePairs_quartet_fiber (hQ : Q ∈ X.powersetCard 4) :
    samePairs c Q 4=(samePairs c X 4).filter (fun p => support p=Q) := by
  ext p
  constructor
  · intro hp
    have h := mem_samePairs.mp hp
    have sub := support_subset (fun T ht => (h.1 T ht).1)
    exact mem_filter.mpr ⟨samePairs_mono (mem_powersetCard.mp hQ).1 4 hp,
      eq_of_subset_of_card_le sub (by rw [h.2.2.2,(mem_powersetCard.mp hQ).2])⟩
  · intro hp
    obtain ⟨hm,e⟩ := mem_filter.mp hp
    exact localize_pair hm (le_of_eq e)

theorem quartet_surplus :
    (∑ Q ∈ X.powersetCard 4, ((samePairs c Q 4).card-1)) =
      (samePairs c X 4).card-(poor4 c X).card := by
  have maps (p) (hp : p ∈ samePairs c X 4) : support p ∈ X.powersetCard 4 := by
    have h := mem_samePairs.mp hp
    exact mem_powersetCard.mpr ⟨support_subset (fun T ht => (h.1 T ht).1),h.2.2.2⟩
  have sub : poor4 c X ⊆ X.powersetCard 4 := by
    intro Q h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact maps p hp
  have eqsum : ∑ Q ∈ X.powersetCard 4, (samePairs c Q 4).card = (samePairs c X 4).card := by
    rw [card_eq_sum_card_fiberwise maps]
    exact sum_congr rfl fun Q hQ => congrArg card (samePairs_quartet_fiber hQ)
  have hi : ∑ Q ∈ X.powersetCard 4, (if Q ∈ poor4 c X then 1 else 0) = (poor4 c X).card := by
    rw [←card_filter]
    congr 1
    ext q
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => sub h
  have each (Q) (hQ : Q ∈ X.powersetCard 4) :
      ((samePairs c Q 4).card-1)+(if Q ∈ poor4 c X then 1 else 0)=(samePairs c Q 4).card := by
    have equiv : Q ∈ poor4 c X ↔ (samePairs c Q 4).Nonempty := by
      rw [samePairs_quartet_fiber hQ,filter_nonempty_iff]
      exact mem_image
    by_cases h : Q ∈ poor4 c X
    · have hp := card_pos.mpr (equiv.mp h)
      simp only [if_pos h]
      omega
    · have hz := not_nonempty_iff_eq_empty.mp (fun ne => h (equiv.mpr ne))
      simp [h,hz]
  have all := sum_congr rfl each
  rw [sum_add_distrib, hi, eqsum] at all
  omega

omit [DecidableEq κ] in
theorem cycle_sum :
    (∑ Y ∈ X.powersetCard 5, (Y.filter (fun a => cycleApex c (Y.erase a) a)).card) ≤
      ∑ Q ∈ X.powersetCard 4, (X.filter (fun a => cycleApex c Q a)).card := by
  let d := fun Y : Finset α => Y.filter (fun a => cycleApex c (Y.erase a) a)
  let S := (X.powersetCard 5).sigma d
  let f (w : Σ _ : Finset α, α) := w.1.erase w.2
  have mem {w : Σ _ : Finset α, α} (hw : w ∈ S) :
      w.1 ∈ X.powersetCard 5 ∧ w.2 ∈ w.1 ∧ cycleApex c (f w) w.2 :=
    ⟨(mem_sigma.mp hw).1,(mem_filter.mp (mem_sigma.mp hw).2).1,
      (mem_filter.mp (mem_sigma.mp hw).2).2⟩
  have maps (w) (hw : w ∈ S) : f w ∈ X.powersetCard 4 := by
    obtain ⟨hY,ha,_⟩ := mem hw
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans (mem_powersetCard.mp hY).1,
      by simp [f,card_erase_of_mem ha,(mem_powersetCard.mp hY).2]⟩
  change (∑ Y ∈ X.powersetCard 5, (d Y).card) ≤ _
  rw [← card_sigma,show (X.powersetCard 5).sigma d=S by rfl, card_eq_sum_card_fiberwise maps]
  apply sum_le_sum
  intro Q hQ
  apply card_le_card_of_injOn (fun w : Σ _ : Finset α, α => w.2)
  · intro w hw
    obtain ⟨ms,e⟩ := mem_filter.mp hw
    obtain ⟨hY,ha,cy⟩ := mem ms
    exact mem_filter.mpr ⟨(mem_powersetCard.mp hY).1 ha,e ▸ cy⟩
  · rintro ⟨Y,a⟩ hw ⟨Z,b⟩ hz h
    change a=b at h
    subst b
    obtain ⟨ms,e⟩ := mem_filter.mp hw
    obtain ⟨ns,g⟩ := mem_filter.mp hz
    have m : a ∈ Y := (mem ms).2.1
    have n : a ∈ Z := (mem ns).2.1
    change Y.erase a=Q at e
    change Z.erase a=Q at g
    have eq : Y=Z := (insert_erase m).symm.trans ((congrArg (insert a) (e.trans g.symm)).trans (insert_erase n))
    subst Z
    rfl

end LinkWedges
