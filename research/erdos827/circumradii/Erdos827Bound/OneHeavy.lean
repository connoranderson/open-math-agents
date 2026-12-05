import Erdos827Bound.OfficialExcess

/-! A single heavy radius at each apex puts the official excess at most 31968. -/
open Classical Finset EuclideanGeometry Erdos827 CircumradiusColour RectangularCircumradii

namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

omit [DecidableEq α] in
private theorem one_large_fiber (V : Finset α) (c : α → κ)
    (small : ∀r, (V.filter (fun z => c z=r)).card≤36)
    (unique : ∀r s, 13≤(V.filter (fun z => c z=r)).card → 13≤(V.filter (fun z => c z=s)).card → r=s) :
    (∑ t∈V, ((V.filter (fun z => c z=c t)).card-12)) ≤ 864 := by
  classical
  let f := fun t => (V.filter (fun z => c z=c t)).card-12
  by_cases h : ∃r,(13:ℕ)≤(V.filter (fun z => c z=r)).card
  · obtain ⟨r,hr⟩ := h
    let W := V.filter (fun z => c z=r)
    have zero : ∀t∈V,t∉W → f t=0 := by
      intro t ht hn
      have ne : c t≠r := fun he => hn (mem_filter.mpr ⟨ht,he⟩)
      have lt : (V.filter (fun z => c z=c t)).card<13 := by
        by_contra! hl
        exact ne (unique _ _ hl hr)
      exact Nat.sub_eq_zero_of_le (by omega)
    have hw : W.card≤36 := small r
    calc (∑t∈V,f t) = ∑t∈W,f t := (sum_subset (filter_subset _ _) zero).symm
         _ ≤ ∑ _t∈W,24 := sum_le_sum fun t _ => by have h' := small (c t);dsimp [f];omega
         _ ≤ 864 := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id];omega
  · push Not at h
    have nz : ∀t∈V,f t=0 := fun t _ => Nat.sub_eq_zero_of_le (by have ht := h (c t);omega)
    change (∑t∈V,f t)≤864
    rw [sum_eq_zero nz]
    decide

noncomputable def fanPairs (X : Finset Plane) (a : Plane) (r : ℝ) :=
  ((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)

theorem fanPairs_card {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane))
    {a : Plane} (ha : a∈X) (r : ℝ) : (fanPairs X a r).card =
    ((X.powersetCard 3).filter (fun T => a∈T ∧ rad T=r)).card := by
  classical
  let F := fanPairs X a r
  have eq : F.image (insert a) = (X.powersetCard 3).filter (fun T => a∈T ∧ rad T=r) := by
    ext T
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hc⟩ := mem_filter.mp hB
      obtain ⟨hBX,h2⟩ := mem_powersetCard.mp hp
      have hn : a∉B := fun hb => (notMem_erase a X) (hBX hb)
      have sub : insert a B⊆X := insert_subset ha (hBX.trans (erase_subset ..))
      have h3 : (insert a B).card=3 := by rw [card_insert_of_notMem hn,h2]
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,h3⟩,mem_insert_self ..,rad_agrees gp sub h3 hc⟩
    · intro h
      obtain ⟨ht,hT,hr⟩ := mem_filter.mp h
      obtain ⟨hs,h3⟩ := mem_powersetCard.mp ht
      apply mem_image.mpr
      refine ⟨T.erase a,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ hs,
        by rw [card_erase_of_mem hT,h3]⟩,?_⟩,insert_erase hT⟩
      rw [insert_erase hT,← hr]
      exact on_rad gp hs h3
  have inj : Set.InjOn (insert a) (↑F : Set (Finset Plane)) := by
    intro U hu V hv eq
    have notmem {B : Finset Plane} (hb : B∈F) : a∉B :=
      fun hh => (notMem_erase a X) ((mem_powersetCard.mp (mem_filter.mp hb).1).1 hh)
    simpa [erase_insert (notmem hu),erase_insert (notmem hv)] using congrArg (fun W : Finset Plane => W.erase a) eq
  rw [← eq,card_image_of_injOn inj]

/-- Bound the excess at order 37 by the number of heavy apex-radius incidences. -/
theorem excess_of_one_heavy {X : Finset Plane} (hX : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (unique : ∀ a∈X, ∀ r s : ℝ, 13≤(fanPairs X a r).card → 13≤(fanPairs X a s).card → r=s) :
    excess X ≤ 31968 := by
  classical
  rw [excess_eq_fan gp]
  unfold Erdos827Bound.apexExcess
  calc _ ≤ ∑ _a∈X,864 := by
              apply sum_le_sum
              intro a ha
              let V := (X.powersetCard 3).filter (a∈·)
              have f (k : ℝ) : V.filter (fun z => rad z=k) =
                  (X.powersetCard 3).filter (fun z => a∈z ∧ rad z=k) := by
                ext T;simp [V,and_assoc]
              have eq (T : Finset Plane) : (X.powersetCard 3).filter (fun U => a∈U ∧ rad T=rad U) =
                  V.filter (fun z => rad z=rad T) := by rw [f];simp only [eq_comm]
              simp_rw [eq]
              refine one_large_fiber V rad (fun r => ?_) (fun r s h₁ h₂ => ?_)
              · rw [f]
                have q := Erdos827Bound.fan_count_le (CircumradiusColour.cap gp) ha r
                rwa [hX] at q
              · rw [f,← fanPairs_card gp ha] at h₁ h₂
                exact unique a ha r s h₁ h₂
       _ = 31968 := by simp [hX]

end ErdosThirtySeven
