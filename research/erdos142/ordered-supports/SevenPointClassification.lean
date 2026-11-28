import HostSemantic
import FiniteHost

namespace Rank142.Seven
open Finset

private theorem ray_cover_index :
    ∀ p ∈ Rank142.isolatedRays, 0 < p 6 ∧
      ∀ S ∈ (univ : Finset (Fin 7)).powersetCard 5, ∃ i : Fin 35,
        (triple i).1 ∈ S ∧ (triple i).2.1 ∈ S ∧ (triple i).2.2 ∈ S ∧
        p (triple i).1 + p (triple i).2.2 = 2 * p (triple i).2.1 := by
  decide +kernel

/-- An increasing support has independence number at most four exactly when its
midpoint equations include an ordered prism chart or it is an affine copy of an
exceptional ray. The tables occur in the companion SevenPointSupports file. -/
theorem seven_point_classification (x : Fin 7 → ℝ) (hx : StrictMono x) :
    (∀ S : Finset (Fin 7), (∀ i : Fin 35, (triple i).1∈S →
        (triple i).2.1∈S → (triple i).2.2∈S → ¬ edge x i) → S.card ≤ 4) ↔
    (∃ c ∈ prismCharts, ∀ e ∈ c, edge x e) ∨
    (∃ p ∈ Rank142.isolatedRays, ∀ j : Fin 7,
      (p 6 : ℝ) * (x j - x 0) = (p j : ℝ) * (x 6 - x 0)) := by
  rw [rank_four_iff_hits]
  constructor
  · intro h
    obtain ⟨w,hm,h0,he⟩ := compressed_mask x hx
    obtain ⟨t,ht,hs⟩ := finite_host w (actualMask x) (Fin.ext h0) hm he (hitFive_masks h)
    exact classify_template x ht hs
  · intro h S hS
    have hS' := mem_powersetCard.mpr ⟨subset_univ S,hS⟩
    rcases h with ⟨c,hc,hx'⟩ | ⟨p,hp,hr⟩
    · obtain ⟨i,hi,ha,hb,hd⟩ := five_cover_prisms c hc S hS'
      exact ⟨i,ha,hb,hd,(actualMask_bit_iff x i).mpr (hx' i hi)⟩
    · obtain ⟨hp6,hcov⟩ := ray_cover_index p hp
      obtain ⟨i,ha,hb,hd,he⟩ := hcov S hS'
      refine ⟨i,ha,hb,hd,(actualMask_bit_iff x i).mpr ?_⟩
      have he' : (p (triple i).1 : ℝ) + (p (triple i).2.2 : ℝ) =
          2 * (p (triple i).2.1 : ℝ) := by exact_mod_cast he
      have hz : (p 6 : ℝ) * (x (triple i).1 + x (triple i).2.2 - 2*x (triple i).2.1) = 0 := by
        linear_combination (hr (triple i).1) + (hr (triple i).2.2) - 2*(hr (triple i).2.1) +
          (x 6 - x 0)*he'
      have hp6' : (0:ℝ) < p 6 := by exact_mod_cast hp6
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp6'))

end Rank142.Seven
