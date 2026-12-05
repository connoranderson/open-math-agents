import Mathlib
namespace HyperbolaTen
open Finset

abbrev Idx := Fin 5 × Bool
def sqVal : Fin 5 → ℚ := ![10/9,3/2,3,6/5,7/2]
def qh (x : ℚ) := x+1/x
def label (t : Finset Idx) := qh (∏ i ∈ t,sqVal i.1)+∑ i ∈ t,qh (sqVal i.1)

private lemma finite_obstruction_aux :
    ((univ : Finset Idx).powersetCard 5).filter
      (fun s => 10 ≤ ((s.powersetCard 3).image label).card) = ∅ := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem five_obstruction {s : Finset Idx} (hs : s.card=5) :
    ∃ t ∈ s.powersetCard 3, ∃ u ∈ s.powersetCard 3, t≠u ∧ label t=label u := by
  have few : ((s.powersetCard 3).image label).card<10 := by
    by_contra! h
    have mem : s∈((univ : Finset Idx).powersetCard 5).filter
      (fun b => 10 ≤ ((b.powersetCard 3).image label).card) :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,h⟩
    rw [finite_obstruction_aux] at mem
    exact notMem_empty _ mem
  by_contra! no
  have one : Set.InjOn label (s.powersetCard 3) := by
    intro t ht u hu eq
    by_contra distinct
    exact no t ht u hu distinct eq
  rw [Finset.card_image_iff.mpr one,Finset.card_powersetCard,hs] at few
  norm_num [Nat.choose] at few

end HyperbolaTen
