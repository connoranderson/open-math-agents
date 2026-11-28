import SevenBridge
import HostDefs

namespace Rank142.Seven
open Finset

/-- Each numerical mask recognizes the triples contained in one five-point subset. -/
theorem fiveMask_supports : ∀ f ∈ fiveMasks,
    ∃ S ∈ (univ : Finset (Fin 7)).powersetCard 5, ∀ i : Fin 35,
      f.getLsbD i.val = true ↔ (triple i).1 ∈ S ∧ (triple i).2.1 ∈ S ∧ (triple i).2.2 ∈ S := by
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
  change Fin 21 at i
  fin_cases i
  · exact ⟨{0, 1, 2, 3, 4}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 3, 5}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 3, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 4, 5}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 4, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 3, 4, 5}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 3, 4, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 3, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 1, 4, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 2, 3, 4, 5}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 2, 3, 4, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 2, 3, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 2, 4, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{0, 3, 4, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{1, 2, 3, 4, 5}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{1, 2, 3, 4, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{1, 2, 3, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{1, 2, 4, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{1, 3, 4, 5, 6}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{2, 3, 4, 5, 6}, by decide +kernel, by decide +kernel⟩

theorem hitFive_masks {h : BitVec 35} (hh : hitFive h) : ∀ f ∈ fiveMasks, h &&& f ≠ 0 := by
  intro f hf he
  obtain ⟨S,hS,hfS⟩ := fiveMask_supports f hf
  obtain ⟨i,ha,hb,hc,hi⟩ := hh S (mem_powersetCard.mp hS).2
  have hb' := (hfS i).mpr ⟨ha,hb,hc⟩
  have eqb := congrArg (fun v : BitVec 35 => v.getLsbD i.val) he
  have hzero : ∀ k : Fin 35, (0 : BitVec 35).getLsbD k.val = false := by decide +kernel
  rw [BitVec.getLsbD_and, hi, hb', hzero] at eqb
  contradiction

end Rank142.Seven
