import SharpOrderedModels
import SevenPointSupports

/-! Interpret seven-point bit masks as midpoint relations on real supports. -/

namespace Rank142.Seven

open Finset

def hitFive (h : BitVec 35) : Prop :=
  ∀ S : Finset (Fin 7), S.card=5 → ∃ i : Fin 35,
    (triple i).1∈S ∧ (triple i).2.1∈S ∧ (triple i).2.2∈S ∧ h.getLsbD i.val=true

theorem compressed_mask (x : Fin 7→ℝ) (hx : StrictMono x) :
    ∃ w : Fin 7→Fin 33, StrictMono w ∧ (w 0).val=0 ∧
      ∀ i : Fin 35, (actualMask x).getLsbD i.val = true →
      (w (triple i).1).val+(w (triple i).2.2).val=2*(w (triple i).2.1).val := by
  obtain ⟨z,hz,hzero,hb,he⟩ := Rank142.compress_pair_sums 5 x hx
  have h0 (i) : 0≤z i := hzero ▸ hz.monotone (Fin.zero_le i)
  let w (i : Fin 7) : Fin 33 := ⟨(z i).toNat, by have := hb i; norm_num at this; omega⟩
  have we (i) : ((w i).val:ℤ)=z i := Int.toNat_of_nonneg (h0 i)
  refine ⟨w,fun i j hij => ?_,by change (z 0).toNat=0; simp [hzero],?_⟩
  · have hi := hz hij
    rw [←we i,←we j] at hi
    exact_mod_cast hi
  · intro i hi
    have hm := (actualMask_bit_iff x i).mp hi
    have hx' : x (triple i).1 + x (triple i).2.2 = x (triple i).2.1 + x (triple i).2.1 := by
      simpa only [edge,two_mul] using hm
    have hh := he _ _ _ _ hx'
    rw [←we,←we,←we] at hh
    rw [two_mul]
    exact_mod_cast hh

/-- Interpretation of a valid seven-point rank-four inequality. -/
theorem rank_four_iff_hits (x : Fin 7→ℝ) :
    (∀ S : Finset (Fin 7), (∀ i : Fin 35, (triple i).1∈S →
        (triple i).2.1∈S → (triple i).2.2∈S → ¬ edge x i) → S.card ≤ 4)
        ↔ hitFive (actualMask x) := by
  classical
  constructor
  · intro h S hs
    by_contra! hn
    have hb := h S (fun i ha hm hc he => by
      have bit := (actualMask_bit_iff x i).mpr he
      simpa [bit] using hn i ha hm hc)
    omega
  · intro h S hs
    by_contra! hn
    obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (s:=S) (show 5≤S.card by omega)
    obtain ⟨i,ha,hm,hc,hi⟩ := h T hT
    exact hs i (hTS ha) (hTS hm) (hTS hc) ((actualMask_bit_iff x i).mp hi)

end Rank142.Seven
