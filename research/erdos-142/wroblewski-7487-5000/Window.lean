import RefAll
import HeightCheck
namespace Erdos142Lift
open Erdos142Nroot Erdos142Centered

theorem expand_width {k v w : ℕ} (h : Pack k v) (hle : v≤w) : Pack k w := by
  obtain ⟨A,ha,hs,hf⟩ := h
  exact ⟨A,ha,fun x hx => (hs x hx).trans hle,hf⟩

theorem window (H : List ℕ) (hs : H.IsChain (·<·)) (hf : ThreeAPFree (H.toFinset : Set ℕ))
    (lo hi k : ℕ) (hc : (H.filter (fun x => decide (lo≤x ∧ x≤hi))).length=k) : Pack k (hi-lo) := by
  classical
  let S := H.filter (fun x => decide (lo≤x ∧ x≤hi))
  have mem {x : ℕ} (hx : x∈S.toFinset) : x∈H.toFinset ∧ lo≤x ∧ x≤hi := by
    have hu := List.mem_filter.mp (List.mem_toFinset.mp hx : x∈H.filter _)
    exact ⟨List.mem_toFinset.mpr hu.1,of_decide_eq_true hu.2⟩
  have inj : Set.InjOn (fun x : ℕ => x-lo) S.toFinset := by
    intro x hx y hy eq
    change x-lo=y-lo at eq
    have h₁ := (mem hx).2.1
    have h₂ := (mem hy).2.1
    omega
  have card : S.toFinset.card=k := by
    have nd := (List.sortedLT_iff_isChain.mpr hs).nodup
    exact (List.toFinset_card_of_nodup (nd.filter _)).trans hc
  refine ⟨S.toFinset.image (fun x => x-lo), (Finset.card_image_of_injOn inj).trans card, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.sub_le_sub_right (mem ha).2.2 lo
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨aa,al,_⟩ := mem ha
    obtain ⟨bb,bl,_⟩ := mem hb
    obtain ⟨cc,cl,_⟩ := mem hc
    change (a-lo)+(c-lo)=(b-lo)+(b-lo) at eq
    exact congrArg (fun t => t-lo) (hf aa bb cc (by omega))
end Erdos142Lift
