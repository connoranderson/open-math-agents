import AllSizesCore
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

namespace Erdos142Nroot
open Finset

/-- A nonconstant progression of length at least three contains its first three terms. -/
theorem progression_free_from_three {A : Set ℕ} (hf : ThreeAPFree A) {k : ℕ} (hk : 3≤k) :
    A.IsAPOfLengthFree k := by
  intro t hsub hAP
  exfalso
  obtain ⟨a,d,hs,he⟩ := hAP
  have inside (i : ℕ) (hi : i<k) : a+i*d ∈ A := by
    apply hsub
    rw [he]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have h0 := inside 0 (by omega)
  have h1 := inside 1 (by omega)
  have h2 := inside 2 (by omega)
  have hit := hf h0 h1 h2 (by omega)
  have hd : d=0 := by omega
  subst d
  have hh : t={a} := by
    rw [he]
    ext x
    constructor
    · rintro ⟨i,_,rfl⟩
      simp
    · rintro rfl
      exact ⟨0,by exact_mod_cast (show 0<k by omega),by simp⟩
  change t.encard = k at hs
  rw [hh,Set.encard_singleton] at hs
  have bad : (1:ℕ)=k := by exact_mod_cast hs
  omega

/-- An interval witness yields the requested lower bound on the event's extremal function. -/
theorem RootBound.event_lower {n N k : ℕ} (h : RootBound n) (hk : 3≤k) (size : n^3≤N^2) :
    n≤Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A,hc,hw,hf⟩ := h.one_based
  have sub : A⊆Icc 1 N := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hw x hx
    refine mem_Icc.mpr ⟨hlo,?_⟩
    by_contra! hbad
    nlinarith only [hhi,size,Nat.mul_self_lt_mul_self hbad]
  unfold Set.IsAPOfLengthFree.maxCard
  rw [← hc]
  refine le_csSup ?_ ⟨A,sub,progression_free_from_three hf hk,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨B,hB,_,rfl⟩
  exact card_le_card hB

end Erdos142Nroot

#print axioms Erdos142Nroot.RootBound.event_lower
