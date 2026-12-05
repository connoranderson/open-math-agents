import NineCutGroups
import NineCutLoss

/-! The global degree-six neighborhood inequality from a nine-vertex Johnson cut estimate. -/

open Finset
namespace Erdos827Bound
open NineCut
variable {α : Type*} [DecidableEq α]

private theorem charge_symm (A B : Finset α) :
    charge A B+charge B A ≤ (A\B).card+(B\A).card := by
  by_cases e : A=B
  · subst B
    simp [charge]
  have nz : (A\B).card≠0 ∨ (B\A).card≠0 := by
    by_contra! h
    obtain ⟨ab,ba⟩ := h
    exact e (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ab))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ba)))
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  by_cases a : A.card=9 <;> by_cases b : B.card=9 <;> simp [charge,e,Ne.symm e,a,b] <;> omega

private theorem symmetric_sum {β : Type*} (I : Finset β) (f g : β → β → ℕ)
    (h : ∀ T U, f T U+f U T ≤ g T U+g U T) :
    (∑ T∈I, ∑ U∈I, f T U) ≤ ∑ T∈I, ∑ U∈I, g T U := by
  have hh := sum_le_sum (s:=I) fun T _ => sum_le_sum (s:=I) fun U _ => h T U
  simp only [sum_add_distrib] at hh
  have a : (∑ T∈I, ∑ U∈I,f U T) = (∑ T∈I, ∑ U∈I, f T U) := sum_comm
  have b : (∑ T∈I, ∑ U∈I,g U T) = (∑ T∈I, ∑ U∈I, g T U) := sum_comm
  omega

/-- A local expansion bound for the degree-six classes yields a global
lower bound for the deficit in the four-set shadow. -/
theorem degree_six_cut_bound {X : Finset α} {F : Finset (Finset α)}
    (hf : F ⊆ X.powersetCard 4)
    (good : ∀ B∈X.powersetCard 9, 18 ≤ (B.powersetCard 4 \ F).card)
    (expansion : ∀ (B : Finset α), B.card=9 → ∀ A ⊆ B.powersetCard 3,
      18 ≤ ((B.powersetCard 4).filter (fun Q => ∀ T∈Q.powersetCard 3, T∉A)).card →
      108*A.card ≤ 29*(∑ T∈A, (((B.powersetCard 3)\A).filter
        (fun U => (T∩U).card=2)).card)) :
    108*shadowN6 X F ≤ 29*shadowDelta X F := by
  have localEstimate (B) (hB : B ∈ X.powersetCard 9) :
      108*(group X F B).card ≤ 29*∑ T∈group X F B, outgoing X F T := by
    have h9 := mem_powersetCard.mp hB
    have est :=  expansion B h9.2 (group X F B) (filter_subset ..)
      ((good B hB).trans (card_le_card (group_avoids_good X)))
    exact est.trans (Nat.mul_le_mul_left 29 (sum_le_sum fun T hT => group_cut_le hB hT))
  have total :=  sum_le_sum localEstimate
  rw [←mul_sum,←mul_sum,sum_groups hf] at total
  have partition : (∑ B∈X.powersetCard 9,(group X F B).card) = shadowN6 X F := by
    simpa [shadowN6,six] using sum_groups hf (fun _ => 1)
  rw [partition] at total
  apply total.trans (Nat.mul_le_mul_left 29 _)
  rw [←directed_cut_identity hf]
  refine (sum_outgoing hf).trans (sum_le_sum fun Q _ => ?_)
  exact symmetric_sum (Q.powersetCard 3)
    (fun T U => charge (block X F T) (block X F U)) (fun T U => (block X F T\block X F U).card)
    (fun T U => charge_symm _ _)

end Erdos827Bound
