import Mathlib

/-! Weighted counts of five-element magnitude sets and their two deletion identities. -/
open Finset
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]

def score (G : Finset (Finset α)) (S D : Finset α) : ℕ :=
  ∑ T∈G, if T⊆S then 2^(T∩D).card else 0

theorem score_delete (G : Finset (Finset α)) (five : ∀ T∈G,T.card=5) (S D : Finset α) :
    (∑ z∈S,score G (S.erase z) D) = (S.card-5)*score G S D := by
  unfold score
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro T ht
  by_cases sub : T⊆S
  · simp only [subset_erase,sub,true_and,if_true]
    rw [sum_ite]
    have mask : S.filter (· ∉ T)=S\T := by ext z;simp
    simp [mask,card_sdiff_of_subset sub,five T ht]
  · simp [subset_erase,sub]

theorem score_unmark (G : Finset (Finset α)) (S D : Finset α) {z : α} (hz : z∈D) :
    2*score G S (D.erase z) = score G S D + score G (S.erase z) D := by
  unfold score
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases sub : T⊆S
  · by_cases mem : z∈T
    · have h := mem_inter.mpr ⟨mem,hz⟩
      have sz := card_pos.mpr (show (T∩D).Nonempty from ⟨z,h⟩)
      simp only [sub,subset_erase,mem,not_true_eq_false,and_false,if_false,if_true,add_zero,
        inter_erase,card_erase_of_mem h]
      rw [mul_comm,← pow_succ]
      congr 1
      omega
    · simp [sub,subset_erase,mem,inter_erase,two_mul]
  · simp [sub,subset_erase]

theorem score_simple (G : Finset (Finset α)) (S D Y : Finset α) (g : Y∈G) (ys : Y⊆S) :
    2^(Y∩D).card ≤ score G S D := by
  simpa only [score,ys,if_true] using
    (single_le_sum (f:=fun T : Finset α => if T⊆S then 2^(T∩D).card else 0) (fun _ _ => Nat.zero_le _) g)

end SharpHyperbola.Mixed
