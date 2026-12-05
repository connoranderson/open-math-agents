import SevenMixedPool
/-! With a single undoubled label, one pentad avoids it and two further pentads are needed. -/
open Finset
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]

theorem one_single_score (G : Finset (Finset α)) (S : Finset α) {z : α} (zS : z∈S)
    (size : S.card=8) (five : ∀Y∈G,Y.card=5) (hit : ∀x∈S,∃Y∈G,Y⊆S.erase x) :
    64 ≤ score G S (S.erase z) := by
  have hit' (x : α) (hx : x∈S) : 1 ≤ score G (S.erase x) ∅ := by
    obtain ⟨Y,hy,ys⟩ := hit x hx
    simpa using score_simple G (S.erase x) ∅ Y hy ys
  have bound := sum_le_sum hit'
  rw [score_delete _ five,size] at bound
  have three : 3 ≤ score G S ∅ := by
    simp only [sum_const,nsmul_eq_mul,mul_one,size] at bound
    omega
  have one := hit' z zS
  have split : score G S (S.erase z)=16*(score G S ∅+score G (S.erase z) ∅) := by
    unfold score
    rw [←sum_add_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro Y hY
    by_cases ys : Y⊆S
    · by_cases zy : z∈Y
      · simp [ys,subset_erase,zy,inter_erase,inter_eq_left.mpr ys,card_erase_of_mem zy,five _ hY]
      · simp [ys,subset_erase,zy,inter_erase,inter_eq_left.mpr ys,five _ hY]
    · simp [ys,subset_erase]
  omega

theorem floor4_one {d p n : ℕ} (d7 : d=7) (solo : p+n=1) : Floor α ![d,0,p,n] 64 := by
  intro G S c five cover cards
  have total := sum_cell_cards S c
  simp [cards,Fin.sum_univ_four] at total
  have sz : S.card=8 := by omega
  have ds : cell S c 0⊆S := filter_subset _ _
  have dr : (cell S c 0).card=7 := (cards 0).trans d7
  have one : (S\cell S c 0).card=1 := by rw [card_sdiff_of_subset ds,sz,dr]
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have zmem : z∈S\cell S c 0 := eq ▸ mem_singleton_self _
  have D : cell S c 0=S.erase z := by
    ext x
    constructor
    · intro h
      refine mem_erase.mpr ⟨?_,ds h⟩
      exact fun a => (mem_sdiff.mp zmem).2 (a ▸ h)
    · intro h
      by_contra bad
      have xt : x∈S\cell S c 0 := mem_sdiff.mpr ⟨(mem_erase.mp h).2,bad⟩
      exact (mem_erase.mp h).1 (mem_singleton.mp (eq ▸ xt))
  rw [D]
  apply one_single_score G S (mem_sdiff.mp zmem).1 sz five
  intro x hx
  apply cover _ (erase_subset _ _)
  apply Or.inr
  refine ⟨by rw [card_erase_of_mem hx,sz],Or.inr (Or.inr ⟨?_,?_⟩)⟩
  · rw [cell_erase]
    have le := card_le_card (erase_subset x (cell S c 2))
    have cnt : (cell S c 2).card=p := cards 2
    omega
  · rw [cell_erase]
    have le := card_le_card (erase_subset x (cell S c 3))
    have cnt : (cell S c 3).card=n := cards 3
    omega

end SharpHyperbola.Mixed
