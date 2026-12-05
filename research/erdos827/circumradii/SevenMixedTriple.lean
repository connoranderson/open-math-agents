import SevenMixedPool
/-! Definitions for the seven-parameter comparison. -/

open Finset
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]

/-- Three eligible singleton deletions of an eight-label pool with five singletons
cost at least six signed rainbow sets in total. -/
theorem score_three (G : Finset (Finset α)) (S D E : Finset α) (five : ∀Y∈G,Y.card=5)
    (sing : (S\D).card=5) (sub : E ⊆ S\D) (eligible : ∀ z∈E,∃Y∈G,Y⊆S.erase z) :
    2*E.card ≤ score G S D := by
  classical
  have cover (z : α) (hz : z∈E) :
      1 ≤ ∑Y∈G, if Y⊆S ∧ z∉Y then 1 else 0 := by
    obtain ⟨Y,hy,ys⟩ := eligible z hz
    have ok := subset_erase.mp ys
    simpa only [if_pos ok] using (single_le_sum (f:=fun Y : Finset α => if Y⊆S ∧ z∉Y then 1 else 0)
      (fun _ _ => Nat.zero_le _) hy)
  calc
    _ = 2 * (∑ _z∈E,1) := by simp
    _ ≤ 2 * (∑ z∈E,∑Y∈G, if Y⊆S ∧ z∉Y then 1 else 0) :=
      Nat.mul_le_mul_left 2 (sum_le_sum cover)
    _ = ∑ Y∈G, 2*(∑z∈E,if Y⊆S ∧ z∉Y then 1 else 0) := by rw [sum_comm,Finset.mul_sum]
    _ ≤ score G S D := by
      apply sum_le_sum
      intro Y hY
      by_cases ys : Y⊆S
      · have incl : E\Y ⊆ (S\D)\(Y\D) := by
          intro z hz
          exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hz).1,fun hy => (mem_sdiff.mp hz).2 (mem_sdiff.mp hy).1⟩
        have ysd : Y\D ⊆ S\D := by intro z hz; exact mem_sdiff.mpr ⟨ys (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
        have b := card_le_card incl
        rw [card_sdiff_of_subset ysd,sing] at b
        have split := card_sdiff_add_card_inter Y D
        rw [five _ hY] at split
        have size : (E\Y).card ≤ (Y∩D).card := by omega
        have pow2 (k : ℕ) : 2*k ≤ 2^k := by
          induction k with
          | zero => decide
          | succ k ih =>
            cases k with
            | zero => decide
            | succ k => rw [pow_succ]; omega
        have mask : E.filter (·∉Y)=E\Y := by ext;simp
        simpa [ys,sum_ite,mask] using (Nat.mul_le_mul_left 2 size).trans (pow2 _)
      · simp [ys]

theorem floor_special (q : Fin 4 → ℕ) (j : Fin 4) (nz : j≠0)
    (sz : (∑i,q i)=8) (hd : q 0=3) (hj : q j=3)
    (safe : SafeCounts (dec q j 2) (dec q j 3)) : Floor α q 6 := by
  intro G S c five cover cards
  have szS := sum_cell_cards S c
  simp_rw [cards] at szS
  have hi : cell S c 0⊆S := filter_subset _ _
  have eq : (S\cell S c 0).card=5 := by rw [card_sdiff_of_subset hi,cards,hd,←szS,sz]
  have sub : cell S c j⊆S\cell S c 0 := by
    intro z hz
    have zc := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨zc.1,fun bad => nz (zc.2.symm.trans (mem_filter.mp bad).2)⟩
  have elig (z : α) (hz : z∈cell S c j) : ∃Y∈G,Y⊆S.erase z := by
    have zc : z∈S ∧ c z=j := mem_filter.mp hz
    apply cover _ (erase_subset _ _)
    refine Or.inr ⟨by rw [card_erase_of_mem zc.1,←szS,sz],?_⟩
    rw [erase_card _ _ zc.1,erase_card _ _ zc.1,zc.2]
    simpa only [cards] using safe
  have h := score_three G S (cell S c 0) (cell S c j) five eq sub elig
  simpa only [cards,hj] using h

end SharpHyperbola.Mixed
