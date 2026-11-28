import HostDefs

namespace Rank142.Seven

theorem exists_inter_bit {h f : BitVec 35} (hh : h &&& f ≠ 0) :
    ∃ i : Fin 35, h.getLsbD i.val = true ∧ f.getLsbD i.val = true := by
  by_contra! hn
  apply hh
  apply mask_ext
  intro i
  rw [BitVec.getLsbD_and]
  rw [show (0 : BitVec 35).getLsbD i.val = false from (by decide +kernel : ∀ j : Fin 35, (0 : BitVec 35).getLsbD j.val = false) i]
  cases hh : h.getLsbD i.val with
  | false => rfl
  | true =>
    cases v : f.getLsbD i.val with
    | false => rfl
    | true => exact (hn i hh v).elim

theorem hit5_of_ordered (v : Fin 5 → ℕ) (i j k : Fin 5) (hij : i < j) (hjk : j < k)
    (he : v i + v k = 2 * v j) : hit5 (v 0) (v 1) (v 2) (v 3) (v 4) = true := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.lt_def] at hij hjk
  all_goals simp only [hit5, Bool.or_eq_true, beq_iff_eq]
  all_goals solve_by_elim (maxDepth := 12) only [Or.inl, Or.inr, he]

theorem hit5_of_mask (w : Fin 7 → ℕ) (h f : BitVec 35) (s : Fin 5 → Fin 7)
    (hf : h &&& f ≠ 0)
    (hap : ∀ i : Fin 35, h.getLsbD i.val = true →
      w (triple i).1 + w (triple i).2.2 = 2 * w (triple i).2.1)
    (hs : ∀ i : Fin 35, f.getLsbD i.val = true →
      ∃ a b c : Fin 5, a < b ∧ b < c ∧ triple i = (s a, s b, s c)) :
    hit5 (w (s 0)) (w (s 1)) (w (s 2)) (w (s 3)) (w (s 4)) = true := by
  obtain ⟨i, hi, hfi⟩ := exists_inter_bit hf
  obtain ⟨a,b,c,hab,hbc,ht⟩ := hs i hfi
  apply hit5_of_ordered (fun j => w (s j)) a b c hab hbc
  simpa [ht] using hap i hi

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem covered_tests (w : Fin 7 → ℕ) (h : BitVec 35) (hw : w 0 = 0)
    (hap : ∀ i : Fin 35, h.getLsbD i.val = true →
      w (triple i).1 + w (triple i).2.2 = 2 * w (triple i).2.1)
    (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) :
    test4 (w 1) (w 2) (w 3) (w 4) = true ∧
    test5 (w 1) (w 2) (w 3) (w 4) (w 5) = true ∧
    test6 (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) = true := by
  have h0 : hit5 (w 0) (w 1) (w 2) (w 3) (w 4) = true := hit5_of_mask w h 34177639 ![0, 1, 2, 3, 4] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h1 : hit5 (w 0) (w 1) (w 2) (w 3) (w 5) = true := hit5_of_mask w h 68322475 ![0, 1, 2, 3, 5] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h2 : hit5 (w 0) (w 1) (w 2) (w 3) (w 6) = true := hit5_of_mask w h 136612147 ![0, 1, 2, 3, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h3 : hit5 (w 0) (w 1) (w 2) (w 4) (w 5) = true := hit5_of_mask w h 272830669 ![0, 1, 2, 4, 5] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h4 : hit5 (w 0) (w 1) (w 2) (w 4) (w 6) = true := hit5_of_mask w h 545595733 ![0, 1, 2, 4, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h5 : hit5 (w 0) (w 1) (w 2) (w 5) (w 6) = true := hit5_of_mask w h 1090929049 ![0, 1, 2, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h6 : hit5 (w 0) (w 1) (w 3) (w 4) (w 5) = true := hit5_of_mask w h 2153256462 ![0, 1, 3, 4, 5] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h7 : hit5 (w 0) (w 1) (w 3) (w 4) (w 6) = true := hit5_of_mask w h 4305988118 ![0, 1, 3, 4, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h8 : hit5 (w 0) (w 1) (w 3) (w 5) (w 6) = true := hit5_of_mask w h 8609877018 ![0, 1, 3, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h9 : hit5 (w 0) (w 1) (w 4) (w 5) (w 6) = true := hit5_of_mask w h 17209258012 ![0, 1, 4, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h10 : hit5 (w 0) (w 2) (w 3) (w 4) (w 5) = true := hit5_of_mask w h 2516588256 ![0, 2, 3, 4, 5] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h11 : hit5 (w 0) (w 2) (w 3) (w 4) (w 6) = true := hit5_of_mask w h 4999621472 ![0, 2, 3, 4, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h12 : hit5 (w 0) (w 2) (w 3) (w 5) (w 6) = true := hit5_of_mask w h 9865022880 ![0, 2, 3, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h13 : hit5 (w 0) (w 2) (w 4) (w 5) (w 6) = true := hit5_of_mask w h 19058946496 ![0, 2, 4, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h14 : hit5 (w 0) (w 3) (w 4) (w 5) (w 6) = true := hit5_of_mask w h 32212286976 ![0, 3, 4, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h15 : hit5 (w 1) (w 2) (w 3) (w 4) (w 5) = true := hit5_of_mask w h 2522578944 ![1, 2, 3, 4, 5] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h16 : hit5 (w 1) (w 2) (w 3) (w 4) (w 6) = true := hit5_of_mask w h 5010980864 ![1, 2, 3, 4, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h17 : hit5 (w 1) (w 2) (w 3) (w 5) (w 6) = true := hit5_of_mask w h 9885351936 ![1, 2, 3, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h18 : hit5 (w 1) (w 2) (w 4) (w 5) (w 6) = true := hit5_of_mask w h 19088736256 ![1, 2, 4, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h19 : hit5 (w 1) (w 3) (w 4) (w 5) (w 6) = true := hit5_of_mask w h 32245284864 ![1, 3, 4, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  have h20 : hit5 (w 2) (w 3) (w 4) (w 5) (w 6) = true := hit5_of_mask w h 34326183936 ![2, 3, 4, 5, 6] (hc _ (by decide +kernel)) hap (by decide +kernel)
  rw [hw] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [test4, test5, test6, Bool.and_eq_true]
  simp_all only [and_self]

end Rank142.Seven
