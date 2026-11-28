import HostDefs

namespace Rank142.Seven

theorem host_accept (a b c d e f : ℕ)
    (h : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f ≤ 32)
    (ht4 : test4 a b c d = true) (ht5 : test5 a b c d e = true)
    (ht6 : test6 a b c d e f = true) (ok : check1 = true) :
    pointMask a b c d e f ∈ profiles := by
  obtain ⟨ha,hb,hc,hd,he,hf,hl⟩ := h
  have next {P : ℕ → Bool} {lo count x : ℕ} (ha : (List.range' lo count).all P = true)
      (hx : lo ≤ x ∧ x < lo + count) : P x = true :=
    List.all_eq_true.mp ha x (List.mem_range'_1.mpr hx)
  have h2 : check2 a = true := next (P := fun z => check2 z) ok (by omega)
  have h3 : check3 a b = true := next (P := fun z => check3 a z) h2 (by omega)
  have h4 : check4 a b c = true := next (P := fun z => check4 a b z) h3 (by omega)
  have h5 := next (P := fun z => (!test4 a b c z) || check5 a b c z) (x := d) h4 (by omega)
  simp only [ht4, Bool.not_true, Bool.false_or] at h5
  have h6 := next (P := fun z => (!test5 a b c d z) || check6 a b c d z) (x := e) h5 (by omega)
  simp only [ht5, Bool.not_true, Bool.false_or] at h6
  have hp := next (P := fun z => (!test6 a b c d e z) || profileOK (pointMask a b c d e z))
    (x := f) h6 (by omega)
  exact profileOK_mem _ (by simpa only [ht6, Bool.not_true, Bool.false_or] using hp)

theorem host_submask (w : Fin 7 → ℕ) (h : BitVec 35) (hw : w 0 = 0)
    (hap : ∀ i : Fin 35, h.getLsbD i.val = true →
      w (triple i).1 + w (triple i).2.2 = 2 * w (triple i).2.1) :
    h &&& pointMask (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) = h := by
  have hev : w = ![0,w 1,w 2,w 3,w 4,w 5,w 6] := by
    funext j; fin_cases j <;> first | exact hw | rfl
  apply submask_iff.mpr
  intro i hi
  have hh := hap i hi
  rw [hev] at hh
  rw [pointMask, BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> exact beq_iff_eq.mpr hh

end Rank142.Seven
