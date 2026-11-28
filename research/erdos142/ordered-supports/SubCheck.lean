import HostDefs

namespace Rank142.Seven

inductive Cert
  | miss (f : BitVec 35)
  | hit (t : BitVec 35)
  | split (i : Fin 35) (off on : Cert)

def mark (i : Fin 35) : BitVec 35 := 1 <<< i.val

theorem mark_bit : ∀ i j : Fin 35, (mark i).getLsbD j.val = decide (i = j) := by decide +kernel

def certOK : Cert → BitVec 35 → BitVec 35 → Bool
  | .miss f, _, u => fiveMasks.contains f && ((u &&& f) == 0)
  | .hit t, l, _ => templates.contains t && ((t &&& l) == t)
  | .split i a b, l, u => certOK a l (u &&& ~~~(mark i)) && certOK b (l ||| mark i) u

theorem cert_sound (c : Cert) (l u h : BitVec 35) (ok : certOK c l u = true)
    (hl : l &&& h = l) (hu : h &&& u = h) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) :
    ∃ t ∈ templates, t &&& h = t := by
  induction c generalizing l u with
  | miss f =>
    obtain ⟨hf,he⟩ : f ∈ fiveMasks ∧ u &&& f = 0 := by simpa [certOK] using ok
    exfalso
    apply hc f hf
    apply mask_ext
    intro j
    have e := congrArg (fun w : BitVec 35 => w.getLsbD j.val) he
    rw [BitVec.getLsbD_and] at e ⊢
    rw [show (0 : BitVec 35).getLsbD j.val = false from (by decide +kernel : ∀ k : Fin 35, (0 : BitVec 35).getLsbD k.val = false) j] at e ⊢
    cases hb : h.getLsbD j.val with
    | false => rfl
    | true => rw [submask_iff.mp hu j hb] at e; exact e
  | hit t =>
    obtain ⟨ht,he⟩ : t ∈ templates ∧ t &&& l = t := by simpa [certOK] using ok
    exact ⟨t, ht, submask_iff.mpr (fun j hj => submask_iff.mp hl j (submask_iff.mp he j hj))⟩
  | split i a b ia ib =>
    obtain ⟨ha,hb⟩ : certOK a l (u &&& ~~~(mark i)) = true ∧ certOK b (l ||| mark i) u = true := by
      simpa only [certOK, Bool.and_eq_true] using ok
    cases e : h.getLsbD i.val with
    | false =>
      apply ia l _ ha hl _ 
      apply submask_iff.mpr
      intro j hj
      have hne : i ≠ j := by rintro rfl; rw [e] at hj; contradiction
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mark_bit, submask_iff.mp hu j hj]
      simp [hne, j.isLt]
    | true =>
      apply ib _ u hb _ hu
      apply submask_iff.mpr
      intro j hj
      rw [BitVec.getLsbD_or, mark_bit, Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with hl' | rfl
      · exact submask_iff.mp hl j hl'
      · exact e

end Rank142.Seven
