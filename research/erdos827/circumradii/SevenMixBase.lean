import SevenLogWeights
import SignedFive
import SignedTransfer

/-! Ordered squared-parameter comparisons used in the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

structure Model where
  x : Fin 7 → ℝ
  hp : ∀ i, 0 < x i
  ord : StrictMono x
  nu : Nonunit x
  bad : ¬ ∃ f : Fin 5 → Fin 7, Function.Injective f ∧ FiveGood (x ∘ f)

noncomputable def Model.v (m : Model) (k : Nat) : ℝ :=
  F (m.x (Fin.ofNat 7 (k/49))) (m.x (Fin.ofNat 7 (k/7))) (m.x (Fin.ofNat 7 k))

def Model.hi (m : Model) (k : Nat) : Prop :=
  1 < m.x (Fin.ofNat 7 (k/343)) * m.x (Fin.ofNat 7 (k/49)) *
    m.x (Fin.ofNat 7 (k/7)) * m.x (Fin.ofNat 7 k)

def Model.outer (m : Model) (k : Nat) : Prop :=
  m.x (Fin.ofNat 7 (k/49)) * m.x (Fin.ofNat 7 (k/7)) <
  m.x (Fin.ofNat 7 (k/343)) * m.x (Fin.ofNat 7 k)

noncomputable def Model.U (m:Model) (i:Fin 7) : ℝ := SevenLogWeights.u (m.x i)
noncomputable def Model.W (m:Model) (i j:Fin 7) : ℝ := SevenLogWeights.w (m.x i) (m.x j)

theorem neg_trans {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) (ac : ¬ a ≤ c) : False := ac (ab.trans bc)
theorem neg_total {a b : ℝ} (h : ¬ a ≤ b) (g : ¬ b ≤ a) : False := (le_total a b).elim h g
theorem neg_eq_left {a b : ℝ} (e : a = b) (h : ¬ a ≤ b) : False := h e.le
theorem neg_eq_right {a b : ℝ} (e : a = b) (h : ¬ b ≤ a) : False := h e.ge
theorem strict_shared_pos {t a w z : ℝ} (ht : 0<t) (ha : 0<a) (hw : 0<w) (hz : 0<z)
    (wz : w<z) (p : 1<t*a*z*w) (h : F t a z ≤ F t a w) : False :=
  (not_le.mpr ((replace_gt_iff ht ha hz hw wz).mpr p)) h
theorem strict_shared_neg {t a w z : ℝ} (ht : 0<t) (ha : 0<a) (hw : 0<w) (hz : 0<z)
    (wz : w<z) (nu : t*a*z*w≠1) (p : ¬ 1<t*a*z*w) (h : F t a w ≤ F t a z) : False :=
  (not_le.mpr ((replace_lt_iff ht ha hz hw wz).mpr (lt_of_le_of_ne (not_lt.mp p) nu))) h

theorem strict_cross {s j a b c d : ℝ} (hs : 0<s) (hj : 0<j) (ha : 0<a)
    (hb : 0<b) (hc : 0<c) (hd : 0<d) (e : F j a b = F j c d)
    (up : (0<(s-j)*(a*b-c*d))) (alt : F s a b ≤ F s c d) : False :=
  (not_le.mpr ((other_anchor_iff hs hj ha hb hc hd e).1.mpr up)) alt

theorem lt_prod {a b c d : ℝ} (ac : a<c) (bd : b<d) (hb : 0<b) (hc : 0<c) :
    a*b<c*d := (mul_lt_mul_of_pos_right ac hb).trans (mul_lt_mul_of_pos_left bd hc)

end RectangularCircumradii.Signed.SevenMix
