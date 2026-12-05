import SignedFive
import SignedTransfer

/-! Ordered squared-parameter comparisons used in the eight-magnitude certificate. -/
namespace RectangularCircumradii.Signed.Nine

structure Model where
  x : Fin 9 → ℝ
  hp : ∀ i, 0 < x i
  ord : StrictMono x
  bad : ¬ ∃ f : Fin 5 → Fin 9, Function.Injective f ∧ FiveGood (x ∘ f)

noncomputable def Model.v (m : Model) (k : Nat) : ℝ :=
  F (m.x (Fin.ofNat 9 (k/81))) (m.x (Fin.ofNat 9 (k/9))) (m.x (Fin.ofNat 9 k))

noncomputable def Model.q (m : Model) (k : Nat) : ℝ :=
  m.x (Fin.ofNat 9 (k/729)) * m.x (Fin.ofNat 9 (k/81)) *
    m.x (Fin.ofNat 9 (k/9)) * m.x (Fin.ofNat 9 k)

def Model.outer (m : Model) (k : Nat) : Prop :=
  m.x (Fin.ofNat 9 (k/81)) * m.x (Fin.ofNat 9 (k/9)) <
  m.x (Fin.ofNat 9 (k/729)) * m.x (Fin.ofNat 9 k)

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

private theorem quartets_five (s : Finset (Fin 5)) (hs : s.card=4) :
    s={0,1,2,3} ∨ s={0,1,2,4} ∨ s={0,1,3,4} ∨ s={0,2,3,4} ∨ s={1,2,3,4} := by decide +revert

theorem nonunit_five {x : Fin 5 → ℝ}
    (n0 : x 0*x 1*x 2*x 3≠1) (n1 : x 0*x 1*x 2*x 4≠1) (n2 : x 0*x 1*x 3*x 4≠1)
    (n3 : x 0*x 2*x 3*x 4≠1) (n4 : x 1*x 2*x 3*x 4≠1) : Nonunit x := by
  classical
  intro a b c d ab ac ad bc bd cd
  let S : Finset (Fin 5) := {a,b,c,d}
  have he : x a*x b*x c*x d=∏ i∈S,x i := by simp [S,ab,ac,ad,bc,bd,cd,mul_assoc]
  have hc : S.card=4 := by simp [S,ab,ac,ad,bc,bd,cd]
  rw [he]
  rcases quartets_five S hc with h|h|h|h|h <;> rw [h]
  · simpa [mul_assoc] using n0
  · simpa [mul_assoc] using n1
  · simpa [mul_assoc] using n2
  · simpa [mul_assoc] using n3
  · simpa [mul_assoc] using n4

theorem shared_equal {t a w z : ℝ} (ht : 0<t) (ha : 0<a) (hw : 0<w) (hz : 0<z)
    (unit : t*a*z*w=1) : F t a z=F t a w := by
  apply sub_eq_zero.mp
  rw [replace_difference ht ha hz hw,unit]
  ring

theorem good_seven_boundary (x : Fin 7 → ℝ) (hp : ∀ i,0<x i) (ord : StrictMono x)
    (side : 1<x 0*x 1*x 2*x 3 ∨ x 3*x 4*x 5*x 6<1) :
    ∃f : Fin 5 → Fin 7,Function.Injective f ∧ FiveGood (x ∘ f) := by
  rcases side with high|low
  · obtain ⟨v,vi,good⟩ := High.seven_good x hp (highQuad_of_minimum x hp ord high) ord
    exact ⟨v,vi.injective,good⟩
  · let rev (i : Fin 7) : Fin 7 := ⟨6-i.val,by omega⟩
    let y (i : Fin 7) := (x (rev i))⁻¹
    have ar : StrictAnti rev := fun i j h => by
      change 6-j.val<6-i.val
      omega
    have inc : StrictMono y := fun i j h => (inv_lt_inv₀ (hp _) (hp _)).mpr (ord (ar h))
    have big : 1<y 0*y 1*y 2*y 3 := by
      change 1<(x 6)⁻¹*(x 5)⁻¹*(x 4)⁻¹*(x 3)⁻¹
      rw [← mul_inv_rev,← mul_inv_rev,← mul_inv_rev]
      apply (one_lt_inv₀ (mul_pos (hp 3) (mul_pos (hp 4) (mul_pos (hp 5) (hp 6))))).mpr
      simpa only [mul_assoc] using low
    have yp (i : Fin 7) : 0<y i := inv_pos.mpr (hp _)
    obtain ⟨v,vi,good⟩ := High.seven_good y yp (highQuad_of_minimum y yp inc big) inc
    refine ⟨rev ∘ v,ar.injective.comp vi.injective,?_⟩
    simpa only [FiveGood,Function.comp_apply,y,F_inv] using good

end RectangularCircumradii.Signed.Nine
