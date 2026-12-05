import Mathlib

namespace RectangularCircumradii

noncomputable def h (x : ℝ) : ℝ := x + 1 / x

noncomputable def F (x y z : ℝ) : ℝ := h (x*y*z) + h x + h y + h z

theorem exchange (a b c : ℝ) : F a b c = F a c b := by
  simp only [F, mul_right_comm a b c]; ring

theorem permute (a b c : ℝ) : F a b c = F b a c := by
  simp only [F, mul_comm a b]; ring

theorem mono_h {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : h a < h b := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hp : 1 < a*b := lt_of_lt_of_le (by linarith : 1 < b)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hbp.le])
  have id : h b-h a = (b-a)*(a*b-1)/(a*b) := by
    unfold h; field_simp; ring
  have : 0 < h b-h a := id ▸ div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hp)) (mul_pos hap hbp)
  linarith

theorem mono_F {t a b c : ℝ} (ht : 1 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) (hbc : b < c) :
    F t a b < F t a c := by
  have hta := one_le_mul_of_one_le_of_one_le ht ha
  have htab := one_le_mul_of_one_le_of_one_le hta hb
  have hp : 0 < t*a := by linarith
  unfold F
  linarith [mono_h hb hbc, mono_h htab (mul_lt_mul_of_pos_left hbc hp)]

theorem mixed_difference {s t a b c d : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (F s a b - F s c d) - (F t a b - F t c d) =
    (s-t)*(a*b-c*d)*(1+1/(s*t*a*b*c*d)) := by
  unfold F h
  field_simp
  <;> ring

theorem one_anchor {s t a b c d : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a ≠ c) (had : a ≠ d)
    (eqs : F s a b = F s c d) (eqt : F t a b = F t c d) : s = t := by
  have m := mixed_difference hs ht ha hb hc hd
  rw [eqs,eqt,sub_self,sub_self,sub_self] at m
  have hpos : 0 < 1+1/(s*t*a*b*c*d) := by positivity
  have hz := (mul_eq_zero.mp m.symm).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hz with ok | same
  · exact sub_eq_zero.mp ok
  · have prod := sub_eq_zero.mp same
    have sum : a+b=c+d := by
      unfold F at eqs
      rw [mul_assoc s a b, mul_assoc s c d, prod] at eqs
      have e : h a + h b = h c + h d := by linarith
      have formula (x y : ℝ) (hx : 0<x) (hy : 0<y) :
          h x+h y=(x+y)*(1+1/(x*y)) := by unfold h; field_simp; ring
      rw [formula a b ha hb,formula c d hc hd,prod] at e
      exact mul_right_cancel₀ (by positivity : (1+1/(c*d):ℝ) ≠ 0) e
    have zero : (a-c)*(a-d)=0 := by nlinarith [congrArg (a*·) sum]
    exact False.elim ((mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr had)) zero)

theorem four_set_count {α : Type*} (X : Finset α) (hn : X.card=10)
    (bad : Finset α → Prop) (witnesses : Finset α → Finset α → Prop)
    (exists_witness : ∀ s ∈ X.powersetCard 5, bad s → ∃ w ∈ X.powersetCard 4, witnesses w s)
    (unique : ∀ w ∈ X.powersetCard 4, ∀ s ∈ X.powersetCard 5, ∀ t ∈ X.powersetCard 5,
      witnesses w s → witnesses w t → s=t) :
    ∃ s ∈ X.powersetCard 5, ¬ bad s := by
  classical
  by_contra! all_bad
  have H (s : ↥(X.powersetCard 5)) : ∃ w : ↥(X.powersetCard 4), witnesses w s := by
    obtain ⟨w,hw,h⟩ := exists_witness s s.2 (all_bad s s.2)
    exact ⟨⟨w,hw⟩, h⟩
  let f (s : ↥(X.powersetCard 5)) : ↥(X.powersetCard 4) := (H s).choose
  have inj : Function.Injective f := by
    intro s t e
    have h₁ : witnesses (f s) s := (H s).choose_spec
    have h₂ : witnesses (f t) t := (H t).choose_spec
    rw [← e] at h₂
    exact Subtype.ext (unique _ (f s).2 _ s.2 _ t.2 h₁ h₂)
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Finset.card_powersetCard, hn] at h
  norm_num [Nat.choose] at h

end RectangularCircumradii
