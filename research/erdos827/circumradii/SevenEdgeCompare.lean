import SevenLogWeights

/-! Exact signs and strict Lipschitz bounds for the log weights. -/
namespace RectangularCircumradii.SevenLogWeights

noncomputable def edge (s : ℝ) := 2*Real.log (2*Real.cosh (s/2))

theorem edge_alt (s : ℝ) : edge s=2*Real.log (1+Real.exp s)-s := by
  have mul : Real.exp (s/2)*(2*Real.cosh (s/2))=1+Real.exp s := by
    rw [Real.cosh_eq]
    calc
      _ = Real.exp (s/2)*Real.exp (s/2)+Real.exp (s/2)*Real.exp (-(s/2)) := by ring
      _ = 1+Real.exp s := by rw [← Real.exp_add,← Real.exp_add]; ring_nf; simp [add_comm]
  have h := congrArg Real.log mul
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h
  unfold edge
  linarith

theorem w_as_edge {a b : ℝ} (ha : 0<a) (hb : 0<b) : w a b=edge (u a+u b) := by
  rw [edge_alt,u_pair ha hb,Real.exp_log (mul_pos ha hb),Real.log_mul ha.ne' hb.ne']
  unfold w u
  ring

theorem edge_even (s : ℝ) : edge (-s)=edge s := by
  simp [edge,neg_div]

theorem edge_lt_iff {s t : ℝ} : edge s<edge t ↔ |s| < |t| := by
  unfold edge
  rw [mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
    Real.log_lt_log_iff (by positivity) (by positivity),
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2),Real.cosh_lt_cosh]
  rw [abs_div,abs_div,div_lt_div_iff_of_pos_right (by norm_num : 0 < |(2:ℝ)|)]

theorem edge_eq_iff {s t : ℝ} : edge s=edge t ↔ s=t ∨ s= -t := by
  constructor
  · intro h
    apply abs_eq_abs.mp
    apply le_antisymm
    · by_contra! e
      exact (ne_of_gt (edge_lt_iff.mpr e)) h
    · by_contra! e
      exact (ne_of_lt (edge_lt_iff.mpr e)) h
  · rintro (rfl|h)
    · rfl
    · rw [h,edge_even]

theorem edge_pos_iff {s t : ℝ} :
    0<edge s-edge t ↔ 0<(s-t)*(s+t) := by
  rw [sub_pos,edge_lt_iff,← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

theorem edge_negative_iff {s t : ℝ} :
    edge s-edge t<0 ↔ (s-t)*(s+t)<0 := by
  rw [sub_neg,edge_lt_iff,← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

private theorem edge_lip_ordered {s t : ℝ} (h : s<t) : |edge t-edge s|<t-s := by
  have he (r : ℝ) : w (Real.exp r) 1 = edge r := by
    rw [w_as_edge (Real.exp_pos _) zero_lt_one]
    simp [u]
  have H := lipschitz (Real.exp_pos s) zero_lt_one (Real.exp_lt_exp.mpr h)
  rw [he,he] at H
  simpa only [u,Real.log_exp,abs_lt] using H

theorem edge_lip {s t : ℝ} (h : s≠t) : |edge s-edge t| < |s-t| := by
  rcases lt_or_gt_of_ne h with st|ts
  · rw [abs_sub_comm,abs_sub_comm s t,abs_of_pos (sub_pos.mpr st)]
    exact edge_lip_ordered st
  · rw [abs_of_pos (sub_pos.mpr ts)]
    exact edge_lip_ordered ts

theorem edge_lip_add {s t : ℝ} (h : s≠ -t) : |edge s-edge t| < |s+t| := by
  simpa only [edge_even,sub_neg_eq_add] using edge_lip h

noncomputable def paired (s t : ℝ) := Real.cosh ((s+t)/2)+Real.cosh ((s-t)/2)

theorem edge_add (s t : ℝ) : edge s+edge t=2*Real.log (2*paired s t) := by
  have he : (2*Real.cosh (s/2))*(2*Real.cosh (t/2))=2*paired s t := by
    unfold paired
    rw [add_div,sub_div,Real.cosh_add,Real.cosh_sub]
    ring
  unfold edge
  rw [← he,Real.log_mul (show 2*Real.cosh (s/2)≠0 by positivity) (show 2*Real.cosh (t/2)≠0 by positivity)]
  ring

private theorem half_le {a b : ℝ} (h : |a| ≤ |b|) : Real.cosh (a/2)≤Real.cosh (b/2) := by
  rw [Real.cosh_le_cosh,abs_div,abs_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

private theorem half_lt {a b : ℝ} (h : |a| < |b|) : Real.cosh (a/2)<Real.cosh (b/2) := by
  rw [Real.cosh_lt_cosh,abs_div,abs_div]
  exact div_lt_div_of_pos_right h (by norm_num)

theorem edge_add_le {s t p q : ℝ} (h : |s+t| ≤ |p+q|) (h' : |s-t| ≤ |p-q|) :
    edge s+edge t ≤ edge p+edge q := by
  rw [edge_add,edge_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log (show 0<2*paired s t by unfold paired; positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add (half_le h) (half_le h')) (by norm_num)

theorem edge_add_lt {s t p q : ℝ} (h : |s+t| ≤ |p+q|) (h' : |s-t| ≤ |p-q|)
    (strict : |s+t| < |p+q| ∨ |s-t| < |p-q|) : edge s+edge t < edge p+edge q := by
  rw [edge_add,edge_add]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.log_lt_log (show 0<2*paired s t by unfold paired; positivity)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  rcases strict with h₁|h₂
  · exact add_lt_add_of_lt_of_le (half_lt h₁) (half_le h')
  · exact add_lt_add_of_le_of_lt (half_le h) (half_lt h₂)

end RectangularCircumradii.SevenLogWeights
