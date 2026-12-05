import SmoothTransition
import ShellCapacity

open Set MeasureTheory Filter
open scoped Topology Interval
namespace ExteriorSmoothShell

noncomputable def profile (S : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  if 0 < r then S ((r⁻¹-b⁻¹)/(a⁻¹-b⁻¹)) else 1

variable {a b K : ℝ} {S : ℝ → ℝ}

private lemma gap (ha : 0<a) (ab : a<b) : 0<a⁻¹-b⁻¹ :=
  sub_pos.mpr ((inv_lt_inv₀ (ha.trans ab) ha).mpr ab)

theorem core (ha : 0<a) (ab : a<b) (one : ∀ t ≥ 1, S t = 1) {r : ℝ} (hr : r≤a) :
    profile S a b r = 1 := by
  by_cases h : 0<r
  · rw [profile,if_pos h]
    apply one
    change 1 ≤ (r⁻¹-b⁻¹)/(a⁻¹-b⁻¹)
    rw [le_div_iff₀ (gap ha ab),one_mul]
    exact sub_le_sub_right ((inv_le_inv₀ ha h).mpr hr) _
  · simp [profile,h]

theorem outside (ha : 0<a) (ab : a<b) (zero : ∀ t ≤ 0, S t = 0) {r : ℝ} (hr : b≤r) :
    profile S a b r = 0 := by
  have hb := ha.trans ab
  have h := hb.trans_le hr
  rw [profile,if_pos h]
  exact zero _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((inv_le_inv₀ h hb).mpr hr)) (gap ha ab).le)

private lemma locally (r : ℝ) (hr : 0<r) :
    profile S a b =ᶠ[𝓝 r] (fun t : ℝ => S ((t⁻¹-b⁻¹)/(a⁻¹-b⁻¹))) := by
  filter_upwards [lt_mem_nhds hr] with t ht using if_pos ht

theorem smooth (ha : 0<a) (ab : a<b) (hs : ContDiff ℝ (⊤ : ℕ∞) S) (one : ∀ t ≥ 1, S t = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (profile S a b) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases h : 0<r
  · exact (hs.contDiffAt.comp r (((contDiffAt_id.inv h.ne').sub contDiffAt_const).div_const _)).congr_of_eventuallyEq (locally r h)
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((not_lt.mp h).trans_lt ha)] with t ht using core ha ab one ht.le

theorem decreasing (ha : 0<a) (ab : a<b) (mono : Monotone S) (one : ∀ t ≥ 1, S t = 1) :
    Antitone (profile S a b) := by
  intro x y xy
  by_cases hx : 0<x
  · simp only [profile,if_pos hx,if_pos (hx.trans_le xy)]
    exact mono (div_le_div_of_nonneg_right (sub_le_sub_right ((inv_le_inv₀ (hx.trans_le xy) hx).mpr xy) _) (gap ha ab).le)
  · rw [core ha ab one ((not_lt.mp hx).trans ha.le)]
    by_cases hy : 0<y
    · rw [profile,if_pos hy]
      let t := (y⁻¹-b⁻¹)/(a⁻¹-b⁻¹)
      calc
        S t ≤ S (max t 1) := mono (le_max_left _ _)
        _ = 1 := one _ (le_max_right _ _)
    · exact le_of_eq (core ha ab one ((not_lt.mp hy).trans ha.le))

theorem derivative {r : ℝ} (hr : 0<r) (hs : Differentiable ℝ S) :
    deriv (profile S a b) r = deriv S ((r⁻¹-b⁻¹)/(a⁻¹-b⁻¹)) * (-(r^2)⁻¹ / (a⁻¹-b⁻¹)) := by
  have h := (((hasDerivAt_inv hr.ne').sub_const b⁻¹).div_const (a⁻¹-b⁻¹))
  exact (((hs _).hasDerivAt.comp r h).congr_of_eventuallyEq (locally r hr)).deriv

theorem energy (ha : 0<a) (ab : a<b) (hs : ContDiff ℝ (⊤ : ℕ∞) S) (one : ∀ t ≥ 1, S t = 1)
    (bound : ∀ t, 0 ≤ deriv S t ∧ deriv S t ≤ K) :
    (∫ r in a..b, r^2*(deriv (profile S a b) r)^2) ≤ K^2/(a⁻¹-b⁻¹) := by
  let D := a⁻¹-b⁻¹
  have dp : 0<D := gap ha ab
  have hf := (smooth ha ab hs one).continuous_deriv (by simp)
  have pos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x :=
    ha.trans_le ((uIcc_of_le ab.le) ▸ hx : x ∈ Icc a b).1
  have hc : ContinuousOn (fun r : ℝ => (r^2)⁻¹) (uIcc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun r hr => pow_ne_zero _ (pos r hr).ne')
  have R : ContinuousOn (fun r : ℝ => (K^2/D^2)*(r^2)⁻¹) (uIcc a b) := continuousOn_const.mul hc
  have cmp := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun r : ℝ => r^2*(deriv (profile S a b) r)^2) ab.le
    (((continuous_id.pow 2).mul (hf.pow 2)).intervalIntegrable a b) R.intervalIntegrable
    (fun r hr => by
      have rp := ha.trans_le hr.1
      rw [derivative rp (hs.differentiable (by simp))]
      let t := (r⁻¹-b⁻¹)/D
      have z := pow_le_pow_left₀ (bound t).1 (bound t).2 2
      change r^2*(deriv S t * (-(r^2)⁻¹/D))^2 ≤ K^2/D^2*(r^2)⁻¹
      calc
        _ = (deriv S t)^2 / D^2 * (r^2)⁻¹ := by field_simp [rp.ne',dp.ne']
        _ ≤ _ := by gcongr)
  rw [intervalIntegral.integral_const_mul, ExteriorShellCapacity.reciprocal_integral ha ab.le] at cmp
  change _ ≤ (K^2/D^2)*D at cmp
  convert cmp using 1
  change K^2/D = K^2/D^2*D
  field_simp [dp.ne']

end ExteriorSmoothShell
#print axioms ExteriorSmoothShell.smooth
#print axioms ExteriorSmoothShell.decreasing
#print axioms ExteriorSmoothShell.energy
