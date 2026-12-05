import OMAStatements.S_mo_117478

open Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_117478

namespace ExteriorStrictSuperlevel

def superlevel (u : Space → ℝ) (t : ℝ) : Set Space :=
  exterior ∩ {x | t < |u x|}

theorem isOpen_superlevel {u : Space → ℝ} (hu : Continuous u) (t : ℝ) :
    IsOpen (superlevel u t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hu.abs)

theorem superlevel_subset {u : Space → ℝ} {l h : ℝ} (lh : l≤h) :
    superlevel u h ⊆ superlevel u l := fun _ hx => ⟨hx.1,lh.trans_lt hx.2⟩

theorem superlevel_finite {u : Space → ℝ} (hc : HasCompactSupport u) {l : ℝ} (hl : 0≤l) :
    volume (superlevel u l) < ∞ := by
  apply measure_lt_top_of_subset (s:=tsupport u) _ hc.measure_lt_top.ne
  intro x hx
  apply subset_tsupport u
  change u x ≠ 0
  intro e
  have h := hx.2
  simp [e] at h
  linarith

def band (u : Space → ℝ) (l h : ℝ) : Set Space :=
  superlevel u l ∩ {x | |u x| < h}

/-- Starting from an upper superlevel, its outward radial ray stays in the exterior
and eventually leaves the compact support. An intermediate value lies in the open band. -/
theorem band_nonempty {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    {l h : ℝ} (hl : 0≤l) (lh : l<h) (hi : (superlevel u h).Nonempty) :
    (band u l h).Nonempty := by
  obtain ⟨x,hx,hux⟩ := hi
  change 1<‖x‖ at hx
  change h < |u x| at hux
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  let R : ℝ := |C|+2
  have hR : 1≤R := by dsimp [R]; linarith [abs_nonneg C]
  have hfar : C < ‖R • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<R)]
    have habs := le_abs_self C
    dsimp [R]
    nlinarith [abs_nonneg C,mul_pos (show 0 < |C|+2 by positivity) (sub_pos.mpr hx)]
  have hout : u (R • x)=0 := by
    by_contra hne
    exact (not_le.mpr hfar) (hC _ (subset_tsupport u hne))
  let f : ℝ → ℝ := fun r => |u (r • x)|
  have cf : Continuous f := hu.abs.comp (continuous_id.smul continuous_const)
  have he : (l+h)/2 ∈ Icc (f R) (f 1) := by
    simp only [f,hout,abs_zero,one_smul,mem_Icc]
    constructor <;> linarith
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' hR cf.continuousOn he
  refine ⟨r • x,⟨?_,?_⟩,?_⟩
  · change 1 < ‖r • x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1] : 0<r)]
    exact hx.trans_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) (norm_nonneg x)])
  · change l<f r;rw [er];linarith
  · change f r<h;rw [er];linarith

theorem superlevel_volume_drop {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    {l h : ℝ} (hl : 0≤l) (lh : l<h) (hi : 0<volume (superlevel u h)) :
    volume (superlevel u h) < volume (superlevel u l) := by
  have hopen := isOpen_superlevel hu h
  have hbandopen : IsOpen (band u l h) :=
    (isOpen_superlevel hu l).inter (isOpen_lt hu.abs continuous_const)
  have hband := hbandopen.measure_pos volume (band_nonempty hu hc hl lh ((hopen.measure_pos_iff (μ:=volume)).mp hi))
  have hdis : Disjoint (superlevel u h) (band u l h) := by
    apply Set.disjoint_left.mpr
    intro x hh bh
    have e : h < |u x| := hh.2
    exact (not_lt_of_gt e) bh.2
  have hsub : superlevel u h ∪ band u l h ⊆ superlevel u l :=
    union_subset (superlevel_subset lh.le) inter_subset_left
  calc volume (superlevel u h) = volume (superlevel u h)+0 := (add_zero _).symm
       _ < volume (superlevel u h)+volume (band u l h) :=
         ENNReal.add_lt_add_left (superlevel_finite hc (hl.trans lh.le)).ne hband
       _ = volume (superlevel u h ∪ band u l h) := (measure_union hdis hbandopen.measurableSet).symm
       _ ≤ _ := measure_mono hsub

theorem superlevel_real_drop {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    {l h : ℝ} (hl : 0≤l) (lh : l<h) (hi : 0<volume.real (superlevel u h)) :
    volume.real (superlevel u h)<volume.real (superlevel u l) := by
  have ep : 0<volume (superlevel u h) := ENNReal.toReal_pos_iff.mp hi |>.1
  exact (ENNReal.toReal_lt_toReal (superlevel_finite hc (hl.trans lh.le)).ne
       (superlevel_finite hc hl).ne).mpr (superlevel_volume_drop hu hc hl lh ep)

/-- Any radii parametrizing superlevel volume by the half-ball formula strictly drop
from a lower nonnegative level to an upper level with positive radius. -/
theorem shell_radius_drop {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (R : ℝ → ℝ) (mass : ∀ t, 0≤t → volume.real (superlevel u t) = 2*Real.pi/3*(R t)^3)
    {l h : ℝ} (hl : 0≤l) (lh : l<h) (pos : 0<R h) : R h<R l := by
  have high := mass h (hl.trans lh.le)
  have hpos : 0<volume.real (superlevel u h) := by rw [high];positivity
  have drop := superlevel_real_drop hu hc hl lh hpos
  rw [high,mass l hl] at drop
  have powlt : (R h)^3<(R l)^3 :=
    (mul_lt_mul_iff_right₀ (by positivity : 0<2*Real.pi/3)).mp drop
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp powlt

theorem restricted_superlevel {u : Space → ℝ} (hu : Continuous u) (t : ℝ) :
    (volume.restrict exterior) {x | t < |u x|} = volume (superlevel u t) := by
  rw [Measure.restrict_apply (isOpen_lt continuous_const hu.abs).measurableSet]
  exact congrArg volume (inter_comm _ _)

/-- Formula used for the globally clamped half-ball radius, restricted to its active levels. -/
theorem clamped_formula_drop {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    {l h : ℝ} (hl : 0≤l) (lh : l<h) (hi : 0<volume.real (superlevel u h)) :
    (3 * volume.real (superlevel u (max 0 h)) / (2 * Real.pi))^(1/3 : ℝ) <
    (3 * volume.real (superlevel u (max 0 l)) / (2 * Real.pi))^(1/3 : ℝ) := by
  rw [max_eq_right hl,max_eq_right (hl.trans lh.le)]
  apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (superlevel_real_drop hu hc hl lh hi)
    (by norm_num : (0:ℝ)<3)) (by positivity)
end ExteriorStrictSuperlevel
