import CapacityInput

open Set MeasureTheory Filter OMA.S_mo_117478 ExteriorLevelMoments
open scoped Topology
namespace ExteriorDistribution

theorem sobolev_cut (sob : RelativeSobolev) {u : Space → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) : CutBound u := by
  intro h hh w hw wc nonnegative onSet
  let s := exterior ∩ super (fun x => |u x|) h
  have levelM : MeasurableSet (super (fun x => |u x|) h) :=
    measurableSet_lt measurable_const hu.abs.measurable
  have sm : MeasurableSet s := (isOpen_lt continuous_const continuous_norm).measurableSet.inter levelM
  have finite : volume s ≠ ⊤ := measure_ne_top_of_subset
    (fun x hx => subset_tsupport u (abs_pos.mp (hh.trans_lt hx.2) : u x≠0))
    (show IsCompact (tsupport u) from hc).measure_ne_top
  have mass_eq : mass u h = volume.real s := by
    simp only [mass,μ,max_eq_right hh,Measure.real,Measure.restrict_apply levelM]
    rw [inter_comm]
  let v := fun x => (w x)^(3/2:ℝ)
  have vi : Integrable v := ((Real.continuous_rpow_const (by norm_num : 0≤(3/2:ℝ))).comp hw.continuous).integrable_of_hasCompactSupport
    (wc.comp_left (g:=fun z : ℝ => z^(3/2:ℝ)) (by norm_num))
  have vb : mass u h ≤ ∫ x in exterior,v x := by
    rw [mass_eq]
    calc
      volume.real s = ∫ x in s, (1:ℝ) := by simp
      _ ≤ ∫ x in s, v x := setIntegral_mono_on (integrableOn_const finite) vi.integrableOn sm
        (fun x hx => Real.one_le_rpow (onSet x hx.1 hx.2) (by norm_num))
      _ ≤ _ := setIntegral_mono_set vi.integrableOn
        (.of_forall fun x => Real.rpow_nonneg (nonnegative x) _) (.of_forall fun x hx => hx.1)
  have sharp := sob w hw wc nonnegative
  have useVolume := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg u h) vb 2)
    (by positivity : (0:ℝ) ≤ 18*Real.pi)
  have convertVolume : (2*Real.pi*(radius u h)^2)^3 = 18*Real.pi*(mass u h)^2 := by
    rw [← ball_mass u]
    unfold ExteriorGeometricSlab.ballMass
    ring
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp (convertVolume.le.trans (useVolume.trans sharp))

theorem differential_of_layer {u : Space → ℝ} {B : ℝ}
    (profile : FiniteProfile μ (fun x => |u x|) B)
    (hi : Integrable (fun x => ‖fderiv ℝ u x‖^2) μ)
    (layers : LayerCapacity u) : LevelInequality u := by
  have ma : Antitone (mass u) := by
    intro a b ab
    exact measureReal_mono (fun x hx => (max_le_max_left 0 ab).trans_lt hx)
      (measure_ne_top_of_subset (fun x hx => (le_max_left 0 a).trans_lt hx) profile.finite)
  have mder : ∀ᵐ t : ℝ, DifferentiableAt ℝ (mass u) t := by
    filter_upwards [ma.neg.ae_differentiableAt] with t d
    have hn := d.neg
    change DifferentiableAt ℝ (fun x => - -(mass u x)) t at hn
    simpa only [neg_neg] using hn
  filter_upwards [(energy_mono u hi).ae_differentiableAt,mder] with t de dm
  intro tp positive
  have lim := ((de.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).mul
    (dm.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).neg)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(2*Real.pi*(radius u t)^2)^2)) lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds tp)] with l lt pos
  have lt' : l<t := lt
  have bounds := layers l t (le_of_lt pos) lt' positive
  simp only [slope_def_field]
  have nz := (sub_pos.mpr lt').ne'
  calc
    _ ≤ ((energy u t-energy u l)*(mass u l-mass u t))/(t-l)^2 :=
      (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr lt'))).mpr bounds
    _ = _ := by rw [show l-t= -(t-l) by ring]; field_simp [nz]; ring

end ExteriorDistribution
#print axioms ExteriorDistribution.sobolev_cut
#print axioms ExteriorDistribution.differential_of_layer
