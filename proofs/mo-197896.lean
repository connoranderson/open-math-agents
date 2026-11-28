import OMAStatements.S_mo_197896
open MeasureTheory Set Filter
open scoped Topology Interval
namespace OMA.S_mo_197896
private abbrev seg (T : ℝ) := Icc (0:ℝ) T

private lemma strict_cdf {T F f} (h : Distribution T F f) : StrictMonoOn F (seg T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cdf_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(h.hasDeriv x hx).deriv]
  exact h.density_pos x ⟨hx.1.le,hx.2.le⟩

private lemma cdf_pos {T F f} (h : Distribution T F f) {x : ℝ} (hx : 0 < x) (hT : x ≤ T) :
    0 < F x := h.left ▸ strict_cdf h ⟨le_rfl,hx.le.trans hT⟩ ⟨hx.le,hT⟩ hx

private lemma cdf_lt_one {T F f} (h : Distribution T F f) {x : ℝ} (hx : 0 ≤ x) (hT : x < T) :
    F x < 1 := h.right ▸ strict_cdf h ⟨hx,hT.le⟩ ⟨hx.trans hT.le,le_rfl⟩ hT

private lemma max_cont {T F f} (h : Distribution T F f) (k : ℕ) :
    ContinuousOn (maxDensity k F f) (seg T) :=
  (continuousOn_const.mul (h.cdf_cont.pow _).continuousOn).mul h.density_cont

private lemma maxD {T F f} (h : Distribution T F f) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fun s => F s^(k+2)) (maxDensity k F f x) x := by
  simpa [maxDensity] using (h.hasDeriv x hx).fun_pow (k+2)

private lemma second_cont {T F f} (h : Distribution T F f) (k : ℕ) : Continuous (secondCDF k F) := by
  have hf := h.cdf_cont
  unfold secondCDF
  fun_prop

private lemma secondD {T F f} (h : Distribution T F f) (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    HasDerivAt (secondCDF k F) (secondDensity k F f x) x := by
  have d := h.hasDeriv x hx
  convert! (d.fun_pow (k+2)).add (((((hasDerivAt_const x (1:ℝ)).sub d).const_mul (k+2:ℝ))).mul (d.fun_pow (k+1))) using 1; first | rfl | (simp [secondDensity, pow_succ]; ring)

private lemma secondD_cont {T F f} (h : Distribution T F f) (k : ℕ) :
    ContinuousOn (secondDensity k F f) (seg T) := by
  have h₁ := h.cdf_cont
  have h₂ := h.density_cont
  unfold secondDensity
  fun_prop

private lemma second_strict {T F f} (h : Distribution T F f) (k : ℕ) :
    StrictMonoOn (secondCDF k F) (seg T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (second_cont h k).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(secondD h k hx).deriv]
  have hf := h.density_pos x ⟨hx.1.le,hx.2.le⟩
  have hp := cdf_pos h hx.1 hx.2.le
  have hlt := sub_pos.mpr (cdf_lt_one h hx.1.le hx.2)
  unfold secondDensity
  positivity

private lemma max_integral {T F f} (h : Distribution T F f) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ x in a..b, maxDensity k F f x = F b^(k+2) - F a^(k+2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (h.cdf_cont.pow _).continuousOn
    (fun x hx => maxD h _ ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (max_cont h k).mono (Icc_subset_Icc ha hb)

private lemma density_integral {T F f} (h : Distribution T F f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : ∫ x in a..b, f x = F b - F a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h.cdf_cont.continuousOn
    (fun x hx => h.hasDeriv x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact h.density_cont.mono (Icc_subset_Icc ha hb)

private lemma parts {t : ℝ} (ht : 0 ≤ t) {G g : ℝ → ℝ} (hG : Continuous G)
    (hg : ContinuousOn g (seg t)) (hder : ∀ x ∈ Ioo 0 t, HasDerivAt G (g x) x) :
    2 * (∫ x in 0..t, G x * x * g x) = t * G t^2 - ∫ x in 0..t, G x^2 := by
  have hg' : ContinuousOn (fun x => 2*G x*g x) [[0,t]] := by
    rw [uIcc_of_le ht]
    exact (continuousOn_const.mul hG.continuousOn).mul hg
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := id)
    (v := fun x => G x^2) (u' := fun _ => (1:ℝ)) (v' := fun x => 2*G x*g x)
    continuous_id.continuousOn (hG.pow 2).continuousOn (fun x _ => hasDerivAt_id x)
    (fun x hx => by
      rw [min_eq_left ht,max_eq_right ht] at hx
      simpa using (hder x hx).fun_pow 2)
    (intervalIntegrable_const) hg'.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  convert hp using 1
  · apply intervalIntegral.integral_congr; intro x _; dsimp; ring
  · simp

private lemma givenD {T F f} (h : Distribution T F f) (k : ℕ) (x : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (givenCDF k F x) (givenDensity k F f x s) s := by
  change HasDerivAt (fun u => F u^(k+1) / F x^(k+1)) _ s
  simpa [givenDensity] using ((h.hasDeriv s hs).fun_pow (k+1)).div_const (F x^(k+1))
private noncomputable def stop (k : ℕ) (F : ℝ → ℝ) (x s : ℝ) : ℝ :=
  givenCDF k F x (min s x)

private noncomputable def variance (k : ℕ) (F f : ℝ → ℝ) (T s : ℝ) : ℝ :=
  (∫ x in 0..T, maxDensity k F f x * stop k F x s ^ 2) - secondCDF k F s ^ 2

private lemma stop_unit {T F f} (h : Distribution T F f) (k : ℕ) (x s : ℝ) :
    stop k F x s ∈ Icc (0:ℝ) 1 := by
  have hx := h.cdf_nonneg x
  have hs := h.cdf_nonneg (min s x)
  unfold stop givenCDF
  refine ⟨by positivity, ?_⟩
  by_cases hz : F x = 0
  · simp [hz]
  · rw [div_le_one (pow_pos (lt_of_le_of_ne hx (Ne.symm hz)) _)]
    exact pow_le_pow_left₀ hs (h.cdf_mono (min_le_right _ _)) _

private lemma stop_meas {T F f} (h : Distribution T F f) (k : ℕ) :
    Measurable (fun z : ℝ × ℝ => stop k F z.1 z.2) := by
  have hf := h.cdf_cont.measurable
  unfold stop givenCDF
  fun_prop

private lemma stop_cont {T F f} (h : Distribution T F f) (k : ℕ) (x : ℝ) :
    Continuous (stop k F x) := by
  have hf := h.cdf_cont
  unfold stop givenCDF
  fun_prop

private lemma weight_meas {T F f} (h : Distribution T F f) (k : ℕ) : Measurable (maxDensity k F f) := by
  have hf := h.cdf_cont.measurable
  have hg := h.density_meas
  unfold maxDensity
  fun_prop

private lemma weight_int {T F f} (h : Distribution T F f) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntegrableOn (maxDensity k F f) (Ioc a b) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (max_cont h k).mono (Icc_subset_Icc ha hb)

private lemma weight_nn {T F f} (h : Distribution T F f) (k : ℕ) {x : ℝ} (hx : x ∈ seg T) :
    0 ≤ maxDensity k F f x := by
  have h₁ := h.density_pos x hx
  have h₂ := h.cdf_nonneg x
  unfold maxDensity
  positivity

private lemma weighted_int {T F f} (h : Distribution T F f) (k j : ℕ) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntegrableOn (fun x => maxDensity k F f x * stop k F x s ^ j) (Ioc a b) := by
  apply (weight_int h k ha hab hb).abs.mono'
    ((weight_meas h k).mul (((stop_meas h k).comp (measurable_id.prodMk measurable_const)).pow_const j)).aestronglyMeasurable
  filter_upwards with x
  change ‖maxDensity k F f x * stop k F x s ^ j‖ ≤ |maxDensity k F f x|
  have hu := stop_unit h k x s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1 j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)

private lemma stop_one {T F f} (h : Distribution T F f) (k : ℕ) {x s : ℝ}
    (hx : 0 < x) (hT : x ≤ T) (hs : x ≤ s) : stop k F x s = 1 := by
  simp [stop,givenCDF,min_eq_right hs, (cdf_pos h hx hT).ne']

private lemma mean_stop {T F f} (h : Distribution T F f) (k : ℕ) {s : ℝ} (hs : s ∈ seg T) :
    ∫ x in 0..T, maxDensity k F f x * stop k F x s = secondCDF k F s := by
  have H {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      IntervalIntegrable (fun x => maxDensity k F f x * stop k F x s) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    simpa only [pow_one] using weighted_int h k 1 (s := s) h0 hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (H le_rfl hs.1 hs.2) (H hs.1 hs.2 le_rfl)]
  have hL : ∫ x in 0..s, maxDensity k F f x * stop k F x s = F s^(k+2) := by
    have ht := max_integral h k le_rfl hs.1 hs.2
    simp only [h.left,zero_pow (by omega : k+2 ≠ 0),sub_zero] at ht
    rw [← ht]
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 s) measurableSet_Ioc] with x hx
    rw [stop_one h k hx.1 (hx.2.trans hs.2) hx.2, mul_one]
  have hR : ∫ x in s..T, maxDensity k F f x * stop k F x s =
      ((k+2 : ℝ) * F s^(k+1)) * (1 - F s) := by
    rw [← h.right, ← density_integral h hs.1 hs.2 le_rfl, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le hs.2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc s T) measurableSet_Ioc] with x hx
    simp only [stop, givenCDF, maxDensity, min_eq_left hx.1.le]
    field_simp [(cdf_pos h (hs.1.trans_lt hx.1) hx.2).ne']
  rw [hL,hR]
  unfold secondCDF
  ring

private lemma variance_cont {T F f} (h : Distribution T F f) (k : ℕ) (hT : 0 ≤ T) :
    Continuous (variance k F f T) := by
  apply Continuous.sub _ ((second_cont h k).pow 2)
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun x => |maxDensity k F f x|)
  · intro s
    exact ((weight_meas h k).mul (((stop_meas h k).comp (measurable_id.prodMk measurable_const)).pow_const 2)).aestronglyMeasurable
  · intro s
    filter_upwards with x _
    have hx := stop_unit h k x s
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (stop k F x s))]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (weight_int h k le_rfl hT le_rfl).abs
  · filter_upwards with x _
    exact continuous_const.mul ((stop_cont h k x).pow 2)
private lemma weight_integral_one {T F f} (h : Distribution T F f) (k : ℕ) (hT : 0 ≤ T) :
    ∫ x in 0..T, maxDensity k F f x = 1 := by
  simpa [h.left,h.right] using max_integral h k le_rfl hT le_rfl

private lemma vareq {T F f} (h : Distribution T F f) (k : ℕ) {s : ℝ} (hs : s ∈ seg T) :
    variance k F f T s =
    ∫ x in 0..T, maxDensity k F f x * (stop k F x s - secondCDF k F s)^2 := by
  let W := maxDensity k F f
  let Z := fun x => stop k F x s
  let c := secondCDF k F s
  have hT := hs.1.trans hs.2
  have H (j : ℕ) : IntervalIntegrable (fun x => W x * Z x^j) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (weighted_int h k _ le_rfl hT le_rfl)
  have H₁ : IntervalIntegrable (fun x => W x * Z x) volume 0 T := by simpa only [pow_one] using H 1
  have H₀ : IntervalIntegrable W volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (weight_int h k le_rfl hT le_rfl)
  have hpoly (x) : W x * (Z x - c)^2 = (W x * Z x^2 - (2*c)*(W x * Z x)) + c^2 * W x := by ring
  change (∫ x in 0..T, W x * Z x^2) - c^2 = ∫ x in 0..T, W x * (Z x-c)^2
  simp_rw [hpoly]
  rw [intervalIntegral.integral_add ((H 2).sub (H₁.const_mul _)) (H₀.const_mul _),
    intervalIntegral.integral_sub (H 2) (H₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ x in 0..T, W x * Z x) = c from mean_stop h k hs,
    show (∫ x in 0..T, W x) = 1 from weight_integral_one h k hT]
  ring

private lemma variance_start {T F f} (h : Distribution T F f) (k : ℕ) (hT : 0 ≤ T) :
    variance k F f T 0 = 0 := by
  rw [vareq h k ⟨le_rfl,hT⟩,intervalIntegral.integral_of_le hT]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T) measurableSet_Ioc] with x hx
  simp [stop, givenCDF, secondCDF, min_eq_left hx.1.le, h.left]

private lemma variance_end {T F f} (h : Distribution T F f) (k : ℕ) (hT : 0 ≤ T) :
    variance k F f T T = 0 := by
  rw [vareq h k ⟨hT,le_rfl⟩,intervalIntegral.integral_of_le hT]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T) measurableSet_Ioc] with x hx
  simp [stop_one h k hx.1 hx.2 hx.2, secondCDF,h.right]

private lemma variance_pos {T F f} (h : Distribution T F f) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    0 < variance k F f T s := by
  have hT := hs.1.le.trans hs.2.le
  let W := maxDensity k F f
  let c := secondCDF k F s
  let V := fun x => W x * (stop k F x s-c)^2
  have hsub {x} (hx : x ∈ Ioc (0:ℝ) T) : 0 ≤ V x :=
    mul_nonneg (weight_nn h k ⟨hx.1.le,hx.2⟩) (sq_nonneg _)
  have hV : IntegrableOn V (Ioc 0 T) := by
    apply ((weight_int h k le_rfl hT le_rfl).abs.mul_const ((1+|c|)^2)).mono'
    · have := (stop_meas h k).comp (measurable_id.prodMk (measurable_const (a := s)))
      exact ((weight_meas h k).mul ((this.sub_const c).pow_const 2)).aestronglyMeasurable
    · filter_upwards with x
      change ‖W x * (stop k F x s - c)^2‖ ≤ |W x| * (1+|c|)^2
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      have hz : |stop k F x s| ≤ 1 := by rw [abs_of_nonneg (stop_unit h k x s).1]; exact (stop_unit h k x s).2
      exact (abs_sub _ _).trans (add_le_add_left hz _)
  have hlt : c < 1 := (second_strict h k ⟨hs.1.le,hs.2.le⟩ ⟨hT,le_rfl⟩ hs.2).trans_eq (by simp [secondCDF,h.right])
  rw [vareq h k ⟨hs.1.le,hs.2.le⟩]
  apply lt_of_lt_of_le (b := ∫ x in 0..s, V x)
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
        (hV.mono_set (Ioc_subset_Ioc le_rfl hs.2.le))
    · intro x hx
      have hc := cdf_pos h hx.1 (hx.2.le.trans hs.2.le)
      have hf := h.density_pos x ⟨hx.1.le,hx.2.le.trans hs.2.le⟩
      dsimp [V,W,maxDensity]
      rw [stop_one h k hx.1 (hx.2.le.trans hs.2.le) hx.2.le]
      positivity [sub_pos.mpr hlt]
    · exact hs.1
  · exact intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2.le
      ((ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => hsub hx))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hV)
private lemma stop_parts {T F f} (h : Distribution T F f) (k : ℕ) {t x : ℝ}
    (ht : t ∈ seg T) (hx : x ∈ Ioc 0 T) :
    2 * (∫ s in 0..min t x, givenCDF k F x s * s * givenDensity k F f x s) =
      t * stop k F x t ^ 2 - ∫ s in 0..t, stop k F x s ^ 2 := by
  let u := min t x
  have hu : 0 ≤ u := le_min ht.1 hx.1.le
  have hut : u ≤ t := min_le_left _ _
  have hux : u ≤ x := min_le_right _ _
  have hG : Continuous (givenCDF k F x) := (h.cdf_cont.pow _).div_const _
  have hd : ContinuousOn (givenDensity k F f x) (seg u) :=
    ((continuousOn_const.mul (h.cdf_cont.pow _).continuousOn).mul
      (h.density_cont.mono (Icc_subset_Icc le_rfl (hut.trans ht.2)))).div_const _
  have H := parts hu hG hd (fun s hs => givenD h k x ⟨hs.1,hs.2.trans_le (hut.trans ht.2)⟩)
  have h₁ : (∫ s in 0..u, stop k F x s ^ 2) = ∫ s in 0..u, givenCDF k F x s ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    simp [stop, min_eq_left (hs.2.trans hux)]
  have h₂ : (∫ s in u..t, stop k F x s ^ 2) = (t-u)*stop k F x t^2 := by
    calc
      _ = ∫ _s in u..t, stop k F x t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hut] at hs
        by_cases htx : t ≤ x
        · have he : s = t := le_antisymm hs.2 (by simpa [u,min_eq_left htx] using hs.1)
          rw [he]
        · have hxt := le_of_not_ge htx
          have hxs : x ≤ s := by simpa [u,min_eq_right hxt] using hs.1
          simp [stop,min_eq_right hxs,min_eq_right hxt]
      _ = _ := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun s => stop k F x s ^ 2) ((stop_cont h k x).pow 2 |>.intervalIntegrable 0 u)
    ((stop_cont h k x).pow 2 |>.intervalIntegrable u t), h₁, h₂]
  change 2 * _ = t * givenCDF k F x u ^ 2 - (_ + (t-u)*givenCDF k F x u ^ 2)
  linarith

private lemma prod_int {T F f} (h : Distribution T F f) (k : ℕ) {t : ℝ} (ht : t ∈ seg T) :
    Integrable (fun z : ℝ × ℝ => maxDensity k F f z.1 * stop k F z.1 z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 t))) := by
  apply ((weight_int h k le_rfl (ht.1.trans ht.2) le_rfl).abs.comp_fst (volume.restrict (Ioc 0 t))).mono'
    (((weight_meas h k).comp measurable_fst).mul ((stop_meas h k).pow_const 2)).aestronglyMeasurable
  filter_upwards with z
  change ‖maxDensity k F f z.1 * stop k F z.1 z.2 ^ 2‖ ≤ |maxDensity k F f z.1|
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (stop k F z.1 z.2))]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (stop_unit h k _ _).1 (stop_unit h k _ _).2)

private lemma gap_eq {T F f} (h : Distribution T F f) (k : ℕ) {t : ℝ} (ht : t ∈ seg T) :
    2 * gap k F f T t =
      (∫ s in 0..t, variance k F f T s) - t * variance k F f T t := by
  let W := maxDensity k F f
  let Z := stop k F
  let G := secondCDF k F
  let g := secondDensity k F f
  let B := fun x => ∫ s in 0..min t x, givenCDF k F x s * s * givenDensity k F f x s
  let U := fun s => ∫ x in 0..T, W x * Z x s ^ 2
  let M := fun x => ∫ s in 0..t, W x * Z x s ^ 2
  have hT := ht.1.trans ht.2
  have hM : IntervalIntegrable M volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    simpa only [M, W, Z, IntegrableOn, intervalIntegral.integral_of_le ht.1] using (prod_int h k ht).integral_prod_left
  have hswitch : (∫ x in 0..T, M x) = ∫ s in 0..t, U s := by
    simp only [M,U,intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le ht.1]
    exact integral_integral_swap (f := fun x s => W x * Z x s ^ 2) (prod_int h k ht)
  have hW : IntervalIntegrable (fun x => W x * Z x t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (weighted_int h k 2 le_rfl hT le_rfl)
  have hR : 2 * (∫ x in 0..T, W x * B x) = t * U t - ∫ s in 0..t, U s := by
    rw [← hswitch]
    change _ = t*(∫ x in 0..T, W x * Z x t ^ 2) - _
    rw [← intervalIntegral.integral_const_mul t, ← intervalIntegral.integral_sub (hW.const_mul t) hM,
      ← intervalIntegral.integral_const_mul (2:ℝ)]
    rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 T) measurableSet_Ioc] with x hx
    have hP : 2*B x = t * Z x t^2 - ∫ s in 0..t, Z x s^2 := stop_parts h k ht hx
    change 2*(W x * B x) = t*(W x*Z x t^2) - ∫ s in 0..t, W x * Z x s ^ 2
    rw [intervalIntegral.integral_const_mul]
    linear_combination W x * hP
  have hL := parts ht.1 (second_cont h k)
    ((secondD_cont h k).mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => secondD h k ⟨hs.1,hs.2.trans_le ht.2⟩)
  have hU : Continuous U := by
    convert (variance_cont h k hT).add ((second_cont h k).pow 2) using 1
    ext s
    simp [variance,U,W,Z]
  change 2*((∫ s in 0..t, G s * s * g s) - ∫ x in 0..T, W x * B x) =
    (∫ s in 0..t, U s-G s^2) - t*(U t-G t^2)
  rw [intervalIntegral.integral_sub (g := fun s => G s ^ 2) (hU.intervalIntegrable ..) (((second_cont h k).pow 2).intervalIntegrable ..)]
  change 2*(∫ s in 0..t, G s * s * g s) = t * G t^2 - ∫ s in 0..t, G s^2 at hL
  linarith
private lemma crossing {T : ℝ} (hT : 0 < T) (V : ℝ → ℝ) (hV : Continuous V)
    (h₀ : V 0 = 0) (h₁ : V T = 0) (hpos : ∀ s ∈ Ioo 0 T, 0 < V s) :
    let H := fun t => (∫ s in 0..t, V s) - t * V t
    0 < H T ∧ ∃ u c, 0 < u ∧ u < c ∧ c < T ∧ H u < 0 ∧ H c = 0 := by
  let H := fun t => (∫ s in 0..t, V s) - t * V t
  have hH : Continuous H :=
    (intervalIntegral.continuous_primitive (fun a b => hV.intervalIntegrable a b) 0).sub (continuous_id.mul hV)
  have hHT : 0 < H T := by
    simpa [H,h₁] using intervalIntegral.intervalIntegral_pos_of_pos_on (hV.intervalIntegrable 0 T) hpos hT
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 T) ⟨0,le_rfl,hT.le⟩ hV.continuousOn
  have hmid : T/2 ∈ Ioo 0 T := ⟨by linarith,by linarith⟩
  have hVu : 0 < V u := (hpos _ hmid).trans_le (hm (Ioo_subset_Icc_self hmid))
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (fun e => by rw [← e,h₀] at hVu; exact hVu.false)
  have huT : u < T := lt_of_le_of_ne hu.2 (fun e => by rw [e,h₁] at hVu; exact hVu.false)
  have hHu : H u < 0 := by
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ => V u) hu0 hV.continuousOn continuousOn_const
      (fun x hx => hm ⟨hx.1.le,hx.2.trans huT.le⟩)
      ⟨0,⟨le_rfl,hu0.le⟩,by simpa [h₀] using hVu⟩
    simpa [H,sub_neg] using hi
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc huT.le hH.continuousOn (show 0 ∈ Icc (H u) (H T) from ⟨hHu.le,hHT.le⟩)
  refine ⟨hHT,u,c,hu0,lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_,hHu,he⟩
  · intro e
    rw [← e] at he
    linarith
  · intro e
    rw [e] at he
    linarith

private lemma resolved {T F f} (hT : 0 < T) (h : Distribution T F f) (k : ℕ) :
    0 < gap k F f T T ∧
    ∃ u c, 0 < u ∧ u < c ∧ c < T ∧ gap k F f T u < 0 ∧ gap k F f T c = 0 := by
  obtain ⟨h₁,u,c,hu,huc,hc,hu',hc'⟩ := crossing hT (variance k F f T)
    (variance_cont h k hT.le) (variance_start h k hT.le) (variance_end h k hT.le)
    (fun _ hs => variance_pos h k hs)
  have H₁ := gap_eq h k (t := T) ⟨hT.le,le_rfl⟩
  have H₂ := gap_eq h k (t := u) ⟨hu.le,(huc.trans hc).le⟩
  have H₃ := gap_eq h k (t := c) ⟨(hu.trans huc).le,hc.le⟩
  exact ⟨by linarith,u,c,hu,huc,hc,by linarith,by linarith⟩

end OMA.S_mo_197896

open OMA.S_mo_197896

theorem OMA.solution : type_of% @OMA.S_mo_197896.main := by
  intro k T F f hT h
  obtain ⟨_,u,c,hu,huc,hc,_,he⟩ := resolved hT h k
  exact ⟨c,⟨hu.trans huc,hc⟩,he⟩
