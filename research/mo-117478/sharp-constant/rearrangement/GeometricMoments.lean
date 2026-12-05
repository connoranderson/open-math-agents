import LevelMoments
import EnergyMedian
import OMAStatements.S_mo_117478

namespace ExteriorGeometricMoments
open Set Function MeasureTheory OMA.S_mo_117478 ExteriorLevelMoments
open scoped ENNReal BigOperators

noncomputable abbrev halfVolume : Measure Space := volume.restrict half

/-- Concentric open balls, measured on the positive Euclidean half-space. -/
lemma half_ball_mass {r : ℝ} (hr : 0 ≤ r) :
    halfVolume.real (Metric.ball (0:Space) r) = 2*Real.pi/3*r^3 := by
  classical
  let A := Metric.ball (0:Space) r
  let g := A.indicator (fun _ : Space => (1:ℝ))
  have hA : MeasurableSet A := measurableSet_ball
  have hg : Integrable g := (integrable_indicator_iff hA).mpr
    (integrableOn_const (measure_ball_lt_top (μ:=volume)).ne)
  let R : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have pre : R ⁻¹' half = ExteriorMedian.left 0 := by
    ext x
    change 0 < (-x) 0 ↔ x 0 < 0
    simp
  have even (x : Space) : g (R x) = g x := by
    change A.indicator _ (-x) = A.indicator _ x
    by_cases h : ‖x‖ < r <;> simp [A,indicator,Metric.mem_ball,h]
  have eq : (∫ x in ExteriorMedian.left 0, g x) = ∫ x in half, g x := by
    rw [← pre]
    simpa only [even] using R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding g half
  have split := ExteriorMedian.split_integral hg 0
  change (∫ x in ExteriorMedian.left 0, g x) + (∫ x in half, g x) = ∫ x, g x at split
  rw [eq] at split
  have id (μ : Measure Space) : (∫ x, g x ∂μ) = μ.real A := by
    simp [g,integral_indicator_const _ hA,smul_eq_mul]
  rw [id,id] at split
  have whole : (volume : Measure Space).real A = r^3*(Real.pi*4/3) := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  change halfVolume.real A = _
  rw [whole] at split
  linarith

noncomputable def radiusOf (v : ℝ) := (3*v/(2*Real.pi))^(1/3 : ℝ)

lemma radiusOf_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ radiusOf v := Real.rpow_nonneg (by positivity) _

lemma radiusOf_cube {v : ℝ} (hv : 0 ≤ v) : (radiusOf v)^3 = 3*v/(2*Real.pi) := by
  unfold radiusOf
  rw [← Real.rpow_mul_natCast (by positivity) _ 3]
  norm_num

lemma radiusOf_monotone : MonotoneOn radiusOf (Ici 0) := by
  intro v hv w hw h
  change 0 ≤ v at hv
  change (3*v/(2*Real.pi))^(1/3:ℝ) ≤ (3*w/(2*Real.pi))^(1/3:ℝ)
  gcongr

lemma half_ball_radiusOf {v : ℝ} (hv : 0 ≤ v) :
    halfVolume.real (Metric.ball (0:Space) (radiusOf v)) = v := by
  rw [half_ball_mass (radiusOf_nonneg hv),radiusOf_cube hv]
  field_simp [Real.pi_ne_zero]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def gridRadius (μ : Measure X) (f : X → ℝ) (δ : ℝ) (i : ℕ) :=
  radiusOf (μ.real (super f ((i:ℝ)*δ)))

lemma gridRadius_antitone {f : X → ℝ} {B δ : ℝ} (hf : FiniteProfile μ f B) (hδ : 0 ≤ δ) :
    Antitone (gridRadius μ f δ) := by
  intro i j hi
  apply radiusOf_monotone measureReal_nonneg measureReal_nonneg
  apply measureReal_mono
  · intro x hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ) hx
  · apply measure_ne_top_of_subset _ hf.finite
    intro x hx
    exact lt_of_le_of_lt (show (0:ℝ) ≤ (i:ℝ)*δ by positivity) hx

lemma gridRadius_top {f : X → ℝ} {B δ : ℝ} {N : ℕ}
    (hf : FiniteProfile μ f B) (cover : B ≤ (N:ℝ)*δ) : gridRadius μ f δ N = 0 := by
  have h : super f ((N:ℝ)*δ) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h =>
    (not_lt_of_ge ((hf.bounded x).trans cover)) h
  simp [gridRadius,h,radiusOf]

def ring (R : ℕ → ℝ) (i : ℕ) := Metric.ball (0:Space) (R i) \ Metric.ball 0 (R (i+1))
lemma ring_measurable (R : ℕ → ℝ) (i : ℕ) : MeasurableSet (ring R i) := measurableSet_ball.diff measurableSet_ball

lemma ring_mem {R : ℕ → ℝ} {i : ℕ} {x : Space} : x ∈ ring R i ↔ R (i+1) ≤ ‖x‖ ∧ ‖x‖ < R i := by
  simp [ring,Metric.mem_ball,and_comm]

lemma ring_zero_inner {R : ℕ → ℝ} {i : ℕ} (h : R (i+1) = 0) :
    ring R i = Metric.ball (0:Space) (R i) := by simp [ring,h]

lemma ring_equal_empty {R : ℕ → ℝ} {i : ℕ} (h : R i = R (i+1)) :
    ring R i = ∅ := by simp [ring,h]

lemma ring_finite (R : ℕ → ℝ) (i : ℕ) : halfVolume (ring R i) ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset (measure_ball_lt_top (μ:=halfVolume)).ne

lemma rings_disjoint {R : ℕ → ℝ} (anti : Antitone R) (N : ℕ) :
    Pairwise (Disjoint on (fun i : Fin N => ring R i)) := by
  have h {i j : Fin N} (hij : i < j) : Disjoint (ring R i) (ring R j) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact (not_lt_of_ge ((anti (show i.val+1 ≤ j.val from hij)).trans (ring_mem.mp hxi).1)) (ring_mem.mp hxj).2
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim h (fun hji => (h hji).symm)

private lemma find_ring (R : ℕ → ℝ) (r : ℝ) (n : ℕ) (start : r < R 0) (stop : R n ≤ r) :
    ∃ i < n, R (i+1) ≤ r ∧ r < R i := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases hn : R n ≤ r
    · obtain ⟨i,hi,h0,h1⟩ := ih hn
      exact ⟨i,by omega,h0,h1⟩
    · exact ⟨n,Nat.lt_succ_self _,stop,lt_of_not_ge hn⟩

lemma ring_union {R : ℕ → ℝ} (anti : Antitone R) {N : ℕ} (top : R N = 0) :
    (⋃ i : Fin N, ring R i) = Metric.ball (0:Space) (R 0) := by
  ext x
  simp only [mem_iUnion,Metric.mem_ball,dist_zero_right]
  constructor
  · rintro ⟨i,hi⟩
    exact (ring_mem.mp hi).2.trans_le (anti (Nat.zero_le _))
  · intro hx
    obtain ⟨i,hi,h₁,h₂⟩ := find_ring R ‖x‖ N hx (top ▸ norm_nonneg x)
    exact ⟨⟨i,hi⟩,ring_mem.mpr ⟨h₁,h₂⟩⟩

lemma ring_mass {R : ℕ → ℝ} (anti : Antitone R) (i : ℕ) :
    halfVolume.real (ring R i) = halfVolume.real (Metric.ball (0:Space) (R i)) -
      halfVolume.real (Metric.ball (0:Space) (R (i+1))) :=
  measureReal_sdiff (Metric.ball_subset_ball (anti (Nat.le_succ i))) measurableSet_ball
    (measure_ball_lt_top (μ:=halfVolume)).ne

lemma ring_mass_of_ball_masses {f : X → ℝ} {B δ : ℝ} {N : ℕ} {R : ℕ → ℝ}
    (hf : FiniteProfile μ f B) (hδ : 0 ≤ δ) (anti : Antitone R)
    (balls : ∀ j : ℕ, j ≤ N → halfVolume.real (Metric.ball (0:Space) (R j)) = μ.real (super f ((j:ℝ)*δ)))
    (i : Fin N) : halfVolume.real (ring R i) = μ.real (bin f δ i) := by
  rw [ring_mass anti,bin_mass_eq_sub hf hδ,balls i i.isLt.le,balls _ i.isLt]

lemma grid_ring_mass {f : X → ℝ} {B δ : ℝ} (hf : FiniteProfile μ f B) (hδ : 0 ≤ δ) (i : ℕ) :
    halfVolume.real (ring (gridRadius μ f δ) i) = μ.real (bin f δ i) := by
  rw [ring_mass (gridRadius_antitone hf hδ),bin_mass_eq_sub hf hδ]
  simp only [gridRadius,half_ball_radiusOf measureReal_nonneg]

/-- Only transitions whose inner ball has positive radius are used. -/
abbrev Active (R : ℕ → ℝ) (N : ℕ) := {j : Fin N // 0 < R (j.val+1)}

private theorem active_sum (R : ℕ → ℝ) (N : ℕ) (g : Fin N → ℝ) :
    (∑ j : Active R N, g j.val) = ∑ j : Fin N, if 0 < R (j.val+1) then g j else 0 := by
  rw [← Finset.sum_filter]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Fin N => 0 < R (j.val+1)) g)

private lemma count_lt {N : ℕ} (i : Fin N) (δ : ℝ) :
    (∑ j : Fin N, (if (j < i) then δ else 0)) = (i.val:ℝ)*δ := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
  rw [h,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul]

private lemma count_le {N : ℕ} (i : Fin N) (δ : ℝ) :
    (∑ j : Fin N, (if (j ≤ i) then δ else 0)) = ((i.val+1:ℕ):ℝ)*δ := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i := by ext; simp
  rw [h,Finset.sum_const,Fin.card_Iic,nsmul_eq_mul]

/-- The pointwise bounds supplied by the finite shell constructor. -/
def LayerBounds (R : ℕ → ℝ) (N : ℕ) (δ : ℝ) (F : Space → ℝ) : Prop := ∀ x,
  (∑ j : Active R N, if ‖x‖ ≤ R (j.val.val+1) then δ else 0) ≤ F x ∧
  F x ≤ ∑ j : Active R N, if ‖x‖ < R j.val.val then δ else 0

theorem ring_band {R : ℕ → ℝ} {N : ℕ} {δ : ℝ} {F : Space → ℝ} (anti : Antitone R)
    (hδ : 0 ≤ δ) (layers : LayerBounds R N δ F) {i : Fin N} {x : Space} (hx : x ∈ ring R i) :
    (i.val:ℝ)*δ ≤ F x ∧ F x ≤ ((i.val+1:ℕ):ℝ)*δ := by
  obtain ⟨inner,outer⟩ := ring_mem.mp hx
  obtain ⟨lo,hi⟩ := layers x
  rw [active_sum R N (fun j => if ‖x‖ ≤ R (j.val+1) then δ else 0)] at lo
  rw [active_sum R N (fun j => if ‖x‖ < R j.val then δ else 0)] at hi
  constructor
  · rw [← count_lt i]
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans lo
    by_cases h : j < i
    · have hj : j.val+1 ≤ i.val := h
      have hle : ‖x‖ < R (j.val+1) := outer.trans_le (anti hj)
      simp [h,hle.le,(norm_nonneg x).trans_lt hle]
    · simp only [if_neg h]
      split_ifs <;> linarith
  · rw [← count_le i]
    refine hi.trans (Finset.sum_le_sum (fun j _ => ?_))
    by_cases h : j ≤ i
    · simp only [if_pos h]
      split_ifs <;> linarith
    · have hj : i.val+1 ≤ j.val := lt_of_not_ge h
      have hle : R j.val ≤ ‖x‖ := (anti hj).trans inner
      simp [h,not_lt_of_ge hle]

theorem off_rings {R : ℕ → ℝ} {N : ℕ} {δ : ℝ} {F : Space → ℝ} (anti : Antitone R)
    (top : R N = 0) (hδ : 0 ≤ δ) (layers : LayerBounds R N δ F) :
    ∀ x, x ∉ ⋃ i : Fin N, ring R i → F x = 0 := by
  intro x hx
  rw [ring_union anti top] at hx
  have hr : R 0 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
  obtain ⟨lo,hi⟩ := layers x
  have upper (j : Active R N) : ¬ ‖x‖ < R j.val.val := not_lt_of_ge ((anti (Nat.zero_le _)).trans hr)
  simp only [upper,if_false,Finset.sum_const_zero] at hi
  exact le_antisymm hi ((Finset.sum_nonneg (fun j _ => by split_ifs <;> linarith)).trans lo)

/-- The geometric half-annuli and the transition bounds alone control each full moment. -/
theorem compare_layer_moments {f : X → ℝ} {δ : ℝ} {N p : ℕ}
    (hf : FiniteProfile μ f ((N:ℝ)*δ)) (hδ : 0 ≤ δ) (hp : p ≠ 0)
    {R : ℕ → ℝ} (anti : Antitone R) (top : R N = 0)
    (matched : ∀ i : Fin N, halfVolume.real (ring R i) = μ.real (bin f δ i))
    {F : Space → ℝ} (hm : Measurable F) (layers : LayerBounds R N δ F) :
    |(∫ x, (f x)^p ∂μ) - (∫ x in half, (F x)^p)| ≤
      μ.real (super f 0)*(δ*p*((N:ℝ)*δ)^(p-1)) := by
  apply compare_shell_moments hf hm hp hδ le_rfl (fun i : Fin N => ring R i)
    (fun i => ring_measurable R i) (rings_disjoint anti N) (fun i => ring_finite R i)
    (off_rings anti top hδ layers) _ matched
  intro i x hx
  obtain ⟨lo,hi⟩ := ring_band anti hδ layers hx
  exact ⟨lo,hi,hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ N from i.isLt)) hδ)⟩

/-- The moment comparison can use prescribed half-ball volumes at each grid point,
independently of how the radii were selected. -/
theorem compare_half_ball_grid {f : X → ℝ} {δ : ℝ} {N p : ℕ}
    (hf : FiniteProfile μ f ((N:ℝ)*δ)) (hδ : 0 ≤ δ) (hp : p ≠ 0)
    {R : ℕ → ℝ} (anti : Antitone R) (top : R N = 0)
    (balls : ∀ j : ℕ, j ≤ N → halfVolume.real (Metric.ball (0:Space) (R j)) = μ.real (super f ((j:ℝ)*δ)))
    {F : Space → ℝ} (hm : Measurable F) (layers : LayerBounds R N δ F) :
    |(∫ x, (f x)^p ∂μ) - (∫ x in half, (F x)^p)| ≤
      μ.real (super f 0)*(δ*p*((N:ℝ)*δ)^(p-1)) :=
  compare_layer_moments hf hδ hp anti top (ring_mass_of_ball_masses hf hδ anti balls) hm layers

theorem grid_layer_moments {f : X → ℝ} {δ : ℝ} {N p : ℕ}
    (hf : FiniteProfile μ f ((N:ℝ)*δ)) (hδ : 0 ≤ δ) (hp : p ≠ 0)
    {F : Space → ℝ} (hm : Measurable F) (layers : LayerBounds (gridRadius μ f δ) N δ F) :
    |(∫ x, (f x)^p ∂μ) - (∫ x in half, (F x)^p)| ≤
      μ.real (super f 0)*(δ*p*((N:ℝ)*δ)^(p-1)) :=
  compare_layer_moments hf hδ hp (gridRadius_antitone hf hδ) (gridRadius_top hf le_rfl)
    (fun _ => grid_ring_mass hf hδ _) hm layers

/-- Refining the geometric construction preserves every positive integer moment in the limit. -/
theorem grid_layer_tendsto {f : X → ℝ} {B : ℝ} {δ : ℕ → ℝ} {N : ℕ → ℕ} {F : ℕ → Space → ℝ}
    {p : ℕ} (hf : FiniteProfile μ f B) (hp : p ≠ 0) (hδ : ∀ n, 0 ≤ δ n)
    (mesh : Filter.Tendsto δ Filter.atTop (nhds 0)) (span : ∀ n, (N n:ℝ)*δ n = B)
    (hm : ∀ n, Measurable (F n)) (layers : ∀ n, LayerBounds (gridRadius μ f (δ n)) (N n) (δ n) (F n)) :
    Filter.Tendsto (fun n => ∫ x in half, (F n x)^p) Filter.atTop (nhds (∫ x, (f x)^p ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => μ.real (super f 0)*(δ n*p*B^(p-1))) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs,abs_sub_comm]
    have ht : FiniteProfile μ f ((N n:ℝ)*δ n) := (span n).symm ▸ hf
    simpa only [span n] using grid_layer_moments ht (hδ n) hp (hm n) (layers n)
  · simpa using (tendsto_const_nhds (x := μ.real (super f 0))).mul
      ((mesh.mul_const (p:ℝ)).mul_const (B^(p-1)))

end ExteriorGeometricMoments
#print axioms ExteriorGeometricMoments.grid_ring_mass
#print axioms ExteriorGeometricMoments.ring_band
#print axioms ExteriorGeometricMoments.grid_layer_moments
#print axioms ExteriorGeometricMoments.grid_layer_tendsto
