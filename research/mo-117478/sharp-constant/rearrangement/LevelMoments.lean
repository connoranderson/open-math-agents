import Mathlib

/-! Quantitative moment comparison from finitely many level-set volumes. -/
namespace ExteriorLevelMoments
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

def super (f : X → ℝ) (t : ℝ) := {x | t < f x}

def bin (f : X → ℝ) (δ : ℝ) (i : ℕ) :=
  super f ((i:ℝ)*δ) \ super f (((i+1:ℕ):ℝ)*δ)

/-- No regularity of the level sets other than measurability is needed. -/
structure FiniteProfile (μ : Measure X) (f : X → ℝ) (B : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bounded : ∀ x, f x ≤ B
  finite : μ (super f 0) ≠ ∞

private lemma super_meas {f : X → ℝ} (hf : Measurable f) (t : ℝ) : MeasurableSet (super f t) :=
  measurableSet_lt measurable_const hf

omit [MeasurableSpace X] in
private lemma bin_mem {f : X → ℝ} {δ : ℝ} {i : ℕ} {x : X} :
    x ∈ bin f δ i ↔ (i:ℝ)*δ < f x ∧ f x ≤ ((i+1:ℕ):ℝ)*δ := by
  simp [bin,super,not_lt]

private lemma cover_aux {t δ : ℝ} (ht : 0 < t) (n : ℕ) (h : t ≤ (n:ℝ)*δ) :
    ∃ i < n, (i:ℝ)*δ < t ∧ t ≤ ((i+1:ℕ):ℝ)*δ := by
  induction n with
  | zero => simp at h; linarith
  | succ n ih =>
    by_cases hn : t ≤ (n:ℝ)*δ
    · obtain ⟨i,hi,h0,h1⟩ := ih hn
      exact ⟨i,by omega,h0,h1⟩
    · exact ⟨n,Nat.lt_succ_self _,lt_of_not_ge hn,h⟩

omit [MeasurableSpace X] in
private lemma bin_subset {f : X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) :
    bin f δ i ⊆ super f 0 := fun _ hx => lt_of_le_of_lt (by positivity) (bin_mem.mp hx).1

omit [MeasurableSpace X] in
private lemma union_bins {f : X → ℝ} {B δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (hb : ∀ x, f x ≤ B) (cover : B ≤ (N:ℝ)*δ) :
    (⋃ i : Fin N, bin f δ i) = super f 0 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact bin_subset hδ i hi
  · intro hx
    obtain ⟨i,hi,h0,h1⟩ := cover_aux hx N ((hb x).trans cover)
    exact ⟨⟨i,hi⟩,bin_mem.mpr ⟨h0,h1⟩⟩

omit [MeasurableSpace X] in
private lemma disjoint_bins {f : X → ℝ} {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) :
    Pairwise (Disjoint on (fun i : Fin N => bin f δ i)) := by
  have h {i j : Fin N} (hij : i < j) : Disjoint (bin f δ i) (bin f δ j) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi : (i.val+1:ℕ) ≤ j.val := hij
    have ht := mul_le_mul_of_nonneg_right (show ((i.val+1:ℕ):ℝ) ≤ (j.val:ℝ) by exact_mod_cast hi) hδ
    exact (not_lt_of_ge ((bin_mem.mp hxi).2.trans ht)) (bin_mem.mp hxj).1
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim h (fun hji => (h hji).symm)

private lemma mass_sum {B δ : ℝ} {N : ℕ} {f : X → ℝ} (hf : FiniteProfile μ f B)
    (hδ : 0 ≤ δ) (cover : B ≤ (N:ℝ)*δ) :
    (∑ i : Fin N, μ.real (bin f δ i)) = μ.real (super f 0) := by
  rw [← union_bins hδ hf.bounded cover]
  exact (measureReal_iUnion_fintype (disjoint_bins hδ)
    (fun i => (super_meas hf.measurable _).diff (super_meas hf.measurable _))
    (fun i => measure_ne_top_of_subset (bin_subset hδ _) hf.finite)).symm

/-- The largest pointwise change of a power in one bin of width δ. -/
private lemma pow_gap {a x B δ : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ B) (hgap : x-a ≤ δ)
    (p : ℕ) : x^p ≤ a^p + δ*p*B^(p-1) := by
  have hx0 := ha.trans hax
  have hp : x^p-a^p ≤ (x-a)*p*x^(p-1) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hax _)),
      abs_of_nonneg (sub_nonneg.mpr hax),abs_of_nonneg hx0,abs_of_nonneg ha,max_eq_left hax]
      using (abs_pow_sub_pow_le x a p)
  have he : (x-a)*p*x^(p-1) ≤ δ*p*B^(p-1) := by
    have hδ := (sub_nonneg.mpr hax).trans hgap
    gcongr
  linarith

noncomputable def lowerSum (μ : Measure X) (f : X → ℝ) (N : ℕ) (δ : ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin N, μ.real (bin f δ i) * ((i.val:ℝ)*δ)^p

/-- Bound the moments on a measurable partition. A cell may contain either endpoint
of its closed band, so flat regions can be assigned to either adjacent shell. -/
theorem bounds_from_cells {f : X → ℝ} {B δ : ℝ} {N p : ℕ}
    (hf : Measurable f) (hp : p ≠ 0) (hδ : 0 ≤ δ) (cell : Fin N → Set X)
    (hm : ∀ i, MeasurableSet (cell i)) (hd : Pairwise (Disjoint on cell))
    (hfin : ∀ i, μ (cell i) ≠ ∞) (off : ∀ x, x ∉ ⋃ i, cell i → f x = 0)
    (band : ∀ i x, x ∈ cell i →
      (i.val:ℝ)*δ ≤ f x ∧ f x ≤ ((i.val+1:ℕ):ℝ)*δ ∧ f x ≤ B) :
    (∑ i, μ.real (cell i)*((i.val:ℝ)*δ)^p) ≤ (∫ x, (f x)^p ∂μ) ∧
    (∫ x, (f x)^p ∂μ) ≤ (∑ i, μ.real (cell i)*((i.val:ℝ)*δ)^p) +
      (∑ i, μ.real (cell i))*(δ*p*B^(p-1)) := by
  let e := δ*p*B^(p-1)
  let v (i : Fin N) := ((i.val:ℝ)*δ)^p
  have hi (i : Fin N) : IntegrableOn (fun x => (f x)^p) (cell i) μ := by
    apply Measure.integrableOn_of_bounded (hfin i) (hf.pow_const p).aestronglyMeasurable (M:=B^p)
    filter_upwards [ae_restrict_mem (μ:=μ) (hm i)] with x hx
    obtain ⟨low,_,high⟩ := band i x hx
    have pos : 0 ≤ f x := le_trans (by positivity) low
    rw [Real.norm_of_nonneg (pow_nonneg pos p)]
    exact pow_le_pow_left₀ pos high p
  have dec : (∫ x, (f x)^p ∂μ) = ∑ i : Fin N, ∫ x in cell i, (f x)^p ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=μ) (s:=⋃ i, cell i)
      (f:=fun x => (f x)^p) (fun x hx => by rw [off x hx,zero_pow hp])).symm.trans
      (integral_iUnion_fintype hm hd hi)
  have lower (i : Fin N) : μ.real (cell i)*v i ≤ ∫ x in cell i, (f x)^p ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on (integrableOn_const (hfin i)) (hi i) (hm i)
    exact fun x hx => pow_le_pow_left₀ (by positivity) (band i x hx).1 p
  have upper (i : Fin N) : (∫ x in cell i, (f x)^p ∂μ) ≤ μ.real (cell i)*(v i+e) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on (hi i) (integrableOn_const (hfin i)) (hm i)
    intro x hx
    obtain ⟨low,high,cap⟩ := band i x hx
    apply pow_gap (by positivity) low cap _ p
    push_cast at high
    linarith
  rw [dec]
  refine ⟨Finset.sum_le_sum (fun i _ => lower i), (Finset.sum_le_sum (fun i _ => upper i)).trans_eq ?_⟩
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]

/-- The lower bin sum underestimates the integral; the error is linear in the mesh size. -/
theorem moment_bounds {f : X → ℝ} {B δ : ℝ} {N p : ℕ} (hf : FiniteProfile μ f B)
    (hp : p ≠ 0) (hδ : 0 ≤ δ) (cover : B ≤ (N:ℝ)*δ) :
    lowerSum μ f N δ p ≤ (∫ x, (f x)^p ∂μ) ∧
    (∫ x, (f x)^p ∂μ) ≤ lowerSum μ f N δ p + μ.real (super f 0)*(δ*p*B^(p-1)) := by
  have h := bounds_from_cells (μ:=μ) hf.measurable hp hδ (fun i : Fin N => bin f δ i)
    (fun i => (super_meas hf.measurable _).diff (super_meas hf.measurable _))
    (disjoint_bins hδ) (fun i => measure_ne_top_of_subset (bin_subset hδ i) hf.finite)
    (fun x hx => by
      rw [union_bins hδ hf.bounded cover] at hx
      exact le_antisymm (le_of_not_gt hx) (hf.nonneg x))
    (fun i x hx => ⟨(bin_mem.mp hx).1.le,(bin_mem.mp hx).2,hf.bounded x⟩)
  rw [mass_sum hf hδ cover] at h
  exact h

/-- Compare with arbitrary measurable geometric shells of the prescribed bin masses.
The candidate may take a band endpoint on a set of positive measure. -/
theorem compare_shell_moments {f : X → ℝ} {g : Y → ℝ} {B δ : ℝ} {N p : ℕ}
    (hf : FiniteProfile μ f B) (hg : Measurable g) (hp : p ≠ 0) (hδ : 0 ≤ δ)
    (cover : B ≤ (N:ℝ)*δ) (shell : Fin N → Set Y)
    (hm : ∀ i, MeasurableSet (shell i)) (hd : Pairwise (Disjoint on shell))
    (hfin : ∀ i, ν (shell i) ≠ ∞) (off : ∀ y, y ∉ ⋃ i, shell i → g y = 0)
    (band : ∀ i y, y ∈ shell i →
      (i.val:ℝ)*δ ≤ g y ∧ g y ≤ ((i.val+1:ℕ):ℝ)*δ ∧ g y ≤ B)
    (matched : ∀ i, ν.real (shell i) = μ.real (bin f δ i)) :
    |(∫ x, (f x)^p ∂μ) - (∫ y, (g y)^p ∂ν)| ≤ μ.real (super f 0)*(δ*p*B^(p-1)) := by
  obtain ⟨lf,uf⟩ := moment_bounds hf hp hδ cover
  have h := bounds_from_cells hg hp hδ shell hm hd hfin off band
  simp only [matched] at h
  rw [mass_sum hf hδ cover] at h
  change lowerSum μ f N δ p ≤ _ ∧ _ ≤ lowerSum μ f N δ p + _ at h
  obtain ⟨lg,ug⟩ := h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- No condition is imposed on the measure of a level set, including a grid endpoint. -/
theorem compare_bin_moments {f : X → ℝ} {g : Y → ℝ} {B δ : ℝ} {N p : ℕ}
    (hf : FiniteProfile μ f B) (hg : FiniteProfile ν g B) (hp : p ≠ 0) (hδ : 0 ≤ δ)
    (cover : B ≤ (N:ℝ)*δ) (matched : ∀ i : Fin N, μ.real (bin f δ i) = ν.real (bin g δ i)) :
    |(∫ x, (f x)^p ∂μ) - (∫ y, (g y)^p ∂ν)| ≤ μ.real (super f 0)*(δ*p*B^(p-1)) := by
  obtain ⟨lf,uf⟩ := moment_bounds hf hp hδ cover
  obtain ⟨lg,ug⟩ := moment_bounds hg hp hδ cover
  have eqL : lowerSum μ f N δ p = lowerSum ν g N δ p := by simp only [lowerSum,matched]
  have eqM : μ.real (super f 0) = ν.real (super g 0) := by
    rw [← mass_sum hf hδ cover,← mass_sum hg hδ cover]
    simp only [matched]
  rw [← eqL,← eqM] at ug
  rw [← eqL] at lg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma bin_mass_eq_sub {f : X → ℝ} {B δ : ℝ} (hf : FiniteProfile μ f B) (hδ : 0 ≤ δ) (i : ℕ) :
    μ.real (bin f δ i) = μ.real (super f ((i:ℝ)*δ)) - μ.real (super f (((i+1:ℕ):ℝ)*δ)) := by
  apply measureReal_sdiff
  · intro x hx
    have hh : (i:ℝ)*δ ≤ ((i+1:ℕ):ℝ)*δ := by push_cast; nlinarith
    exact lt_of_le_of_lt hh hx
  · exact super_meas hf.measurable _
  · exact measure_ne_top_of_subset (fun x hx => (show 0 < f x from lt_of_le_of_lt (by positivity) hx)) hf.finite

/-- Knowing only the volumes of the strict superlevel sets on the grid suffices.
Atoms at an upper bin endpoint belong to the bin on its left. -/
theorem compare_grid_moments {f : X → ℝ} {g : Y → ℝ} {B δ : ℝ} {N p : ℕ}
    (hf : FiniteProfile μ f B) (hg : FiniteProfile ν g B) (hp : p ≠ 0) (hδ : 0 ≤ δ)
    (cover : B ≤ (N:ℝ)*δ)
    (matched : ∀ i : ℕ, i ≤ N → μ.real (super f ((i:ℝ)*δ)) = ν.real (super g ((i:ℝ)*δ))) :
    |(∫ x, (f x)^p ∂μ) - (∫ y, (g y)^p ∂ν)| ≤ μ.real (super f 0)*(δ*p*B^(p-1)) := by
  apply compare_bin_moments hf hg hp hδ cover
  intro i
  rw [bin_mass_eq_sub hf hδ,bin_mass_eq_sub hg hδ,matched i i.isLt.le,matched (i+1 : ℕ) i.isLt]

theorem second_fourth_bounds {f : X → ℝ} {g : Y → ℝ} {B δ : ℝ} {N : ℕ}
    (hf : FiniteProfile μ f B) (hg : FiniteProfile ν g B) (hδ : 0 ≤ δ)
    (cover : B ≤ (N:ℝ)*δ)
    (matched : ∀ i : ℕ, i ≤ N → μ.real (super f ((i:ℝ)*δ)) = ν.real (super g ((i:ℝ)*δ))) :
    |(∫ x, (f x)^2 ∂μ) - (∫ y, (g y)^2 ∂ν)| ≤ 2*B*δ*μ.real (super f 0) ∧
    |(∫ x, (f x)^4 ∂μ) - (∫ y, (g y)^4 ∂ν)| ≤ 4*B^3*δ*μ.real (super f 0) := by
  constructor
  · convert compare_grid_moments hf hg (by decide : 2 ≠ 0) hδ cover matched using 1
    norm_num
    ring
  · convert compare_grid_moments hf hg (by decide : 4 ≠ 0) hδ cover matched using 1
    norm_num
    ring

/-- A compact continuous test supplies the finite-measure hypothesis on every restricted domain. -/
theorem finiteProfile_abs_compact {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasureOnCompacts ρ] (s : Set Z)
    {u : Z → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    ∃ B : ℝ, FiniteProfile (ρ.restrict s) (fun x => |u x|) B := by
  obtain ⟨B,hB⟩ := hu.bounded_above_of_compact_support hc
  refine ⟨B,⟨hu.abs.measurable,fun _ => abs_nonneg _,hB,?_⟩⟩
  have hs : super (fun x => |u x|) 0 ⊆ tsupport u := by
    intro x hx
    exact subset_tsupport u ((abs_pos.mp hx) : u x ≠ 0)
  exact measure_ne_top_of_subset hs ((show IsCompact (tsupport u) from hc).measure_ne_top)

private theorem moment_limit_of_error {a M B : ℝ} {p : ℕ} {A δ : ℕ → ℝ}
    (mesh : Tendsto δ atTop (𝓝 0)) (error : ∀ n, |a-A n| ≤ M*(δ n*p*B^(p-1))) :
    Tendsto A atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => M*(δ n*p*B^(p-1))) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs,abs_sub_comm]
    exact error n
  · simpa using (tendsto_const_nhds (x := M)).mul ((mesh.mul_const (p:ℝ)).mul_const (B^(p-1)))

/-- Profiles matching the same source on finer grids converge in all positive integral
moments, even if they do not converge pointwise on their respective domains. -/
theorem tendsto_moment {f : X → ℝ} {g : ℕ → Y → ℝ} {B : ℝ} {δ : ℕ → ℝ} {N : ℕ → ℕ} {p : ℕ}
    (hf : FiniteProfile μ f B) (hg : ∀ n, FiniteProfile ν (g n) B)
    (hp : p ≠ 0) (hδ : ∀ n, 0 ≤ δ n) (mesh : Tendsto δ atTop (𝓝 0))
    (cover : ∀ n, B ≤ (N n:ℝ)*δ n)
    (matched : ∀ n i : ℕ, i ≤ N n →
      μ.real (super f ((i:ℝ)*δ n)) = ν.real (super (g n) ((i:ℝ)*δ n))) :
    Tendsto (fun n => ∫ y, (g n y)^p ∂ν) atTop (𝓝 (∫ x, (f x)^p ∂μ)) := by
  exact moment_limit_of_error mesh (fun n => compare_grid_moments hf (hg n) hp (hδ n) (cover n) (matched n))

/-- A sequence of rival profiles defined on explicit shell partitions converges in moments
under mesh refinement, with closed endpoint bands allowed in every shell. -/
theorem tendsto_shell_moment {f : X → ℝ} {g : ℕ → Y → ℝ} {B : ℝ} {δ : ℕ → ℝ} {N : ℕ → ℕ} {p : ℕ}
    (hf : FiniteProfile μ f B) (hg : ∀ n, Measurable (g n)) (hp : p ≠ 0)
    (hδ : ∀ n, 0 ≤ δ n) (mesh : Tendsto δ atTop (𝓝 0)) (cover : ∀ n, B ≤ (N n:ℝ)*δ n)
    (shell : (n : ℕ) → Fin (N n) → Set Y)
    (hm : ∀ n i, MeasurableSet (shell n i)) (hd : ∀ n, Pairwise (Disjoint on shell n))
    (hfin : ∀ n i, ν (shell n i) ≠ ∞) (off : ∀ n y, y ∉ ⋃ i, shell n i → g n y = 0)
    (band : ∀ n i y, y ∈ shell n i →
      (i.val:ℝ)*δ n ≤ g n y ∧ g n y ≤ ((i.val+1:ℕ):ℝ)*δ n ∧ g n y ≤ B)
    (matched : ∀ n i, ν.real (shell n i) = μ.real (bin f (δ n) i)) :
    Tendsto (fun n => ∫ y, (g n y)^p ∂ν) atTop (𝓝 (∫ x, (f x)^p ∂μ)) :=
  moment_limit_of_error mesh (fun n => compare_shell_moments hf (hg n) hp (hδ n) (cover n)
    (shell n) (hm n) (hd n) (hfin n) (off n) (band n) (matched n))

end ExteriorLevelMoments
#print axioms ExteriorLevelMoments.compare_shell_moments
#print axioms ExteriorLevelMoments.compare_bin_moments
#print axioms ExteriorLevelMoments.second_fourth_bounds
#print axioms ExteriorLevelMoments.tendsto_moment
#print axioms ExteriorLevelMoments.tendsto_shell_moment
#print axioms ExteriorLevelMoments.finiteProfile_abs_compact
