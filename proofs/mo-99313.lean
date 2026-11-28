import OMAStatements.S_mo_99313
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped Topology ProbabilityTheory
namespace OMA.S_mo_99313
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {I : Ω → Fin n} {X : Fin n → Ω → ℝ}

private noncomputable def hit (I : Ω → Fin n) (i : Fin n) (ω : Ω) : ℝ :=
  if I ω=i then 1 else 0

private lemma hit_set (hI : Measurable I) (i : Fin n) : MeasurableSet {ω | I ω=i} :=
  hI (measurableSet_singleton i)

omit [MeasurableSpace Ω] in
private lemma hit_indicator (i : Fin n) : hit I i = {ω | I ω=i}.indicator (fun _ => (1:ℝ)) := by
  ext ω
  by_cases h : I ω=i <;> simp [hit, Set.indicator, h]

private lemma hit_lp (hI : Measurable I) (i : Fin n) : MemLp (hit I i) 2 μ := by
  rw [hit_indicator]
  exact (memLp_const 1).indicator (hit_set hI i)

omit [IsProbabilityMeasure μ] in
private lemma hit_int (hI : Measurable I) (i : Fin n) :
    (∫ ω, hit I i ω ∂μ)=winProb μ I i := by
  rw [hit_indicator]
  exact integral_indicator_one (hit_set hI i)

private lemma hit_var (hI : Measurable I) (i : Fin n) :
    variance (hit I i) μ = winProb μ I i * (1-winProb μ I i) := by
  rw [variance_eq_sub (hit_lp hI i), hit_int hI i]
  have he : hit I i ^ 2 = hit I i := by
    ext ω
    simp [hit,Pi.pow_apply]
  rw [he, hit_int hI i]
  ring

private lemma hit_sum (hI : Measurable I) : ∑ i, winProb μ I i = 1 := by
  simp_rw [← hit_int hI]
  rw [← integral_finsetSum]
  · simp [hit]
  · intro i _
    exact (hit_lp hI i).integrable (by norm_num)

private lemma cov_bound {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    covariance Y Z μ ^ 2 ≤ variance Y μ * variance Z μ := by
  have he : ∀ t : ℝ, 0 ≤ variance Z μ * (t*t) + 2*covariance Y Z μ*t + variance Y μ := by
    intro t
    have H := variance_nonneg (fun ω => Y ω + t * Z ω) μ
    rw [variance_fun_add hY (hZ.const_mul t), variance_const_mul, covariance_const_mul_right] at H
    linarith only [H]
  have := discrim_le_zero he
  unfold discrim at this
  linarith only [this]

private lemma hit_cov (hI : Measurable I) (hX : ∀ i, MemLp (X i) 2 μ) (i : Fin n) :
    covariance (X i) (hit I i) μ ≤
      Real.sqrt (variance (X i) μ) * Real.sqrt (winProb μ I i*(1-winProb μ I i)) := by
  have H := cov_bound (hX i) (hit_lp hI i)
  rw [hit_var hI] at H
  simpa only [Real.sqrt_mul (variance_nonneg (X i) μ)] using Real.le_sqrt_of_sq_le H

private lemma win_cov (hX : ∀ i, MemLp (X i) 2 μ) (hw : Wins μ X I) (j : Fin n) :
    mean μ X j - ∑ i, mean μ X i * winProb μ I i ≤
      ∑ i, covariance (X i) (hit I i) μ := by
  have hi (i) : Integrable (fun ω => X i ω * hit I i ω) μ := (hX i).integrable_mul (hit_lp hw.1 i)
  have he : mean μ X j ≤ ∑ i, ∫ ω, X i ω * hit I i ω ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_mono_ae ((hX j).integrable (by norm_num))
      (integrable_finsetSum _ (fun i _ => hi i))
    filter_upwards [hw.2] with ω hω
    simpa [hit, mul_ite] using hω j
  simp_rw [covariance_eq_sub (hX _) (hit_lp hw.1 _), hit_int hw.1]
  rw [sum_sub_distrib]
  exact sub_le_sub_right he _
private lemma winner_mean (hn : 0<n) (hX : ∀ i, MemLp (X i) 2 μ)
    (hw : Wins μ X I) (j : Fin n) :
    mean μ X j - ∑ i, mean μ X i * winProb μ I i ≤
      Real.sqrt (1-1/(n:ℝ)) * Real.sqrt (∑ i, variance (X i) μ) := by
  let p := winProb μ I
  have hps : ∑ i, p i=1 := hit_sum hw.1
  have hprob (i) : 0≤p i*(1-p i) := by
    change 0 ≤ winProb μ I i * (1-winProb μ I i)
    rw [← hit_var hw.1]
    exact variance_nonneg _ _
  have htotal : ∑ i, p i*(1-p i) ≤ 1-1/(n:ℝ) := by
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have hh := sum_mul_sq_le_sq_mul_sq univ p (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hps] at hh
    have hp2 : 1/(n:ℝ) ≤ ∑ i, p i^2 := (div_le_iff₀ hn').mpr (by linarith)
    calc
      _ = ∑ i, (p i-p i^2) := sum_congr rfl (fun _ _ => by ring)
      _ = (∑ i, p i) - (∑ i, p i^2) := sum_sub_distrib _ _
      _ ≤ _ := by rw [hps]; linarith
  calc
    _ ≤ ∑ i, covariance (X i) (hit I i) μ := win_cov hX hw j
    _ ≤ ∑ i, Real.sqrt (variance (X i) μ)*Real.sqrt (p i*(1-p i)) :=
      sum_le_sum (fun i _ => hit_cov hw.1 hX i)
    _ ≤ _ := (Real.sum_sqrt_mul_sqrt_le univ (fun i => variance_nonneg (X i) μ) hprob).trans
      (by rw [mul_comm]; gcongr)
private lemma weighted_bound (hX : ∀ j, MemLp (X j) 2 μ) (hw : Wins μ X I) (i : Fin n)
    (w : Fin n → ℝ) (nw : ∀ j, 0≤w j) (sw : ∑ j, w j=1)
    (hgap : 0 ≤ (∑ j, w j*mean μ X j) - mean μ X i) :
    winProb μ I i * ((∑ j, w j*mean μ X j) - mean μ X i)^2 ≤
      (1-winProb μ I i)*variance (contrast X w i) μ := by
  let c (j : Fin n) : ℝ := w j - (if j=i then 1 else 0)
  let D := contrast X w i
  have hd : D = ∑ j, (fun ω => c j*X j ω) := by ext ω; simp [D,contrast,c]
  have hD : MemLp D 2 μ := by
    rw [hd]
    exact memLp_finsetSum' _ (fun j _ => (hX j).const_mul _)
  have hmean : (∫ ω, D ω ∂μ) = (∑ j, w j*mean μ X j) - mean μ X i := by
    change (∫ ω, ∑ j, c j * X j ω ∂μ) = _
    rw [integral_finsetSum _ (fun j _ => (show Integrable (fun ω => c j*X j ω) μ from
      ((hX j).const_mul (c j)).integrable (by norm_num)))]
    simp_rw [integral_const_mul]
    simp [c,sub_mul,ite_mul,sum_sub_distrib,mean]
  have hlow : (∫ ω, D ω * hit I i ω ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hw.2] with ω hω
    by_cases hh : I ω=i
    · have ht := sum_le_sum (s:=univ) (fun (j : Fin n) _ => mul_le_mul_of_nonneg_left (hω j) (nw j))
      rw [← sum_mul, sw, one_mul, hh] at ht
      simpa [D,contrast,sub_mul,ite_mul,sum_sub_distrib,hit,hh] using sub_nonpos.mpr ht
    · simp [hit,hh]
  have hcov : covariance D (hit I i) μ ≤
      -(((∑ j, w j*mean μ X j) - mean μ X i)*winProb μ I i) := by
    rw [covariance_eq_sub hD (hit_lp hw.1 i), hmean, hit_int hw.1 i]
    simp only [Pi.mul_apply]
    linarith
  have hcs := cov_bound hD (hit_lp hw.1 i)
  rw [hit_var hw.1] at hcs
  have hp : 0≤winProb μ I i := ENNReal.toReal_nonneg
  rcases hp.eq_or_lt with hzero|hpos
  · simp [← hzero,variance_nonneg]
  · have hsq := (sq_le_sq₀ (mul_nonneg hgap hp) (by linarith [mul_nonneg hgap hp] :
        0 ≤ -covariance D (hit I i) μ)).mpr (by linarith only [hcov])
    apply le_of_mul_le_mul_left (a:=winProb μ I i) _ hpos
    change _ ≤ winProb μ I i * ((1 - winProb μ I i) * variance D μ)
    nlinarith only [hsq,hcs]

omit [IsProbabilityMeasure μ] in
private lemma weighted_variance (hX : ∀ j, MemLp (X j) 2 μ) (hind : iIndepFun X μ)
    (i : Fin n) (w : Fin n → ℝ) : variance (contrast X w i) μ =
    ∑ j, (w j-(if j=i then 1 else 0))^2 * variance (X j) μ := by
  let c (j : Fin n) : ℝ := w j - (if j=i then 1 else 0)
  have hd : contrast X w i = ∑ j, (fun ω => c j*X j ω) := by ext ω; simp [contrast,c]
  rw [hd, IndepFun.variance_sum (fun j _ => (hX j).const_mul (c j))]
  · simp only [variance_const_mul,c]
  · intro j _ k _ hjk
    exact (hind.indepFun hjk).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
private def bump {n : ℕ} (i s : Fin n) : ℝ := if s=i then 1 else 0

private lemma finite_moments {n : ℕ} (hn : 0<n) (i : Fin n) (a : ℝ) :
    uniformMean (fun s => bump i s+a) = 1/(n:ℝ)+a ∧
    uniformVar (fun s => bump i s+a) = (1/(n:ℝ))*(1-1/(n:ℝ)) := by
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ s, bump i s = 1 := by simp [bump]
  have hat : uniformMean (fun s => bump i s+a) = 1/(n:ℝ)+a := by
    rw [uniformMean, sum_add_distrib, hsum, sum_const, card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]; field_simp
  refine ⟨hat,?_⟩
  rw [uniformVar, hat, uniformMean]
  have hh (s) : (bump i s+a-(1/(n:ℝ)+a))^2 = bump i s*(1-2/(n:ℝ))+(1/(n:ℝ))^2 := by
    by_cases h : s=i
    · simp [bump,h]; ring
    · simp [bump,h]
  simp_rw [hh]
  rw [sum_add_distrib, ← sum_mul, hsum, sum_const, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]; field_simp; ring

private lemma sharp_table (n : ℕ) (hn : 2≤n) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    ∃ (Y : Fin n → Fin n → ℝ) (j : Fin n),
      (∀ s k, Y k s ≤ Y s s) ∧
      (a<1 → ∀ s k, k≠s → Y k s < Y s s) ∧
      (0 < ∑ i, uniformVar (Y i)) ∧
      uniformMean (Y j) - uniformMean (fun i => uniformMean (Y i)) =
        a * Real.sqrt (1-1/(n:ℝ)) * Real.sqrt (∑ i, uniformVar (Y i)) := by
  let j : Fin n := ⟨0,by omega⟩
  let Y (i s : Fin n) := bump i s + if i=j then a else 0
  have hnat : 0<n := by omega
  have hn' : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have hn0 : (n:ℝ)≠0 := by linarith
  have ht (i) := finite_moments hnat i (if i=j then a else 0)
  have hmeans (i) : uniformMean (Y i) = 1/(n:ℝ)+(if i=j then a else 0) := (ht i).1
  have hv : (∑ i, uniformVar (Y i))=1-1/(n:ℝ) := by
    simp_rw [show ∀ i, uniformVar (Y i)=_ from fun i => (ht i).2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hf : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hn')
  refine ⟨Y,j,?_,?_,hv ▸ hf,?_⟩
  · intro s k
    by_cases h : k=s
    · simp [h]
    · simp only [Y,bump,if_neg (Ne.symm h)]
      split_ifs <;> linarith
  · intro hlt s k h
    simp only [Y,bump,if_neg (Ne.symm h)]
    split_ifs <;> linarith
  · rw [hv, mul_assoc, ← sq, Real.sq_sqrt hf.le, hmeans, if_pos rfl, uniformMean]
    simp_rw [hmeans]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq',Finset.mem_univ,if_true]
    field_simp
    ring
private lemma source_bound (hn : 0<n) (hX : ∀i, MemLp (X i) 2 μ) (hm : ∀i, Measurable (X i))
    (hu : ∀ᵐ ω ∂μ, ∃! i, ∀j, X j ω ≤ X i ω) (j : Fin n) :
    mean μ X j - Real.sqrt (∑ i, variance (X i) μ) ≤ ∑ i, mean μ X i * peakProb μ X i := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let S (ω : Ω) := Finset.univ.filter (fun i => ∀j, X j ω ≤ X i ω)
  have hs (ω) (i) : i ∈ S ω ↔ ∀j, X j ω ≤ X i ω := by simp [S]
  have hnon (ω) : (S ω).Nonempty := by
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => X k ω) Finset.univ_nonempty
    exact ⟨i,(hs _ _).mpr (fun k => hi k (Finset.mem_univ _))⟩
  let I (ω : Ω) := (S ω).min' (hnon ω)
  have hmeas (i) : MeasurableSet {ω | i ∈ S ω} := by
    simp only [hs]
    rw [Set.ofPred_forall]
    exact .iInter (fun j => measurableSet_le (hm j) (hm i))
  have hI : Measurable I := by
    apply measurable_to_countable'
    intro i
    change MeasurableSet {ω | I ω = i}
    have he : {ω | I ω = i} = {ω | i ∈ S ω} ∩ ⋂ k : Fin n,
        (if i≤k then Set.univ else {ω | k ∈ S ω}ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, I, Finset.min'_eq_iff, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hi,hk⟩
        refine ⟨hi,fun k => ?_⟩
        split_ifs with h
        · trivial
        · exact fun ht => h (hk k ht)
      · rintro ⟨hi,hk⟩
        refine ⟨hi,fun k hmem => ?_⟩
        by_contra hh
        exact (show k ∉ S ω by simpa only [if_neg hh,Set.mem_compl_iff,Set.mem_ofPred_eq] using hk k) hmem
    rw [he]
    exact (hmeas _).inter (.iInter (fun k => by split_ifs <;> simp [hmeas]))
  have hw : Wins μ X I := ⟨hI, .of_forall (fun ω => (hs ω _).mp ((S ω).min'_mem _))⟩
  have hp (i) : winProb μ I i=peakProb μ X i := by
    unfold winProb peakProb Measure.real
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hu, hw.2] with ω huniq hbest
    apply propext
    change (I ω=i) ↔ ∀ k, X k ω ≤ X i ω
    exact ⟨(fun h => h ▸ hbest),fun hi => huniq.unique hbest hi⟩
  have H := winner_mean hn hX hw j
  simp_rw [hp] at H
  have hfac : Real.sqrt (1-1/(n:ℝ)) ≤ 1 :=
    (Real.sqrt_le_sqrt (sub_le_self 1 (by positivity : 0≤1/(n:ℝ)))).trans_eq Real.sqrt_one
  linarith [mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (∑ i, variance (X i) μ))]
end OMA.S_mo_99313

open OMA.S_mo_99313

theorem OMA.solution : type_of% @OMA.S_mo_99313.main := by
  refine ⟨?_, sharp_table⟩
  intro Ω _ μ _ n hn X hX
  refine ⟨fun hm hu j => source_bound hn hX hm hu j,?_⟩
  intro I hI
  exact ⟨winner_mean hn hX hI,fun i w nw sw hd =>
    ⟨weighted_bound hX hI i w nw sw hd,fun hind => weighted_variance hX hind i w⟩⟩
