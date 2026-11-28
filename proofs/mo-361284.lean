import OMAStatements.S_mo_361284

/-! The comparison below uses the cubic integral bound at every prefix to
obtain the sharp constant. The fixed-time interpolation estimate in Leo
Monsaingeon's MathOverflow answer 361297 gives a bound with a larger
constant for the interior exponents. -/

namespace OMA.S_mo_361284

open MeasureTheory Set Filter Real
open scoped NNReal

private lemma ac_comp {a b : ℝ} {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    {S : Set ℝ} (hS : Set.MapsTo f (uIcc a b) S) {K : ℝ≥0} (hg : LipschitzOnWith K g S) :
    AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hk : 0 < (K:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,H⟩ := hf (ε/(K+1)) (div_pos hε hk)
  refine ⟨δ,hδ,fun E he he' => ?_⟩
  have hh := H E he he'
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, ((K:ℝ)+1)*dist (f (E.2 i).1) (f (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hg.dist_le_mul _ (hS (he.1 i hi).1) _ (hS (he.1 i hi).2)).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    _ < ε := by
      rw [← Finset.mul_sum,mul_comm]
      exact (lt_div_iff₀ hk).mp hh

private lemma ac_rpow {a b : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    {δ : ℝ} (hδ : 0 < δ) (hl : ∀ x ∈ uIcc a b, δ ≤ f x) (p : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => f x^p) a b := by
  obtain ⟨M,hM⟩ := hf.exists_bound
  have hc : ContDiffOn ℝ 1 (fun x : ℝ => x^p) (Icc δ M) :=
    fun x hx => (Real.contDiffAt_rpow_const_of_ne (hδ.trans_le hx.1).ne').contDiffWithinAt
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hmap : Set.MapsTo f (uIcc a b) (Icc δ M) := by
    intro x hx
    exact ⟨hl x hx,(le_abs_self _).trans (hM x hx)⟩
  exact ac_comp (g := fun x : ℝ => x^p) hf hmap hK

private lemma tangent_power {u A p : ℝ} (hu : 0 ≤ u) (hA : 0 < A) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    u^p ≤ (1-p)*A^p+p*A^(p-1)*u := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp (sub_nonneg.mpr hp')
    (div_nonneg hu hA.le) (zero_le_one : (0:ℝ) ≤ 1) (by ring)
  rw [one_rpow,mul_one,mul_one,Real.div_rpow hu hA.le] at h
  have H := (div_le_iff₀ (rpow_pos_of_pos hA p)).mp h
  have e : A^(p-1)*A=A^p := by
    rw [← Real.rpow_add_one hA.ne']; congr 1; ring
  apply H.trans
  apply le_of_eq
  rw [← e]
  field_simp
  ring

private lemma power_integrable {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (h1 : IntervalIntegrable f volume 0 t) (h3 : IntervalIntegrable (fun x => (f x)^3) volume 0 t)
    {γ : ℝ} (hγ : γ ∈ Icc 1 3) : IntervalIntegrable (fun x => (f x)^γ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at *
  apply (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioc]) |>.add h3).mono'
  · exact (Real.continuous_rpow_const (by linarith [hγ.1] : 0 ≤ γ)).comp_aestronglyMeasurable h1.aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with x hx
    have hf0 := hf x hx.1.le
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hf0 γ),Pi.add_apply]
    rcases le_total (f x) 1 with h | h
    · linarith [Real.rpow_le_one hf0 h (by linarith [hγ.1] : 0 ≤ γ),pow_nonneg hf0 3]
    · have H := Real.rpow_le_rpow_of_exponent_le h hγ.2
      norm_num at H
      linarith

end OMA.S_mo_361284
namespace OMA.S_mo_361284

open Real

private noncomputable def aux (F G : ℝ → ℝ) (δ p x : ℝ) : ℝ :=
  (2*(F x+δ))^(p+1) + (2*(p+1)*p) * ((2*(F x+δ))^(p-1) * (G x-(F x)^2))

private lemma pointwise {F G : ℝ → ℝ} {x u δ p : ℝ} (hf : HasDerivAt F u x)
    (hg : HasDerivAt G (u^3) x) (hF : 0 ≤ F x) (hG : G x ≤ (F x)^2)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2*(p+1)*u^(2*p+1) ≤ deriv (aux F G δ p) x := by
  let A := 2*(F x+δ)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha := (hf.add_const δ).const_mul 2
  have d₁ := ha.rpow_const (p := p+1) (Or.inl hA.ne')
  have d₂ := ha.rpow_const (p := p-1) (Or.inl hA.ne')
  have di := d₁.add ((d₂.mul (hg.sub (hf.pow 2))).const_mul (2*(p+1)*p))
  have HD : deriv (aux F G δ p) x =
      (2*u)*(p+1)*A^p + (2*(p+1)*p) * (((2*u)*(p-1)*A^(p-1-1))*(G x-(F x)^2)
        + A^(p-1)*(u^3-2*F x*u)) := by
    exact di.deriv.trans (by simp [A,Pi.sub_apply,Pi.pow_apply])
  rw [HD]
  have et : u^(2*p+1) = u*(u^2)^p := by
    rw [Real.rpow_add_one' hu (by linarith),Real.rpow_mul hu,mul_comm]
    norm_num
  have ht := tangent_power (u := u^2) (A := A) (sq_nonneg _) hA hp hp'
  have H := mul_le_mul_of_nonneg_left ht (mul_nonneg (by linarith : 0 ≤ 2*(p+1)) hu)
  have en : A^(p-1)*A=A^p := by rw [← Real.rpow_add_one hA.ne']; congr 1; ring
  have extra : 0 ≤ ((2*u)*(p-1)*A^(p-1-1)) * (G x-(F x)^2) :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hp')) (Real.rpow_nonneg hA.le _)) (sub_nonpos.mpr hG)
  rw [et]
  apply (show 2*(p+1)*(u*(u^2)^p) ≤ (2*(p+1)*u)*((1-p)*A^p+p*A^(p-1)*u^2) by
    simpa [mul_assoc] using H).trans
  calc
    _ ≤ (2*u)*(p+1)*A^p + (2*(p+1)*p)*(A^(p-1)*(u^3-2*F x*u)) := by
      rw [← en]
      dsimp only [A] at *
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ p+1 by linarith) hp)
        (Real.rpow_nonneg (show 0 ≤ 2*(F x+δ) by linarith) (p-1))) hu) hδ.le]
    _ ≤ _ := by gcongr; linarith

end OMA.S_mo_361284
namespace OMA.S_mo_361284

open MeasureTheory Set Filter Real
open scoped Topology

lemma sharp_integral : type_of% @main := by
  intro f hf hprefix γ hγ t ht
  obtain ⟨h1,h3,htG⟩ := hprefix t ht
  have hI := power_integrable ht hf h1 h3 hγ
  refine ⟨hI,?_⟩
  let p := (γ-1)/2
  have hp : 0 ≤ p := by dsimp [p]; linarith [hγ.1]
  have hp' : p ≤ 1 := by dsimp [p]; linarith [hγ.2]
  have eγ : 2*p+1=γ := by dsimp [p]; ring
  let F (x : ℝ) := ∫ y in (0:ℝ)..x, f y
  let G (x : ℝ) := ∫ y in (0:ℝ)..x, (f y)^3
  have HF : AbsolutelyContinuousOnInterval F 0 t :=
    h1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have HG : AbsolutelyContinuousOnInterval G 0 t :=
    h3.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hF (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x :=
    intervalIntegral.integral_nonneg hx (fun y hy => hf y hy.1)
  have hG (x : ℝ) (hx : 0 ≤ x) : G x ≤ (F x)^2 := by
    rcases hx.eq_or_lt with he | hl
    · subst x; simp [F,G]
    · exact (hprefix x hl).2.2
  have bound (δ : ℝ) (hδ : 0 < δ) :
      2*(p+1)*(∫ x in (0:ℝ)..t, (f x)^γ) ≤ (2*(F t+δ))^(p+1) := by
    let A (x : ℝ) := 2*(F x+δ)
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => δ) 0 t :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => δ)).contDiffOn.absolutelyContinuousOnInterval
    have hA : AbsolutelyContinuousOnInterval A 0 t := (HF.fun_add hc).const_mul 2
    have hlow (x : ℝ) (hx : x ∈ uIcc 0 t) : 2*δ ≤ A x := by
      rw [uIcc_of_le ht.le] at hx
      dsimp [A]; linarith [hF x hx.1]
    have hD₁ := ac_rpow hA (by positivity : 0 < 2*δ) hlow (p+1)
    have hD₂ := ac_rpow hA (by positivity : 0 < 2*δ) hlow (p-1)
    have hF2 : AbsolutelyContinuousOnInterval (fun x => (F x)^2) 0 t := by
      simpa [pow_two] using HF.fun_mul HF
    have hAux : AbsolutelyContinuousOnInterval (aux F G δ p) 0 t :=
      hD₁.fun_add ((hD₂.fun_mul (HG.fun_sub hF2)).const_mul (2*(p+1)*p))
    have H := intervalIntegral.integral_mono_ae_restrict ht.le (hI.const_mul (2*(p+1)))
      hAux.intervalIntegrable_deriv (show (fun x => 2*(p+1)*(f x)^γ) ≤ᵐ[volume.restrict (Icc 0 t)]
        deriv (aux F G δ p) by
          apply (ae_restrict_iff' measurableSet_Icc).mpr
          filter_upwards [h1.ae_hasDerivAt_integral,h3.ae_hasDerivAt_integral] with x hdF hdG hx
          have hm : x ∈ uIcc 0 t := by rwa [uIcc_of_le ht.le]
          rw [← eγ]
          exact pointwise (hdF hm 0 left_mem_uIcc) (hdG hm 0 left_mem_uIcc) (hF x hx.1)
            (hG x hx.1) hδ (hf x hx.1) hp hp')
    rw [intervalIntegral.integral_const_mul,hAux.integral_deriv_eq_sub] at H
    have hzero : 0 ≤ aux F G δ p 0 := by
      simp [aux,F,G]
      positivity
    have hend : aux F G δ p t ≤ (2*(F t+δ))^(p+1) := by
      apply add_le_of_nonpos_right
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (by linarith [hF t ht.le]) _) (sub_nonpos.mpr htG))
    linarith
  have hlim : Tendsto (fun δ : ℝ => (2*(F t+δ))^(p+1)) (𝓝[>] 0)
        (𝓝 ((2*F t)^(p+1))) := by
    have hcont : Continuous (fun δ : ℝ => (2*(F t+δ))^(p+1)) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p+1)).comp
        (continuous_const.mul (continuous_const.add continuous_id))
    simpa only [ContinuousWithinAt,add_zero] using hcont.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
  have H := ge_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin
    (fun δ hδ => bound δ hδ))
  apply (le_div_iff₀ (by linarith [hγ.1])).mpr
  have ee : p+1=(γ+1)/2 := by dsimp [p]; ring
  rw [← ee]
  convert H using 1
  dsimp only [p]
  ring

end OMA.S_mo_361284

theorem OMA.solution : type_of% @OMA.S_mo_361284.main := OMA.S_mo_361284.sharp_integral
