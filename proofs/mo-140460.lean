import OMAStatements.S_mo_140460

/-!
John's trace-norm inequality for the normalized DFT, from
https://mathoverflow.net/questions/140460 . In the discussion, fedja
suggested reducing the estimate to pairs of coordinate projections.
The proof below expands the variational trace pairing into these coordinates
and bounds each term using unitarity. The argument applies to arbitrary
complex diagonal coefficients.

Credit: @connoranderson
-/

namespace OMA.S_mo_140460
open Matrix
open scoped ComplexConjugate

private lemma phase_exists (z : ℂ) : ∃ u : ℂ, ‖u‖=1 ∧ z*u=‖z‖ := by
  by_cases hz : z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  refine ⟨conj z/(‖z‖:ℂ),by simp [hn],?_⟩
  rw [←mul_div_assoc, Complex.mul_conj',sq,mul_div_cancel_right₀]
  exact_mod_cast hn

private lemma trace_diagonal {N : ℕ} (f : Fin N → ℂ) :
    traceNorm (diagonal f) = ∑ i, ‖f i‖ := by
  classical
  let s : Set ℝ := {r | ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, r=‖(diagonal f*U).trace‖}
  have hu : ∀ r∈s, r≤∑ i, ‖f i‖ := by
    rintro r ⟨U,hU,rfl⟩
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hU i i)
  choose u hnorm he using fun i => phase_exists (f i)
  have hd : diagonal u ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Complex.mul_conj',hnorm, ← starRingEnd_apply]
    · simp [hij]
  have ht : (∑ i, ‖f i‖) ∈ s := by
    refine ⟨diagonal u,hd,?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,he,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (f i)))]
  exact le_antisymm (csSup_le ⟨_,ht⟩ hu) (le_csSup ⟨_,hu⟩ ht)

private lemma flat_bound {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ)
    (hu : F ∈ Matrix.unitaryGroup (Fin N) ℂ) (t : ℝ) (ht : ∀ i j, ‖F i j‖=t)
    (f g : Fin N → ℂ) :
    traceNorm (diagonal f * F * diagonal g * F.conjTranspose) ≤
      t*traceNorm (diagonal f)*traceNorm (diagonal g) := by
  rw [trace_diagonal,trace_diagonal]
  apply csSup_le
  · exact ⟨_,1,(Matrix.unitaryGroup (Fin N) ℂ).one_mem,rfl⟩
  rintro _ ⟨U,hU,rfl⟩
  let V := F.conjTranspose * U
  have hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.unitaryGroup (Fin N) ℂ).mul_mem (Unitary.star_mem hu) hU
  rw [Matrix.mul_assoc (diagonal f * F * diagonal g)]
  change ‖(diagonal f * F * diagonal g * V).trace‖ ≤ _
  have he : (diagonal f * F * diagonal g * V).trace =
      ∑ i, ∑ j, f i*F i j*g j*V j i := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply (M := diagonal f * F * diagonal g),
      Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, ‖f i*F i j*g j*V j i‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i, ∑ j, ‖f i‖*t*‖g j‖ := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      simp only [norm_mul,ht]
      apply mul_le_of_le_one_right _ (entry_norm_bound_of_unitary hV j i)
      rw [← ht i j]
      positivity
    _ = (∑ i, ‖f i‖*t) * (∑ j, ‖g j‖) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul,mul_comm _ t]

end OMA.S_mo_140460

namespace OMA.S_mo_140460
open Matrix Finset
open scoped ComplexConjugate

private lemma root_rows {N : ℕ} (hN : 0<N) {w : ℂ} (hw : IsPrimitiveRoot w N)
    (a b : Fin N) :
    (∑ k : Fin N, w^(a.val*k.val)*conj (w^(b.val*k.val))) = if a=b then (N:ℂ) else 0 := by
  let u := w^a.val * conj (w^b.val)
  have swap : (∑ k : Fin N, w^(a.val*k.val)*conj (w^(b.val*k.val))) =
      ∑ k ∈ Finset.range N, u^k := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [u,mul_pow,pow_mul,map_pow]
  rw [swap]
  have hw1 := hw.norm'_eq_one hN.ne'
  have hnorm (i : ℕ) : w^i * conj (w^i) = 1 := by rw [Complex.mul_conj']; simp [norm_pow,hw1]
  split_ifs with hab
  · subst b
    simp [u,hnorm]
  · have h1 : u≠1 := by
      intro h
      have hh : w^a.val * conj (w^b.val) = w^b.val * conj (w^b.val) := h.trans (hnorm _).symm
      have hne : conj (w^b.val)≠0 := by simpa using pow_ne_zero b.val (hw.ne_zero hN.ne')
      exact hab (Fin.ext (hw.pow_inj a.isLt b.isLt (mul_right_cancel₀ hne hh)))
    have hperiod (i : ℕ) : (w^i)^N=1 := by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
    have hz : u^N=1 := by simp only [u,mul_pow,←map_pow,hperiod,map_one,one_mul]
    have he := geom_sum_mul u N
    rw [hz,sub_self,mul_eq_zero,or_iff_left (sub_ne_zero.mpr h1)] at he
    exact he

private lemma Fourier_unitary {N : ℕ} (hN : 0<N) : fourier N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  let w := (Complex.exp (2*(Real.pi:ℂ)*Complex.I / N))⁻¹
  let c := ((Real.sqrt N:ℂ)⁻¹)
  have hw : IsPrimitiveRoot w N := (Complex.isPrimitiveRoot_exp N hN.ne').inv
  have hc : conj c = c := by simp [c]
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hn : c*c*(N:ℂ)=1 := by
    have hroot : ((Real.sqrt N:ℂ))^2=(N:ℂ) := by exact_mod_cast Real.sq_sqrt hN'.le
    have hpos : (Real.sqrt N:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hN').ne'
    dsimp [c]
    field_simp
    linear_combination -hroot
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ = c*c*(∑ k : Fin N, w^(i.val*k.val)*conj (w^(j.val*k.val))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (c*w^(i.val*k.val)) * conj (c*w^(j.val*k.val)) = _
      rw [map_mul,hc]
      ring
    _ = _ := by
      rw [root_rows hN hw]
      by_cases hij : i=j <;> simp [hij,hn,Matrix.one_apply]

end OMA.S_mo_140460

theorem OMA.solution : type_of% @OMA.S_mo_140460.main := by
  intro N hN f g _
  apply OMA.S_mo_140460.flat_bound _ (OMA.S_mo_140460.Fourier_unitary hN)
  intro i j
  have hw := ((Complex.isPrimitiveRoot_exp N hN.ne').inv).norm'_eq_one hN.ne'
  rw [OMA.S_mo_140460.fourier,norm_mul,norm_pow,hw,one_pow,mul_one,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
