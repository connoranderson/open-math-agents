import OMAStatements.S_mo_491365

namespace OMA.S_mo_491365

open Finset Matrix

private lemma trace_norm {n m : ℕ} (x : Fin (m+1) → E n) :
    (gram ℝ x).trace = ∑ i, ‖x i‖^2 := by
  simp [Matrix.trace]

private lemma trace_bounds {n m : ℕ} (x : Fin (m+1) → E n) :
    largest x ≤ (gram ℝ x).trace ∧ (gram ℝ x).trace ≤ (m+1:ℕ)*largest x := by
  let e := (isHermitian_gram ℝ x).eigenvalues
  have hn (i : Fin (m+1)) : 0 ≤ e i := (posSemidef_gram ℝ x).eigenvalues_nonneg i
  have ht : (gram ℝ x).trace = ∑ i, e i := (isHermitian_gram ℝ x).trace_eq_sum_eigenvalues
  rw [ht]
  constructor
  · exact Finset.sup'_le _ _ (fun i hi => Finset.single_le_sum (fun j _ => hn j) hi)
  · calc
      _ ≤ ∑ _i : Fin (m+1), largest x := sum_le_sum (fun i hi => Finset.le_sup' e hi)
      _ = _ := by simp

private lemma upper_operator {n m : ℕ} (T : Fin (m+1) → E n →L[ℝ] E n) :
    ∃ C : ℝ, 0<C ∧ ∀ x : Fin (m+1) → E n, largest (fun i => T i (x i)) ≤ C*largest x := by
  let R := 1+∑ i, ‖T i‖
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨R^2*(m+1:ℕ),by positivity,?_⟩
  intro x
  calc
    _ ≤ ∑ i, ‖T i (x i)‖^2 := (trace_bounds _).1.trans_eq (trace_norm _)
    _ ≤ ∑ i, R^2*‖x i‖^2 := by
      apply sum_le_sum
      intro i _
      have hRi : ‖T i‖ ≤ R := by
        dsimp only [R]
        linarith [Finset.single_le_sum (s := univ) (f := fun j => ‖T j‖) (fun j _ => norm_nonneg _) (mem_univ i)]
      have hi := ((T i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right hRi (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2
    _ = R^2*(gram ℝ x).trace := by rw [trace_norm,Finset.mul_sum]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (trace_bounds x).2 (sq_nonneg R)

private lemma largest_comparison (n m : ℕ) (T : Fin (m+1) → E n ≃L[ℝ] E n) :
    ∃ c : ℝ, 0<c ∧ ∃ C : ℝ, 0<C ∧ ∀ x : Fin (m+1) → E n,
      c*largest (fun i => T i (x i)) ≤ largest x ∧ largest x ≤ C*largest (fun i => T i (x i)) := by
  obtain ⟨A,hA,h⟩ := upper_operator (fun i => (T i).toContinuousLinearMap)
  obtain ⟨B,hB,h'⟩ := upper_operator (fun i => (T i).symm.toContinuousLinearMap)
  refine ⟨A⁻¹,inv_pos.mpr hA,B,hB,fun x => ⟨?_,?_⟩⟩
  · calc
      _ ≤ A⁻¹*(A*largest x) := mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr hA.le)
      _ = _ := by field_simp
  · simpa using h' (fun i => T i (x i))

private lemma two_product (x : Fin 2 → E 2) : (gram ℝ x).det = largest x * smallest x := by
  let e := (isHermitian_gram ℝ x).eigenvalues
  have ht : (gram ℝ x).det = e 0*e 1 := by
    simpa [e,Fin.prod_univ_two] using (isHermitian_gram ℝ x).det_eq_prod_eigenvalues
  rw [ht]
  change e 0*e 1=max (e 0) (e 1)*min (e 0) (e 1)
  rcases le_total (e 0) (e 1) with h | h <;> simp [h,mul_comm]

end OMA.S_mo_491365
namespace OMA.S_mo_491365

open Finset Matrix

private noncomputable def pairV (s : ℝ) : Fin 2 → E 2 := ![!₂[1,1],!₂[1,s]]

private lemma change_pair (s : ℝ) : changeTwo (pairV s) = pairV (2*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma pair_matrix (s : ℝ) : gram ℝ (pairV s) = !![2,1+s;1+s,1+s^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairV, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.norm_sq_eq, dotProduct,Fin.sum_univ_two]; ring

private lemma pair_det (s : ℝ) : (gram ℝ (pairV s)).det = (s-1)^2 := by
  rw [pair_matrix,det_fin_two]
  simp
  ring

private lemma pair_extrema (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4) :
    1 ≤ largest (pairV s) ∧ largest (pairV s) ≤ 20 ∧ 0 ≤ smallest (pairV s) := by
  have T : (gram ℝ (pairV s)).trace = 3+s^2 := by
    rw [pair_matrix,Matrix.trace]
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨h1,h2⟩ := trace_bounds (pairV s)
  rw [T] at h1 h2
  norm_num at h2
  refine ⟨by nlinarith [sq_nonneg s], by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')],?_⟩
  exact Finset.le_inf' _ _ (fun i _ => (posSemidef_gram ℝ (pairV s)).eigenvalues_nonneg i)

private lemma separate {s t K : ℝ} (hK : 0<K) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ 4) (ht' : t ≤ 4)
    (h₁ : 0<(s-1)^2) (hgap : 20*K*(s-1)^2 < (t-1)^2) :
    LinearIndependent ℝ (pairV s) ∧ LinearIndependent ℝ (pairV t) ∧
      K*(gram ℝ (pairV s)).det < (gram ℝ (pairV t)).det ∧ K*smallest (pairV s) < smallest (pairV t) := by
  have h₂ : 0<(t-1)^2 := lt_trans (by positivity) hgap
  have Ds := pair_det s
  have Dt := pair_det t
  refine ⟨linearIndependent_of_det_gram_ne_zero (Ds ▸ h₁.ne'),
    linearIndependent_of_det_gram_ne_zero (Dt ▸ h₂.ne'),?_,?_⟩
  · rw [Ds,Dt]
    nlinarith [mul_pos hK h₁]
  · obtain ⟨hs1,_,hs0⟩ := pair_extrema s hs hs'
    obtain ⟨_,ht2,ht0⟩ := pair_extrema t ht ht'
    have hsmall : smallest (pairV s) ≤ (s-1)^2 := by
      rw [← Ds, two_product]
      simpa using mul_le_mul_of_nonneg_right hs1 hs0
    have hlarge : (t-1)^2 ≤ 20*smallest (pairV t) := by
      rw [← Dt,two_product]
      exact mul_le_mul_of_nonneg_right ht2 ht0
    linarith [mul_le_mul_of_nonneg_left hsmall (show 0≤20*K by positivity)]

private lemma gap_both (K : ℝ) (hK : 0<K) :
    ∃ t : ℝ, 0<t ∧ t<1/4 ∧ 20*K*t^2 < 1/16 := by
  let t := 1/(1000*(K+1))
  have hp : 0<t := by dsimp [t]; positivity
  have ht : t<1/4 := by
    dsimp only [t]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have he : 1000*(K+1)*t=1 := by dsimp [t]; field_simp
  refine ⟨t,hp,ht,?_⟩
  nlinarith [mul_pos (show 0<1-1000*K*t by linarith) hp, mul_nonneg hK.le hp.le]

theorem solution_aux : type_of% @main := by
  refine ⟨largest_comparison,?_,?_⟩
  · intro K hK
    obtain ⟨t,ht,ht',hg⟩ := gap_both K hK
    refine ⟨pairV (1+t),?_⟩
    rw [change_pair]
    apply separate hK (by linarith) (by linarith) (by linarith) (by linarith)
    · nlinarith [sq_pos_of_pos ht]
    · nlinarith [sq_nonneg t]
  · intro K hK
    obtain ⟨t,ht,ht',hg⟩ := gap_both K hK
    let s := (1+t)/2
    have hu : 2*s=1+t := by dsimp [s]; ring
    refine ⟨pairV s,?_⟩
    rw [change_pair,hu]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := separate (s := 1+t) (t := s) hK (by linarith)
      (by dsimp [s]; linarith) (by linarith) (by dsimp [s]; linarith)
      (by nlinarith [sq_pos_of_pos ht]) (by
        dsimp [s]
        nlinarith [sq_nonneg t])
    exact ⟨h₂,h₁,h₃,h₄⟩

end OMA.S_mo_491365

theorem OMA.solution : type_of% @OMA.S_mo_491365.main := OMA.S_mo_491365.solution_aux
