import OMAStatements.S_mo_103880

namespace OMA.S_mo_103880
open Matrix Finset
open scoped Matrix.Norms.Operator NNReal

private theorem row_le_norm {n : ℕ} (M : Mat n) (i : Fin n) : rowSize M i ≤ ‖M‖ := by
  rw [linfty_opNorm_def]
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : Fin n => ∑ j, ‖M i j‖₊) (mem_univ i))
  simpa [rowSize, Real.norm_eq_abs] using h

private theorem norm_le_row {n : ℕ} (M : Mat n) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, rowSize M i ≤ r) : ‖M‖ ≤ r := by
  rw [linfty_opNorm_def]
  let r' : ℝ≥0 := ⟨r,hr⟩
  change (((univ : Finset (Fin n)).sup (fun i => ∑ j, ‖M i j‖₊) : ℝ≥0) : ℝ) ≤ (r' : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  change ((∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ r
  simpa [rowSize,Real.norm_eq_abs] using h i

private theorem margin_bound {n : ℕ} (M : Mat n) (i : Fin n) :
    1 - rowSize (M-1) i ≤ margin M i := by
  have hoff : ∑ j ∈ univ.erase i, |(M-1) i j| = ∑ j ∈ univ.erase i, |M i j| := by
    apply sum_congr rfl
    intro j hj
    simp [Matrix.sub_apply, (ne_of_mem_erase hj).symm]
  unfold rowSize
  rw [← Finset.sum_erase_add _ _ (mem_univ i),hoff]
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,margin]
  have ht := abs_sub_le (1:ℝ) (M i i) 0
  rw [sub_zero,abs_one,sub_zero,abs_sub_comm] at ht
  linarith

private theorem cofactor {n : ℕ} (A : Mat n) (ha : A.det ≠ 0) :
    dominant A⁻¹ ↔ ∀ i, (∑ j ∈ univ.erase i, |A.adjugate i j|) ≤ |A.adjugate i i| := by
  have hp : 0 < |A.det⁻¹| := abs_pos.mpr (inv_ne_zero ha)
  simp only [dominant,margin,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    abs_mul,← Finset.mul_sum,sub_nonneg,mul_le_mul_iff_right₀ hp]

private theorem uniform {n : ℕ} (F : Mat n) (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1)
    (hf : ∀ i, rowSize F i ≤ r) :
    IsUnit (1-F) ∧ (∀ i, (1-2*r)/(1-r) ≤ margin (1-F)⁻¹ i) ∧
    (r ≤ 1/2 → dominant (1-F)⁻¹) := by
  have hn := norm_le_row F r hr hf
  have hu : IsUnit (1-F) := isUnit_one_sub_of_norm_lt_one (hn.trans_lt h1)
  refine ⟨hu,?_⟩
  have bound (i : Fin n) : (1-2*r)/(1-r) ≤ margin (1-F)⁻¹ i := by
    let : Nonempty (Fin n) := ⟨i⟩
    let B := (1-F)⁻¹
    have hb : (1-F)*B=1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
    have he : B-1=F*B := by rw [sub_mul,one_mul] at hb; exact sub_eq_of_eq_add (by
      rw [← hb]; abel)
    have hdist : ‖B-1‖ ≤ r*‖B‖ := by rw [he]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    have hb' : ‖B‖ ≤ ‖B-1‖+1 := by
      have h := norm_add_le (B-1) (1 : Mat n)
      simpa using h
    have hprod := mul_le_mul_of_nonneg_left hb' hr
    have hD := row_le_norm (B-1) i
    have hm := margin_bound B i
    apply (div_le_iff₀ (by linarith : 0 < 1-r)).2
    have hmul := mul_le_mul_of_nonneg_right (show 1-‖B-1‖ ≤ margin B i by linarith) (sub_nonneg.mpr h1.le)
    change 1-2*r ≤ margin B i * (1-r)
    nlinarith
  refine ⟨bound, fun hr' i => le_trans ?_ (bound i)⟩
  exact div_nonneg (by linarith) (by linarith)

end OMA.S_mo_103880

namespace OMA.S_mo_103880
open Matrix Finset
private theorem attain (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) :
    (∀ i, rowSize (sharp r) i = r) ∧ IsUnit (1-sharp r) ∧
      margin (1-sharp r)⁻¹ 0 = (1-2*r)/(1-r) := by
  have hrow (i : Fin 3) : rowSize (sharp r) i = r := by
    fin_cases i <;> simp [rowSize,sharp,Fin.sum_univ_succ,abs_of_nonneg hr]
  have den : 0 < 1-r^2 := by nlinarith [mul_pos (by linarith : 0 < 1-r) (by linarith : 0 < 1+r)]
  let B : Mat 3 := !![1,r/(1-r^2),r^2/(1-r^2); 0,1/(1-r^2),r/(1-r^2); 0,r/(1-r^2),1/(1-r^2)]
  have hi : (1-sharp r)*B=1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sharp,B,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> field_simp <;> ring
  have hu : IsUnit (1-sharp r) := (Matrix.isUnit_iff_isUnit_det _).2 <| by
    have hd := congrArg Matrix.det hi
    rw [Matrix.det_mul,Matrix.det_one] at hd
    apply isUnit_iff_ne_zero.mpr
    intro hz
    simp [hz] at hd
  refine ⟨hrow,hu,?_⟩
  rw [Matrix.inv_eq_right_inv hi]
  have cut : (univ.erase (0:Fin 3)) = {1,2} := by decide
  simp [margin,cut,B,abs_of_nonneg (div_nonneg hr den.le),
    abs_of_nonneg (div_nonneg (sq_nonneg r) den.le)]
  field_simp [den.ne',show 1-r≠0 by linarith]
  ring
end OMA.S_mo_103880

open OMA.S_mo_103880
theorem OMA.solution : type_of% @OMA.S_mo_103880.main := by
  exact ⟨fun _ _ => cofactor _,fun _ _ _ => uniform _ _,attain⟩
