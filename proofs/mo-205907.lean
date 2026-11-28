import OMAStatements.S_mo_205907

namespace OMA.S_mo_205907
open Polynomial Polynomial.Chebyshev Set Real

private lemma change_degree (f u : ℝ[X]) (d : ℕ) (hf : f.natDegree ≤ d) (hu : u.natDegree ≤ 1) (c : ℝ) :
    (C c*(1-f.comp u)).natDegree ≤ d := by
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  rw [max_le_iff,natDegree_one,natDegree_comp]
  exact ⟨Nat.zero_le _, (Nat.mul_le_mul hf hu).trans (by simp)⟩

theorem solution_aux : type_of% @main := by
  intro a ha ha' d
  have ht : 1 < 1/a := (lt_div_iff₀ ha).mpr (by linarith)
  have hu : 1 ≤ 2/a := (le_div_iff₀ ha).mpr (by linarith)
  have hdens := Real.arcosh_pos ht
  let Tn := T ℝ (d:ℤ)
  have he : Tn.eval (1/a) = Real.cosh ((d:ℝ) * Real.arcosh (1/a)) := by
    change (T ℝ (d:ℤ)).eval (1/a) = _
    nth_rw 1 [← Real.cosh_arcosh ht.le]
    simp [T_real_cosh]
  have threshold : ⌈Real.arcosh (2/a)/Real.arcosh (1/a)⌉₊ ≤ d ↔ 2/a ≤ Tn.eval (1/a) := by
    rw [Nat.ceil_le,div_le_iff₀ hdens,he,← Real.cosh_arcosh hu, Real.cosh_le_cosh,
      abs_of_nonneg (Real.arcosh_nonneg hu),abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hdens.le),
      Real.arcosh_cosh (Real.arcosh_nonneg hu)]
  rw [threshold]
  constructor
  · rintro ⟨f,hfd,hz,hb⟩
    let u : ℝ[X] := 1-C a*X
    let Q : ℝ[X] := C (2/a)*(1-f.comp u)
    have hdeg : Q.natDegree ≤ d := change_degree f u d hfd (by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))) (2/a)
    have hQ (x : ℝ) : Q.eval x = 2/a*(1-f.eval (1-a*x)) := by simp [Q,u,eval_comp]
    have hbnd (x : ℝ) (hx : x ∈ Icc (-1) 1) : |Q.eval x| ≤ 1 := by
      have h1 : 1-a*x ∈ Icc (1-a) (1+a) := ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha.le],
        by nlinarith [mul_le_mul_of_nonneg_left hx.1 ha.le]⟩
      have H := hb _ h1
      rw [hQ,abs_le]
      constructor <;> field_simp <;> linarith [H.1,H.2]
    have H := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) ht.le
      (degree_le_of_natDegree_le hdeg) hbnd
    simp only [Function.iterate_zero, id_eq] at H
    rw [hQ,show 1-a*(1/a)=0 by field_simp; ring,hz,sub_zero,mul_one] at H
    exact H
  · intro h
    let b := Tn.eval (1/a)
    have hb : 0<b := (div_pos (by norm_num : (0:ℝ)<2) ha).trans_le h
    let u : ℝ[X] := C (1/a)*(1-X)
    let f : ℝ[X] := 1-C (1/b)*Tn.comp u
    have hu' : u.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    have hf (x : ℝ) : f.eval x = 1-Tn.eval ((1-x)/a)/b := by simp [f,u,eval_comp,div_eq_mul_inv,mul_comm]
    refine ⟨f,(natDegree_sub_le _ _).trans ?_,?_,?_⟩
    · rw [max_le_iff]
      refine ⟨by simp, (natDegree_C_mul_le _ _).trans ?_⟩
      rw [natDegree_comp]
      have hT : Tn.natDegree = d := by simp [Tn,natDegree_T]
      rw [hT]
      exact (Nat.mul_le_mul_left d hu').trans (by simp)
    · rw [hf,sub_zero,show Tn.eval (1/a)/b=1 from div_self hb.ne',sub_self]
    · intro x hx
      have harg : |(1-x)/a| ≤ 1 := by
        rw [abs_le]
        exact ⟨(le_div_iff₀ ha).mpr (by linarith [hx.2]),(div_le_iff₀ ha).mpr (by linarith [hx.1])⟩
      have hT := abs_le.mp (abs_eval_T_real_le_one (d:ℤ) harg)
      have hl : 2 ≤ a*b := by simpa only [b,mul_comm] using (div_le_iff₀ ha).mp h
      rw [hf]
      constructor
      · have : Tn.eval ((1-x)/a)/b ≤ a/2 := (div_le_iff₀ hb).mpr (by linarith [hT.2])
        linarith
      · have : -(a/2) ≤ Tn.eval ((1-x)/a)/b := (le_div_iff₀ hb).mpr (by linarith [hT.1])
        linarith

end OMA.S_mo_205907

theorem OMA.solution : type_of% @OMA.S_mo_205907.main := OMA.S_mo_205907.solution_aux
