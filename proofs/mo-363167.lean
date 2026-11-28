import OMAStatements.S_mo_363167

namespace OMA.S_mo_363167
open Polynomial Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

private noncomputable def rowPoly {A : Finset ℕ} (a : A → ℝ) : ℝ[X] :=
  ∑ i : A, monomial i.val (a i)

private lemma rowPoly_coeff {A : Finset ℕ} (a : A → ℝ) (k : ℕ) :
    (rowPoly a).coeff k = if h : k ∈ A then a ⟨k,h⟩ else 0 := by
  classical
  rw [rowPoly, finsetSum_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · exact sum_eq_single_of_mem (⟨k,h⟩ : A) (mem_univ _) (by
      intro j _ hj
      simp [show j.val ≠ k from fun e => hj (Subtype.ext e)])
        |>.trans (by simp)
  · exact sum_eq_zero (fun j _ => by simp [show j.val ≠ k from fun e => h (e ▸ j.property)])

private lemma rowPoly_supported {A : Finset ℕ} (a : A → ℝ) : supported A (rowPoly a) := by
  classical
  intro k hk
  by_contra h
  exact (mem_support_iff.mp hk) (by simp [rowPoly_coeff,h])

private lemma rowPoly_recover {A : Finset ℕ} (p : ℝ[X]) (hp : supported A p) :
    rowPoly (A:=A) (fun i => p.coeff i.val) = p := by
  classical
  ext k
  rw [rowPoly_coeff]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp (fun hk => h (hp hk))).symm

private lemma gram_coeff {ι : Type*} [Fintype ι] {A : Finset ℕ} (B : Matrix ι A ℝ) (k : ℕ) :
    (∑ l, (rowPoly (B l))^2).coeff k =
      ∑ i : A, ∑ j : A, if i.val+j.val=k then (Bᴴ*B) i j else 0 := by
  classical
  simp only [rowPoly, pow_two, sum_mul, mul_sum, monomial_mul_monomial, finsetSum_coeff,
    coeff_monomial, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hk : i.val + j.val = k <;> simp [hk,add_comm j.val i.val,mul_comm (B _ j) (B _ i)]

lemma ordinarySOS_iff_gram (A : Finset ℕ) (f : ℝ[X]) :
    ordinarySOS A f ↔ ∃ Q : Matrix A A ℝ, Q.PosSemidef ∧
      ∀ k, f.coeff k = ∑ i : A, ∑ j : A, if i.val+j.val=k then Q i j else 0 := by
  classical
  constructor
  · rintro ⟨m,p,hp,rfl⟩
    let B : Matrix (Fin m) A ℝ := fun l i => (p l).coeff i.val
    refine ⟨Bᴴ*B, Matrix.posSemidef_conjTranspose_mul_self B, fun k => ?_⟩
    convert gram_coeff B k using 2
    apply sum_congr rfl
    intro l _
    rw [show rowPoly (B l) = p l from rowPoly_recover _ (hp l)]
  · rintro ⟨Q,hQ,hcoeff⟩
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
    let e := Fintype.equivFin A
    refine ⟨_,fun l => rowPoly (B (e.symm l)), fun _ => rowPoly_supported _, ?_⟩
    rw [e.symm.sum_comp (fun i => (rowPoly (B i))^2)]
    ext k
    rw [gram_coeff,hcoeff,hB]
    rfl
end OMA.S_mo_363167

namespace OMA.S_mo_363167
open Polynomial Finset

private theorem uniqueness (q : ℝ[X]) (hq : supported exponents q)
    (h1 : q.eval 1 = 0) (hm1 : q.eval (-1) = 0)
    (h2 : q.eval 2 = 0) (hm2 : q.eval (-2) = 0) : q = 0 := by
  classical
  have he (x : ℝ) : q.eval x =
      q.coeff 0 + q.coeff 1*x + q.coeff 3*x^3 + q.coeff 4*x^4 := by
    have hs : q.eval x = ∑ k ∈ exponents, q.coeff k * x^k := by
      rw [eval_eq_sum, sum_def]
      exact Finset.sum_subset hq (by intro k _ hk; simp [notMem_support_iff.mp hk])
    rw [hs]
    simp [exponents, add_assoc]
  rw [he] at h1 hm1 h2 hm2
  norm_num at h1 hm1 h2 hm2
  have z0 : q.coeff 0 = 0 := by linarith
  have z1 : q.coeff 1 = 0 := by linarith
  have z3 : q.coeff 3 = 0 := by linarith
  have z4 : q.coeff 4 = 0 := by linarith
  ext k
  by_cases hk : k ∈ exponents
  · simp only [exponents, mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> simp [z0,z1,z3,z4]
  · simpa using notMem_support_iff.mp (fun ha => hk (hq ha))

private theorem example_supported : supported (sumSupport exponents) examplePoly := by
  intro k hk
  have hd : examplePoly.natDegree ≤ 8 := by unfold examplePoly; compute_degree
  have h := (le_natDegree_of_ne_zero (mem_support_iff.mp hk)).trans hd
  interval_cases k <;> decide

private theorem example_nonneg (x : ℝ) : 0 ≤ examplePoly.eval x := by
  simp only [examplePoly,eval_pow]
  exact sq_nonneg _

private theorem example_no_weight : ¬ weightedSOS exponents examplePoly := by
  rintro ⟨m,p,g,hpg,hf⟩
  have term (x : ℝ) (hx : examplePoly.eval x = 0) (i : Fin m) :
      (g i * p i).eval x = 0 := by
    rw [hf, eval_finsetSum] at hx
    simp only [eval_mul,eval_pow] at *
    have hn (j : Fin m) := mul_nonneg ((hpg j).2.2 x) (sq_nonneg ((p j).eval x))
    have hle := Finset.single_le_sum (f := fun j : Fin m => (g j).eval x * ((p j).eval x)^2)
      (fun j _ => hn j) (mem_univ i)
    rw [hx] at hle
    rcases mul_eq_zero.mp (le_antisymm hle (hn i)) with hz|hz
    · simp [hz]
    · simp [pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hz]
  have hvan (i : Fin m) : g i * p i = 0 := by
    apply uniqueness _ (hpg i).2.1 <;> apply term <;> norm_num [examplePoly]
  have hzero : examplePoly = 0 := by
    rw [hf]
    exact sum_eq_zero (fun i _ => by rw [pow_two, ← mul_assoc,hvan,zero_mul])
  have h := congrArg (fun q : ℝ[X] => q.eval 0) hzero
  norm_num [examplePoly] at h

end OMA.S_mo_363167

open OMA.S_mo_363167
theorem OMA.solution : type_of% @OMA.S_mo_363167.main := by
  exact ⟨ordinarySOS_iff_gram, by decide, example_supported, example_nonneg, example_no_weight⟩
