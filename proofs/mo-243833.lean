import OMAStatements.S_mo_243833
namespace OMA.S_mo_243833
open MvPolynomial Matrix

private lemma det_bound {m n d : ℕ} (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℝ))
    (h : ∀ i j, (B i j).totalDegree ≤ d) : B.det.totalDegree ≤ n*d := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hp : (∏ i, B (σ i) i).totalDegree ≤ n*d := calc
    _ ≤ ∑ i, (B (σ i) i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => h _ i
    _ = n*d := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hp

private lemma adj_bound {m n d : ℕ} (A : PolyMat m n)
    (h : ∀ i j, (A i j).totalDegree ≤ d) (i j : Fin (n+1)) :
    (A.adjugate i j).totalDegree ≤ n*d := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hc : ((-1 : MvPolynomial (Fin m) ℝ)^(j+i : ℕ)).totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using totalDegree_pow (-1 : MvPolynomial (Fin m) ℝ) (j+i : ℕ))
  exact (totalDegree_mul ..).trans (by rw [hc, zero_add]; exact det_bound _ (fun _ _ => h _ _))

private lemma attain (m n d : ℕ) : ∃ A : PolyMat (m+1) n,
    (∀ i j, (A i j).totalDegree ≤ d) ∧ (A 0 0).totalDegree = d ∧
    (A.adjugate 0 0).totalDegree = n*d := by
  classical
  let p := (X (0 : Fin (m+1)) : MvPolynomial (Fin (m+1)) ℝ)^d
  refine ⟨Matrix.diagonal (fun _ => p), ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i=j <;> simp [hij, p]
  · simp [p]
  · simp [Matrix.adjugate_diagonal, p, ← pow_mul, mul_comm d n]

end OMA.S_mo_243833

theorem OMA.solution : type_of% @OMA.S_mo_243833.main :=
  ⟨fun _ _ _ A h i j => OMA.S_mo_243833.adj_bound A h i j, OMA.S_mo_243833.attain⟩
