import HuchtAlternant

namespace HuchtAlternant
open Matrix Finset
variable {R : Type*} [CommRing R]

private theorem diffComplete_step (x y : R) (k : ℤ) (hk : 0 < k) :
    diffComplete x y (k+1) - x*diffComplete x y k = 0 := by
  have hk' : 0<k+1 := by omega
  simp only [diffComplete,if_neg (ne_of_gt hk'),if_pos hk',if_neg (ne_of_gt hk),if_pos hk]
  rw [show (k+1).toNat-1 = (k.toNat-1)+1 by omega,pow_succ]
  ring

/-- The full Jacobi–Trudi determinant for the hook (a+1, 1^b), under
pₙ = xⁿ−yⁿ. Subtracting x times each preceding column makes it lower triangular. -/
theorem hook_specialization (x y : R) (a b : ℕ) :
    (Matrix.of fun i j : Fin (b+1) => diffComplete x y
      (((if i = 0 then a+1 else 1 : ℕ) : ℤ) - i.val + j.val)).det = (x-y)*x^a*(-y)^b := by
  let part (i : Fin (b+1)) : ℕ := if i=0 then a+1 else 1
  let M := Matrix.of fun i j : Fin (b+1) => diffComplete x y ((part i : ℤ)-i.val+j.val)
  let D : Matrix (Fin (b+1)) (Fin (b+1)) R := Matrix.of fun i k => Fin.cases (motive:=fun _ => R) (M i 0)
    (fun j : Fin b => M i j.succ - x * M i j.castSucc) k
  have D0 (i : Fin (b+1)) : D i 0 = M i 0 := rfl
  have Ds (i : Fin (b+1)) (j : Fin b) :
      D i j.succ = diffComplete x y (((part i : ℤ)-i.val+j.val)+1) -
        x*diffComplete x y ((part i : ℤ)-i.val+j.val) := by
    change diffComplete x y ((part i : ℤ)-i.val+(j.succ.val:ℤ)) - _ = _
    simp [Nat.cast_add,add_assoc,M]
  have same : M.det = D.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => x) (fun i => (D0 i).symm)
    intro i j
    change M i j.succ = (M i j.succ - x*M i j.castSucc) + x*M i j.castSucc
    ring
  have tri : D.IsLowerTriangular := by
    intro i k hk
    have lt : i.val < k.val := hk
    cases k using Fin.cases with
    | zero => simp at lt
    | succ j =>
      rw [Ds]
      apply diffComplete_step
      have pp : 0 < part i := by simp [part]; split <;> omega
      simp only [Fin.val_succ] at lt
      omega
  have first : D 0 0 = (x-y)*x^a := by
    rw [D0]
    change diffComplete x y ((part 0 : ℤ)-0+0) = _
    simp [part,diffComplete,show (a:ℤ)+1≠0 by omega]
  have next (j : Fin b) : D j.succ j.succ = -y := by
    rw [Ds]
    have p : part j.succ = 1 := by simp [part]
    rw [p,show ((1:ℕ):ℤ) - j.succ.val + j.val=0 by simp]
    simp [diffComplete]
  change M.det = _
  rw [same,Matrix.det_of_isLowerTriangular D tri,Fin.prod_univ_succ,first]
  simp [next]

end HuchtAlternant
#print axioms HuchtAlternant.hook_specialization
