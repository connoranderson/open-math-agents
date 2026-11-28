import OMAStatements.S_mo_330082
import Mathlib
/-!
# Direct triangular transformations

Amdeberhan asks for a transformation between these matrices. The factorial
factorization of the involution Hankel matrix is due to Johann Cigler's
answer to MathOverflow 261600 and the addition formula referenced there.
We derive it from the exponential generating function. A shifted falling
factorial basis acts on the Vandermonde columns, reducing that matrix to
a Pascal matrix times the same factorial diagonal. The four triangular
matrices with unit diagonal provide the requested change of bases.
-/
namespace OMA.S_mo_330082
open Matrix PowerSeries
noncomputable section

def a (k : ℕ) : ℚ := (I k:ℚ)/(k.factorial:ℚ)
def A : ℚ⟦X⟧ := mk a

lemma a_step (k : ℕ) : a (k+2)*(k+2:ℚ)=a (k+1)+a k := by
  simp only [a,I,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  field_simp;ring

lemma A_diff : derivative ℚ A = (1+X)*A := by
  ext k
  rw [coeff_derivative,add_mul,one_mul,map_add]
  cases k with
  | zero => norm_num [A,a,I,coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_succ_X_mul]
    simpa [A,add_assoc,show (1:ℚ)+1=2 by norm_num] using a_step k

def P : ℕ → ℚ⟦X⟧
  | 0 => 1
  | n+1 => derivative ℚ (P n)+(1+X)*P n

lemma iter_diff (i : ℕ) : ((derivative ℚ)^[i]) A=P i*A := by
  induction i with
  | zero => simp [P]
  | succ i ih => rw [Function.iterate_succ_apply',ih,Derivation.leibniz,A_diff,P,smul_eq_mul,smul_eq_mul];ring

lemma coeff_P_next (i k : ℕ) : coeff (k+1) (P (i+1))=
    coeff (k+2) (P i)*(k+2:ℚ)+coeff (k+1) (P i)+coeff k (P i) := by
  rw [P,add_mul,one_mul,map_add,map_add,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ];ring

lemma P_vanish (i k : ℕ) (h : i<k) : coeff k (P i)=0 := by
  induction i generalizing k with
  | zero => simp [P,coeff_one,Nat.ne_of_gt h]
  | succ i ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [coeff_P_next,ih (k+2) (by omega),ih (k+1) (by omega),ih k (by omega)]
    ring

lemma P_diag (i : ℕ) : coeff i (P i)=1 := by
  induction i with
  | zero => simp [P,coeff_one]
  | succ i ih =>
    rw [coeff_P_next,P_vanish i (i+2) (by omega),P_vanish i (i+1) (by omega),ih];ring

def herm (n : ℕ) : Mat n := fun i k => coeff k.val (P i.val)
def connection (n : ℕ) : Mat n := fun k j => (j.val.choose k.val:ℚ)*(I (j.val-k.val):ℚ)

lemma lower_herm (n : ℕ) : lower (herm n) := ⟨fun i => P_diag i.val,fun _ _ h => P_vanish _ _ h⟩
lemma lower_connection (n : ℕ) : lower (connection n).transpose := by
  constructor
  · intro i;simp [connection,I]
  · intro i j h;simp [connection,Nat.choose_eq_zero_of_lt h]

lemma H_factor (n : ℕ) : H n=herm n*D n*connection n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [D,Matrix.mul_diagonal,herm,connection,H]
  let f (k : ℕ) : ℚ := coeff k (P i.val)*(k.factorial:ℚ)*((j.val.choose k:ℚ)*(I (j.val-k):ℚ))
  change (I (i.val+j.val):ℚ)=∑ k : Fin (n+1), f k.val
  rw [Fin.sum_univ_eq_sum_range f (n+1)]
  have he := congrArg (coeff (R:=ℚ) j.val) (iter_diff i.val)
  rw [coeff_iterate_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  simp only [A,coeff_mk,a] at he
  have hfac : (j.val.factorial:ℚ)*((j.val+1).ascFactorial i.val:ℚ)=((j.val+i.val).factorial:ℚ) :=
    by exact_mod_cast Nat.factorial_mul_ascFactorial j.val i.val
  calc
    _ = (j.val.factorial:ℚ)*(((j.val+1).ascFactorial i.val:ℚ)*((I (j.val+i.val):ℚ)/((j.val+i.val).factorial:ℚ))) := by
      rw [← mul_assoc,hfac,Nat.add_comm i.val j.val];field_simp
    _ = ∑ k ∈ Finset.range (j.val+1), f k := by
      rw [he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hh : (j.val.choose k:ℚ)*(k.factorial:ℚ)*((j.val-k).factorial:ℚ)=(j.val.factorial:ℚ) :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      dsimp [f]
      rw [←hh];field_simp
    _ = _ := Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => by
      have h : j.val<k := by simpa using hk
      simp [f,Nat.choose_eq_zero_of_lt h])

end
end OMA.S_mo_330082

namespace OMA.S_mo_330082
open Matrix Polynomial
noncomputable section

def basisP (j : ℕ) : ℚ[X] := (descPochhammer ℚ j).comp (X-C 1)

lemma basis_deg (j : ℕ) : (basisP j).natDegree=j := by
  rw [basisP,natDegree_comp,descPochhammer_natDegree,natDegree_X_sub_C,mul_one]

lemma basis_monic (j : ℕ) : (basisP j).Monic := (monic_descPochhammer ℚ j).comp_X_sub_C 1

def newton (n : ℕ) : Mat n := fun k j => (basisP j.val).coeff k.val
def pascal (n : ℕ) : Mat n := fun i k => (i.val.choose k.val:ℚ)

lemma lower_pascal (n : ℕ) : lower (pascal n) := by
  exact ⟨fun i => by simp [pascal],fun _ _ h => by simp [pascal,Nat.choose_eq_zero_of_lt h]⟩

lemma lower_newton (n : ℕ) : lower (newton n).transpose := by
  constructor
  · intro i
    change (basisP i.val).coeff i.val=1
    simpa [basis_deg] using (basis_monic i.val).coeff_natDegree
  · intro i j hij
    exact coeff_eq_zero_of_natDegree_lt (by simpa [basis_deg] using hij : (basisP i.val).natDegree < j.val)

lemma V_factor (n : ℕ) : V n*newton n=pascal n*D n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [D,Matrix.mul_diagonal,pascal,V,newton]
  let f (k : ℕ) := (i.val+1:ℚ)^k*(basisP j.val).coeff k
  change (∑ k : Fin (n+1), f k.val)=(i.val.choose j.val:ℚ)*(j.val.factorial:ℚ)
  rw [Fin.sum_univ_eq_sum_range f (n+1)]
  have h := Polynomial.eval_eq_sum_range' (p := basisP j.val) (basis_deg j.val ▸ j.isLt) (i.val+1:ℚ)
  calc
    _ = (basisP j.val).eval (i.val+1:ℚ) := by rw [h];apply Finset.sum_congr rfl;intro k _;dsimp [f];ring
    _ = (i.val.descFactorial j.val:ℚ) := by
      simp [basisP,Polynomial.eval_comp,descPochhammer_eval_eq_descFactorial]
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]

end
end OMA.S_mo_330082

namespace OMA.S_mo_330082
open Matrix

private lemma lower_det {n : ℕ} {M : Mat n} (h : lower M) : M.det=1 := by
  rw [Matrix.det_of_isLowerTriangular M (fun {i j} h' => h.2 i j h')]
  simp [h.1]

lemma transformation (n : ℕ) :
    ∃ L P C T : Mat n, lower L ∧ lower P ∧ lower C.transpose ∧ lower T.transpose ∧
      H n=L*D n*C ∧ V n*T=P*D n ∧ (H n).det=(V n).det := by
  refine ⟨herm n,pascal n,connection n,newton n,lower_herm n,lower_pascal n,
    lower_connection n,lower_newton n,H_factor n,V_factor n,?_⟩
  have hc : (connection n).det=1 := by simpa using lower_det (lower_connection n)
  have ht : (newton n).det=1 := by simpa using lower_det (lower_newton n)
  have hv := congrArg Matrix.det (V_factor n)
  rw [H_factor,Matrix.det_mul,Matrix.det_mul,lower_det (lower_herm _),hc,one_mul,mul_one]
  simpa [Matrix.det_mul,lower_det (lower_pascal n),ht] using hv.symm

end OMA.S_mo_330082
theorem OMA.solution : type_of% @OMA.S_mo_330082.main := OMA.S_mo_330082.transformation
