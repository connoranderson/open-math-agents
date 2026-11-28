import OMAStatements.S_mo_445707
import Mathlib

/-!
# A direct evaluation of Cigler's band determinant

Johann Cigler asked for a direct proof on MathOverflow (445707).
https://mathoverflow.net/questions/445707
Amdeberhan, Koutschan, and Zeilberger published other direct evaluations
in “Yay for determinants!”, Corollary 4.2.
https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/yayV111.pdf
Credit: @connoranderson.

Use the triangular array P(i,r) = (−1)^(i+r) binom(i+r,2r).
Pascal's rule shows that multiplying by the reflected walk kernel at time m
shifts the columns of P by m places. Append the unchanged last m rows to
the n kernel rows and take determinants in these two sets of coordinates.
Cofactor expansion leaves the m by m matrix binom(n+i+j,2j).
Its j-th column is a polynomial of degree j in (n+i)(n+i+1).
Vandermonde evaluation, normalized at n=0, gives Cigler's product.

The cofactor expansion in delete_rows generalizes our MO442285 code,
adapted there from The Omega Institute's TrureTuring project (Apache 2.0),
CiglerMotzkinColumnDeterminant at revision c6adc5ebc6592e960b8eae4d9ac97ef3b07509d7.
https://github.com/The-Omega-Institute/trureturing/tree/c6adc5ebc6592e960b8eae4d9ac97ef3b07509d7/D5/S3/Combinatorics/MotzkinHankel
-/
namespace OMA.S_mo_445707
noncomputable section

private theorem zpascal (n : ℕ) (a : ℤ) :
    zchoose (n+1) (a+1) = zchoose n a + zchoose n (a+1) := by
  by_cases ha : 0 ≤ a
  · simp only [zchoose,if_pos ha,if_pos (show 0 ≤ a+1 by omega)]
    rw [show (a+1).toNat=a.toNat+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
  · rcases show a = -1 ∨ a < -1 by omega with rfl|hl
    · norm_num [zchoose]
    · simp [zchoose,ha,show ¬0≤a+1 by omega]

private theorem zsymm (n : ℕ) (a : ℤ) : zchoose n ((n:ℤ)-a) = zchoose n a := by
  by_cases ha : 0≤a
  · by_cases hb : a≤n
    · simp only [zchoose,if_pos ha,if_pos (show 0≤(n:ℤ)-a by omega)]
      rw [show ((n:ℤ)-a).toNat = n-a.toNat by omega,Nat.choose_symm (by omega)]
    · simp [zchoose,ha,hb,Nat.choose_eq_zero_of_lt (show n<a.toNat by omega)]
  · simp [zchoose,ha,
      Nat.choose_eq_zero_of_lt (show n<((n:ℤ)-a).toNat by omega)]

def walk (m : ℕ) (r : ℤ) : ℚ := zchoose (2*m) ((m:ℤ)+r)

theorem walk_even (m : ℕ) (r : ℤ) : walk m (-r) = walk m r := by
  unfold walk
  convert zsymm (2*m) ((m:ℤ)+r) using 2
  push_cast
  ring

private theorem walk_next (m : ℕ) (r : ℤ) : walk (m+1) r =
    walk m (r-1) + 2*walk m r + walk m (r+1) := by
  unfold walk
  rw [show 2*(m+1)=2*m+1+1 by omega,
    show ((m+1:ℕ):ℤ)+r=((m:ℤ)+r)+1 by omega,zpascal,
    show (m:ℤ)+r = ((m:ℤ)+r-1)+1 by ring,zpascal,
    show (m:ℤ)+r-1+1=(m:ℤ)+r by ring,zpascal]
  rw [show (m:ℤ)+(r-1)=m+r-1 by ring,show (m:ℤ)+(r+1)=m+r+1 by ring]
  ring

def kernel (m : ℕ) (i j : ℤ) : ℚ := walk m (j-i) - walk m (j+i+1)

theorem kernel_zero (i j : ℕ) : kernel 0 i j = if i=j then 1 else 0 := by
  have hz (a : ℤ) : walk 0 a = if a=0 then 1 else 0 := by
    by_cases ha : a=0
    · simp [walk,zchoose,ha]
    · by_cases h : 0≤a
      · simp [walk,zchoose,ha,h,Nat.choose_eq_zero_of_lt (show 0<a.toNat by omega)]
      · simp [walk,zchoose,ha,h]
  simp only [kernel,hz,if_neg (show ¬(j:ℤ)+i+1=0 by omega),sub_zero,
    show (j:ℤ)-i=0 ↔ i=j by omega]

theorem kernel_row (m : ℕ) (i j : ℤ) :
    kernel (m+1) i j = kernel m (i-1) j + 2*kernel m i j + kernel m (i+1) j := by
  simp only [kernel,walk_next]
  ring_nf

theorem kernel_boundary (m j : ℕ) : kernel (m+1) 0 j = kernel m 0 j + kernel m 1 j := by
  rw [kernel_row]
  simp only [kernel,zero_sub,sub_neg_eq_add,sub_zero,add_zero,
    zero_add]
  ring_nf

theorem band_eq_kernel (n m : ℕ) (i j : Fin n) : band n m i j = kernel m i.val j.val := by
  rw [band,Matrix.of_apply,kernel,←walk_even m ((j.val:ℤ)+i.val+1)]
  unfold walk
  congr 2 <;> omega

end
end OMA.S_mo_445707

namespace OMA.S_mo_445707
noncomputable section

def basisCoeff (i r : ℕ) : ℚ := (-1:ℚ)^i*(-1)^r*(i+r).choose (2*r)

theorem basisCoeff_diag (i : ℕ) : basisCoeff i i = 1 := by
  simp [basisCoeff,two_mul,←mul_pow]

theorem basisCoeff_above (i r : ℕ) (h : i<r) : basisCoeff i r=0 := by
  simp [basisCoeff,Nat.choose_eq_zero_of_lt (show i+r<2*r by omega)]

private theorem cdiff (i r : ℕ) : (((i+2+(r+1)).choose (2*(r+1)) : ℕ):ℚ) +
    (i+(r+1)).choose (2*(r+1)) =
    2*(i+1+(r+1)).choose (2*(r+1)) + (i+1+r).choose (2*r) := by
  let a := i+1+r
  let b := 2*r
  change _ + _ = _ + ((a.choose b : ℕ):ℚ)
  rw [show i+2+(r+1)=a+1+1 by dsimp [a];omega,show i+(r+1)=a by dsimp [a];omega,
    show i+1+(r+1)=a+1 by dsimp [a];omega,show 2*(r+1)=b+1+1 by dsimp [b];omega]
  simp only [Nat.choose_succ_succ,Nat.cast_add]
  ring

theorem basisCoeff_row (i r : ℕ) :
    basisCoeff i r + 2*basisCoeff (i+1) r + basisCoeff (i+2) r =
      if r=0 then 0 else basisCoeff (i+1) (r-1) := by
  cases r with
  | zero => simp [basisCoeff,pow_succ]; ring
  | succ r =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,basisCoeff,pow_succ]
    linear_combination (norm := ring) -((-1:ℚ)^i)*((-1:ℚ)^r) * cdiff i r

theorem basisCoeff_boundary (r : ℕ) : basisCoeff 0 r + basisCoeff 1 r =
    if r=0 then 0 else basisCoeff 0 (r-1) := by
  rcases r with _|r
  · norm_num [basisCoeff]
  rcases r with _|r
  · norm_num [basisCoeff]
  simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
    basisCoeff_above 0 (r+1+1) (by omega),basisCoeff_above 1 (r+1+1) (by omega),
    basisCoeff_above 0 (r+1) (by omega),zero_add]

end
end OMA.S_mo_445707

namespace OMA.S_mo_445707
noncomputable section
open Finset

def shiftCoeff (m i r : ℕ) : ℚ := if m≤r then basisCoeff i (r-m) else 0

private theorem shift_boundary (m r : ℕ) : shiftCoeff m 0 r + shiftCoeff m 1 r = shiftCoeff (m+1) 0 r := by
  by_cases h : m≤r
  · rcases eq_or_lt_of_le h with rfl|hl
    · simp [shiftCoeff,basisCoeff]
    · simp only [shiftCoeff,if_pos h,if_pos (show m+1≤r by omega),basisCoeff_boundary,
        if_neg (show r-m≠0 by omega),show r-m-1=r-(m+1) by omega]
  · simp [shiftCoeff,h,show ¬ m+1 ≤ r by omega]

private theorem shift_row (m i r : ℕ) : shiftCoeff m i r + 2*shiftCoeff m (i+1) r +
    shiftCoeff m (i+2) r = shiftCoeff (m+1) (i+1) r := by
  by_cases h : m≤r
  · rcases eq_or_lt_of_le h with rfl|hl
    · simp only [shiftCoeff,le_refl,if_true,Nat.sub_self,if_neg (show ¬ m+1 ≤ m by omega),
        basisCoeff_row]
    · simp only [shiftCoeff,if_pos h,if_pos (show m+1≤r by omega),basisCoeff_row,
        if_neg (show r-m≠0 by omega),show r-m-1=r-(m+1) by omega]
  · simp [shiftCoeff,h,show ¬ m+1 ≤ r by omega]

theorem kernel_action (m i N r : ℕ) (h : i+m<N) :
    (∑ j : Fin N, kernel m i j.val*basisCoeff j.val r) = shiftCoeff m i r := by
  induction m generalizing i with
  | zero =>
    let u : Fin N := ⟨i,by omega⟩
    rw [Finset.sum_eq_single u]
    · simp [u,kernel_zero,shiftCoeff]
    · intro j _ hj
      have hn : i≠j.val := fun e => hj (Fin.ext e.symm)
      simp [kernel_zero,hn]
    · simp
  | succ m ih =>
    cases i with
    | zero =>
      simp only [Nat.cast_zero,kernel_boundary,add_mul,Finset.sum_add_distrib]
      rw [← Nat.cast_zero (R:=ℤ),← Nat.cast_one (R:=ℤ),ih 0 (by omega),ih 1 (by omega),
        shift_boundary]
    | succ i =>
      have hr (j : Fin N) : kernel (m+1) ((i+1:ℕ):ℤ) j.val =
          kernel m i j.val + 2*kernel m ((i+1:ℕ):ℤ) j.val + kernel m ((i+2:ℕ):ℤ) j.val := by
        rw [kernel_row]
        simp
        ring_nf
      simp only [hr,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
      rw [ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),shift_row]

end
end OMA.S_mo_445707

namespace OMA.S_mo_445707
noncomputable section
open Polynomial Matrix Finset

def qnode (n : ℕ) : ℚ := (n:ℚ)*(n+1)
def chooseMat (n m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  of fun i j => ((n+i.val+j.val).choose (2*j.val) : ℚ)

def newton (j : ℕ) : ℚ[X] := ∏ s ∈ range j, (X-C (qnode s))
def denom (j : ℕ) : ℚ := ((2*j).factorial : ℚ)

private theorem eval_newton (k j : ℕ) :
    (newton j).eval (qnode k) = ((k+j).choose (2*j) : ℚ) * denom j := by
  induction j with
  | zero => simp [newton,denom]
  | succ j ih =>
    rw [show newton (j+1)=newton j*(X-C (qnode j)) by simp [newton,prod_range_succ],eval_mul,
      eval_sub,eval_X,eval_C,ih]
    have hfac : denom (j+1) = denom j * (2*(j:ℚ)+1) * (2*j+2) := by
      simp [denom,show 2*(j+1)=2*j+1+1 by omega,Nat.factorial_succ]
      ring
    rw [hfac]
    by_cases hj : j ≤ k
    · have h1 : ((k+j:ℕ)+1 : ℚ)*((k+j).choose (2*j+1) : ℚ) =
          ((k+j+1).choose (2*j+2) : ℚ)*(2*(j:ℚ)+2) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (k+j) (2*j+1)
      have h2 : ((k+j).choose (2*j+1):ℚ)*(2*(j:ℚ)+1) =
          ((k+j).choose (2*j):ℚ)*((k:ℚ)-j) := by
        have h := Nat.choose_succ_right_eq (k+j) (2*j)
        have hh : 2*j ≤ k+j := by omega
        exact_mod_cast (show ((k+j).choose (2*j+1):ℚ)*((2*j+1:ℕ):ℚ) =
          ((k+j).choose (2*j):ℚ)*((k:ℚ)-j) by
            rw [show (k:ℚ)-j = ((k+j)-(2*j) : ℕ) by rw [Nat.cast_sub hh]; push_cast; ring]
            exact_mod_cast h)
      rw [show 2*(j+1)=2*j+2 by omega,show k+(j+1)=k+j+1 by omega]
      push_cast at h1
      unfold qnode
      linear_combination (norm := ring) denom j*(2*(j:ℚ)+1)*h1 - denom j*((k:ℚ)+j+1)*h2
    · rw [Nat.choose_eq_zero_of_lt (show k+j<2*j by omega),
        Nat.choose_eq_zero_of_lt (show k+(j+1)<2*(j+1) by omega)]
      simp

private theorem eval_det (n m : ℕ) :
    (vandermonde (fun i : Fin m => qnode (n+i.val))).det =
      (chooseMat n m).det * ∏ j : Fin m, denom j.val := by
  have deg (j : Fin m) : (newton j.val).IsMonicOfDegree j.val := by
    induction j.val with
    | zero => simp [newton]
    | succ j ih =>
      rw [show newton (j+1)=newton j*(X-C (qnode j)) by simp [newton,prod_range_succ]]
      exact ih.mul ⟨natDegree_X_sub_C _,monic_X_sub_C _⟩
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin m => newton j.val)
    (fun j => (deg j).natDegree_eq) (fun j => (deg j).monic)]
  rw [show (of fun i j : Fin m => (newton j.val).eval (qnode (n+i.val))) =
      chooseMat n m * diagonal (fun j : Fin m => denom j.val) by
        ext i j; simp [chooseMat,eval_newton,mul_diagonal]]
  rw [det_mul,det_diagonal]

private theorem chooseMat_zero (m : ℕ) : (chooseMat 0 m).det = 1 := by
  have tri : (chooseMat 0 m).IsLowerTriangular := by
    intro i j h
    simp only [chooseMat,of_apply,Nat.zero_add]
    rw [Nat.choose_eq_zero_of_lt (by change i.val < j.val at h; omega),Nat.cast_zero]
  rw [det_of_isLowerTriangular _ tri]
  apply Finset.prod_eq_one
  intro i _
  simp [chooseMat,two_mul]

theorem chooseMat_det (n m : ℕ) : (chooseMat n m).det =
    ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (2*(n:ℚ)+i.val+j.val+1)/(i.val+j.val+1:ℚ) := by
  let den : ℚ := ∏ j : Fin m, denom j.val
  have hd : den ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    dsimp [denom]; positivity
  apply (mul_left_inj' hd).mp
  have h0 : den = (vandermonde fun i : Fin m => qnode i.val).det := by
    simpa [chooseMat_zero,den] using (eval_det 0 m).symm
  calc
    _ = (vandermonde fun i : Fin m => qnode (n+i.val)).det := (eval_det n m).symm
    _ = _ := by
      rw [h0,det_vandermonde,det_vandermonde,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      dsimp [qnode]
      push_cast
      field_simp
      ring
end
end OMA.S_mo_445707

namespace OMA.S_mo_445707
noncomputable section
open Matrix Finset

/-- Expand the first n rows of a matrix whose top right block is unit lower triangular. -/
theorem delete_rows (n m : ℕ) (f : ℕ → ℕ → ℚ)
    (hz : ∀ i j, i<n → (j < m ∨ m+i<j) → f i j=0)
    (hd : ∀ i, i<n → f i (m+i)=1) :
    (of fun i j : Fin (m+n) => f i.val j.val).det = (-1:ℚ)^(n*m) *
      (of fun i j : Fin m => f (n+i.val) j.val).det := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let A : Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℚ := of fun i j => f i.val j.val
    let pivot : Fin (m+n+1) := ⟨m,by omega⟩
    let g (i j : ℕ) := f (i+1) (if j < m then j else j+1)
    have expansion : A.det = (-1:ℚ)^m*(A.submatrix Fin.succ pivot.succAbove).det := by
      rw [Matrix.det_succ_row_zero,Finset.sum_eq_single pivot]
      · simp [A,pivot,show f 0 m=1 by simpa using hd 0 (by omega)]
      · intro j _ hj
        have he : j.val≠m := fun e => hj (Fin.ext e)
        have z := hz 0 j.val (by omega) (by omega)
        simp [A,z]
      · simp
    have minor : A.submatrix Fin.succ pivot.succAbove =
        of (fun i j : Fin (m+n) => g i.val j.val) := by
      ext i j
      by_cases h : j.val < m
      · rw [submatrix_apply,Fin.succAbove_of_castSucc_lt pivot j (by exact h)]
        simp [A,g,h]
      · rw [submatrix_apply,Fin.succAbove_of_le_castSucc pivot j (by exact le_of_not_gt h)]
        simp [A,g,h]
    have gz (i j : ℕ) (hi : i<n) (hj : j < m ∨ m+i<j) : g i j=0 := by
      dsimp [g]
      apply hz _ _ (by omega)
      split_ifs <;> omega
    have gd (i : ℕ) (hi : i<n) : g i (m+i)=1 := by
      simpa [g,Nat.add_assoc] using hd (i+1) (by omega)
    have btm : (of fun i j : Fin m => g (n+i.val) j.val) =
        of (fun i j : Fin m => f (n+1+i.val) j.val) := by
      ext i j
      simp [g,show n+i.val+1=n+1+i.val by omega]
    change A.det = _
    rw [expansion,minor,ih g gz gd,btm,←mul_assoc,←pow_add,show m+n*m=(n+1)*m by ring]

end
end OMA.S_mo_445707

namespace OMA.S_mo_445707
noncomputable section
open Matrix Finset

private theorem sign_square (t : ℕ) : (-1:ℚ)^t*(-1)^t=1 := by rw [←mul_pow];norm_num

private theorem signed_bottom (n m : ℕ) :
    (of fun i j : Fin m => basisCoeff (n+i.val) j.val).det =
    (-1:ℚ)^(n*m)*(chooseMat n m).det := by
  let D := diagonal fun i : Fin m => (-1:ℚ)^i.val
  have e : (of fun i j : Fin m => basisCoeff (n+i.val) j.val) =
      (-1:ℚ)^n • (D*chooseMat n m*D) := by
    ext i j
    simp only [D,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul,chooseMat,of_apply,basisCoeff,pow_add]
    ring
  have dd : D*D=1 := by simp [D,diagonal_mul_diagonal,sign_square]
  have hh : D.det*D.det=1 := by rw [←det_mul,dd,det_one]
  rw [e,det_smul,det_mul,det_mul,Fintype.card_fin,←pow_mul]
  linear_combination (norm := ring) (-1:ℚ)^(n*m)*(chooseMat n m).det * hh

theorem det_band_eq (n m : ℕ) : (band n m).det=(chooseMat n m).det := by
  let N := m+n
  let P : Matrix (Fin N) (Fin N) ℚ := of fun i j => basisCoeff i.val j.val
  let Y : Matrix (Fin N) (Fin N) ℚ := of fun i j =>
    if i.val<n then kernel m i.val j.val else if i=j then 1 else 0
  let f (i j : ℕ) := if i<n then shiftCoeff m i j else basisCoeff i j
  let T : Matrix (Fin N) (Fin N) ℚ := of fun i j => f i.val j.val
  have hP : P.det=1 := by
    have ht : P.IsLowerTriangular := fun i j h => basisCoeff_above _ _ h
    rw [det_of_isLowerTriangular _ ht]
    exact Finset.prod_eq_one fun i _ => basisCoeff_diag _
  have prod : Y*P=T := by
    ext i j
    by_cases hi : i.val<n
    · simpa only [Y,P,T,f,mul_apply,of_apply,if_pos hi] using
        kernel_action m i.val N j.val (by dsimp [N];omega)
    · simp [Y,P,T,f,mul_apply,hi,ite_mul]
  let e : Fin n ⊕ Fin m ≃ Fin N :=
    (@finSumFinEquiv n m).trans (finCongr (Nat.add_comm n m))
  let side : Matrix (Fin n) (Fin m) ℚ := of fun i j => kernel m i.val (n+j.val:ℕ)
  have block : Y.submatrix e e = fromBlocks (band n m) side 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Y,e,band_eq_kernel]
      | inr j => simp [Y,e,side,add_comm]
    | inr i =>
      cases j <;> simp [Y,e,one_apply,Fin.ext_iff]
      omega
  have hY : Y.det=(band n m).det := by
    rw [←det_submatrix_equiv_self e Y,block,det_fromBlocks_zero₂₁,det_one,mul_one]
  have hT : (band n m).det=T.det := by simpa only [det_mul,hP,hY,mul_one] using congrArg det prod
  have hz (i j : ℕ) (hi : i<n) (hj : j < m ∨ m+i<j) : f i j = 0 := by
    rcases hj with h|h
    · simp [f,hi,shiftCoeff,show ¬ m ≤ j by omega]
    · simp [f,hi,shiftCoeff,show m ≤ j by omega,basisCoeff_above i (j-m) (by omega)]
  have hd (i : ℕ) (hi : i<n) : f i (m+i)=1 := by simp [f,hi,shiftCoeff,basisCoeff_diag]
  have eq : T.det = (-1:ℚ)^(n*m) * (of fun i j : Fin m => basisCoeff (n+i.val) j.val).det := by
    simpa [T,N,f] using delete_rows n m f hz hd
  rw [hT,eq,signed_bottom,←mul_assoc,sign_square,one_mul]

end
end OMA.S_mo_445707

theorem OMA.solution : type_of% @OMA.S_mo_445707.main := fun n m =>
  (OMA.S_mo_445707.det_band_eq n m).trans (OMA.S_mo_445707.chooseMat_det n m)
