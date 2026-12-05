import Mathlib
namespace AssocMarked

private theorem finite_strict : ∀d : Fin 9, ∀q : Fin 29, 2≤d.val → (d.val=7 → q.val≤13) →
    (d.val=8 → q.val≤11) →
    d.val*(d.val.choose 3+q.val*(d.val-2)+2*min (3*q.val) ((d.val-2)*q.val/2)) <
      (d.val.choose 2+q.val)^2 := by decide

private theorem large_rank_strict (d q : ℕ) (hd : 9≤d) :
    d*(d.choose 3+q*(d-2)+6*q) < (d.choose 2+q)^2 := by
  have h2n : 2*d.choose 2=(d-1)*d := by
    simpa [Nat.descFactorial,Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose d 2).symm
  have h3n : 6*d.choose 3=(d-2)*((d-1)*d) := by
    simpa [Nat.descFactorial,Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose d 3).symm
  have ds1 : ((d-1 : ℕ) : ℚ)=(d:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; rfl
  have ds2 : ((d-2 : ℕ) : ℚ)=(d:ℚ)-2 := by rw [Nat.cast_sub (by omega)]; rfl
  have h2 : (d.choose 2:ℚ)=((d:ℚ)-1)*d/2 := by
    have h : (2:ℚ)*(d.choose 2:ℚ)=((d-1:ℕ):ℚ)*d := by exact_mod_cast h2n
    rw [ds1] at h
    linarith
  have h3 : (d.choose 3:ℚ)=((d:ℚ)-2)*(((d:ℚ)-1)*d)/6 := by
    have h : (6:ℚ)*(d.choose 3:ℚ)=((d-2:ℕ):ℚ)*(((d-1:ℕ):ℚ)*d) := by exact_mod_cast h3n
    rw [ds1,ds2] at h
    linarith
  have nine : (9:ℚ)≤d := by exact_mod_cast hd
  have pos : 0<(d:ℚ)^2-76 := by nlinarith [mul_nonneg (sub_nonneg.mpr nine) (show (0:ℚ)≤d+9 by positivity)]
  have cmp : (d:ℚ)*((d.choose 3:ℚ)+q*((d-2:ℕ):ℚ)+6*q) < ((d.choose 2:ℚ)+q)^2 := by
    rw [ds2,h2,h3]
    nlinarith [sq_nonneg (2*(q:ℚ)-5*d),mul_pos (sq_pos_of_pos (show (0:ℚ)<d by linarith)) pos]
  exact_mod_cast cmp

theorem second_shell_scalar_strict (d q c s2 s3 : ℕ) (hd : 2≤d)
    (qcap : q≤d.choose 2) (q7 : d=7 → q≤13) (q8 : d=8 → q≤11)
    (cmax : c≤3*q) (cinc : 2*c≤(d-2)*q)
    (two : d.choose 2+q ≤ s2) (three : s3≤d.choose 3+q*(d-2)+2*c) :
    d*s3 < s2^2 := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left d three)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left two 2)
  by_cases rank : 9≤d
  · apply lt_of_le_of_lt _ (large_rank_strict d q rank)
    apply Nat.mul_le_mul_left
    omega
  · have maxChoice : d.choose 2<29 := by interval_cases d <;> decide
    apply lt_of_le_of_lt _ (finite_strict ⟨d,by omega⟩ ⟨q,by omega⟩ hd q7 q8)
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact le_min cmax (by change c≤(d-2)*q/2;omega)

#print axioms second_shell_scalar_strict
end AssocMarked
