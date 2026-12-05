import KernelPowerSeries

open PowerSeries HuchtKernel
open scoped PowerSeries.WithPiTopology

namespace HuchtHall

theorem w_central (n : ℕ) : w n = (Nat.centralBinom n : ℚ)/4^n := by
  induction n with
  | zero => norm_num [w,Nat.centralBinom]
  | succ n ih =>
    have e := congrArg (fun a : ℕ => (a : ℚ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at e
    rw [w,ih,pow_succ]
    field_simp
    linear_combination 2*e.symm

/-- The contribution of 2r copies of part m to the Hall square of the
power-sum exponential. -/
theorem multiplicity_norm (m r : ℕ) (hm : 0 < m) :
    ((-1:ℚ)^r/((2*(m:ℚ))^r*r.factorial))^2 *
       ((m:ℚ)^(2*r)*(2*r).factorial) = w r := by
  rw [w_central,Nat.centralBinom_eq_two_mul_choose,two_mul r,Nat.cast_add_choose ℚ]
  rw [pow_add,mul_pow,div_pow]
  have s : ((-1:ℚ)^r)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [s]
  have t : (4:ℚ)^r = (2^r:ℚ)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [t]
  field_simp

noncomputable def gaussian : FPS := mk w

lemma gaussian_derivative : gaussian = -(C (2:ℚ)*derivative ℚ A) := by
  apply PowerSeries.ext
  intro n
  simp only [gaussian,coeff_mk,map_neg,coeff_C_mul,coeff_derivative,A,a]
  field_simp

lemma gaussian_inverse : gaussian*A = 1 := by
  have e := congrArg (derivative ℚ) A_squared
  rw [pow_two,(derivative ℚ).leibniz] at e
  simp only [smul_eq_mul,map_sub,PowerSeries.derivative_one,PowerSeries.derivative_X] at e
  rw [gaussian_derivative,show C (2:ℚ) = (2:FPS) by exact map_ofNat _ 2]
  linear_combination -e

lemma gaussian_squared : gaussian^2 = (mk 1 : FPS) := by
  have h := mk_one_mul_one_sub_eq_one ℚ
  apply mul_right_cancel₀ (b := (1:FPS)-X) (by
    intro eq
    have := congrArg (coeff 0) eq
    simp at this)
  rw [h,← A_squared,← mul_pow,gaussian_inverse,one_pow]

/-- In the graded topology the factor for part m is precisely substitution
of X^m in the multiplicity series. -/
lemma expanded_factor (f : ℕ → ℚ) (hf : f 0 = 1) (m : ℕ) (hm : 0 < m) :
    expand m hm.ne' (mk f) =
      1 + ∑' j : ℕ, f (j+1) • (X:FPS)^(m*(j+1)) := by
  have hsum : HasSum (fun j : ℕ => f j • (X:FPS)^(m*j)) (expand m hm.ne' (mk f)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    simp only [map_smul,coeff_X_pow,smul_eq_mul,mul_ite,mul_one,mul_zero,coeff_expand,coeff_mk]
    by_cases d : m ∣ n
    · obtain ⟨k,rfl⟩ := d
      have eq : (fun i : ℕ => if k=i then f i else 0) = (fun i => if i=k then f k else 0) := by
        funext i
        by_cases hi : i = k
        · simp [hi]
        · simp [hi,Ne.symm hi]
      simpa [hm.ne',Nat.mul_div_cancel_left _ hm,eq] using
        (hasSum_ite_eq k (f k) (SummationFilter.unconditional ℕ))
    · have hn (j : ℕ) : n ≠ m*j := fun e => d ⟨j,e⟩
      simp [d,hn]
  rw [← hsum.tsum_eq,hsum.summable.tsum_eq_zero_add]
  simp [hf]

theorem gaussian_partition_square :
    (Nat.Partition.genFun (fun _ r => w r))^2 =
      Nat.Partition.genFun (fun _ _ => (1:ℚ)) := by
  have h := Nat.Partition.hasProd_genFun (fun _ r => w r)
  have h' := Nat.Partition.hasProd_genFun (fun _ _ => (1:ℚ))
  apply (h.pow 2).unique
  convert h' using 1
  funext i
  rw [← expanded_factor w (by rfl) (i+1) (by omega),
      ← expanded_factor (fun _ => (1:ℚ)) rfl (i+1) (by omega),←map_pow]
  exact congrArg (expand (i+1) (by omega)) gaussian_squared

theorem gaussian_square_coeff (n : ℕ) :
    coeff n ((Nat.Partition.genFun (fun _ r => w r))^2) =
      (Fintype.card (Nat.Partition n) : ℚ) := by
  rw [gaussian_partition_square,Nat.Partition.coeff_genFun]
  simp [Finsupp.prod]

end HuchtHall
#print axioms HuchtHall.multiplicity_norm
#print axioms HuchtHall.gaussian_square_coeff
