import LinearShellCoefficients
import LinearLogDerivative

/-! Newton's coefficient recurrence, in the normalization used by the ratio estimate. -/
open PowerSeries Finset
namespace LinearShell
noncomputable section

theorem convolution_sum (b a : ℕ→ℝ) (m k : ℕ) :
    convolution b a m k=∑i∈range (k+1),b (m+i)*a (k-i) := by
  induction k generalizing m with
  | zero => simp [convolution]
  | succ k ih =>
    rw [convolution,ih (m+1),sum_range_succ' (fun i=>b (m+i)*a (k+1-i)) (k+1)]
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_add_right]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show m+1+i=m+(i+1) by omega]

@[simp] theorem logDerivative_zero_coeff (p : Seriesˣ) : coeff 0 (logDerivative p)=0 := by
  rw [logDerivative,coeff_mul]
  simp [coeff_euler]

theorem newton (p : Seriesˣ) (k : ℕ) :
    ∑i∈range (k+1),coeff (i+1) (logDerivative p)*coeff (k-i) (p:Series) =
      ((k:ℝ)+1)*coeff (k+1) (p:Series) := by
  have e : logDerivative p*(p:Series)=euler p:=by simp [logDerivative,mul_assoc]
  have h:=congrArg (coeff (k+1)) e
  rw [coeff_mul,coeff_euler,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [sum_range_succ'] at h
  simpa [Nat.cast_succ] using h

theorem first_logDerivative (p : Seriesˣ) (h0 : coeff 0 (p:Series)=1) :
    coeff 1 (logDerivative p)=coeff 1 (p:Series) := by
  have h:=newton p 0
  simpa [h0] using h

theorem second_logDerivative (p : Seriesˣ) (h0 : coeff 0 (p:Series)=1) :
    coeff 2 (logDerivative p)=2*coeff 2 (p:Series)-(coeff 1 (p:Series))^2 := by
  have h:=newton p 1
  simp only [sum_range_succ,sum_range_zero,zero_add,h0,first_logDerivative p h0,mul_one] at h
  norm_num at h
  linarith only [h]

def normalA (C : ℝ) (p : Seriesˣ) (k : ℕ) := coeff k (p:Series)/C^k
def normalB (d C : ℝ) (p : Seriesˣ) (i : ℕ) := coeff (i+1) (logDerivative p)/(d*C^i)

theorem scaled_newton (d C : ℝ) (hd : 0<d) (hC : 0<C) (p : Seriesˣ) (k : ℕ) :
    ((k:ℝ)+1)*(C/d)*normalA C p (k+1) =
    convolution (normalB d C p) (normalA C p) 0 k := by
  rw [convolution_sum]
  simp only [normalA,normalB,zero_add]
  calc
    _ = (((k:ℝ)+1)*coeff (k+1) (p:Series))/(d*C^k):=by
      rw [pow_succ];field_simp
    _ = (∑i∈range (k+1), coeff (i+1) (logDerivative p)*coeff (k-i) (p:Series))/(d*C^k):=by
      rw [newton]
    _ = _:=by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro i hi
      have split : C^k=C^i*C^(k-i):=by rw [←pow_add,show i+(k-i)=k by have:=mem_range.mp hi;omega]
      rw [split]
      ring

theorem strict_of_log_stability (p : Seriesˣ) (d C : ℝ) (hd : 0<d) (hC : 0<C)
    (zero : coeff 0 (p:Series)=1) (first : coeff 1 (p:Series)=d)
    (stable : RatioStability (normalB d C p))
    (k : ℕ) (lo : 1≤k) (hi : 16*(k:ℝ)*C≤d) :
    coeff (k-1) (p:Series)*coeff (k+1) (p:Series)<(coeff k (p:Series))^2 := by
  have one : normalB d C p 0=1:=by simp [normalB,first_logDerivative p zero,first,hd.ne']
  have start : 0<normalA C p 0:=by simp [normalA,zero]
  have same : 16*(k:ℝ)*(C/d)≤1 := by
    rw [←mul_div_assoc,div_le_one hd];exact hi
  have h:=coefficient_strict_of_stability (div_pos hC hd) stable one start same
    (fun j _=>scaled_newton d C hd hC p j) k lo le_rfl
  simp only [normalA,div_pow,div_mul_div_comm] at h
  have den : C^(k-1)*C^(k+1)=(C^k)^2 := by
    rw [←pow_add,←pow_mul];congr 1;omega
  rw [den] at h
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp h

theorem strict_from_logDerivative (p : Seriesˣ) (d C : ℝ) (hd : 0<d) (hC : 0<C)
    (zero : coeff 0 (p:Series)=1) (first : coeff 1 (p:Series)=d)
    (bound : ∀i, |coeff (i+1) (logDerivative p)|≤d*C^i)
    (k : ℕ) (lo : 1≤k) (hi : 16*(k:ℝ)*C≤d) :
    coeff (k-1) (p:Series)*coeff (k+1) (p:Series)<(coeff k (p:Series))^2 := by
  have normalized (i : ℕ) : |normalB d C p i|≤1 := by
    rw [normalB,abs_div,abs_of_pos (by positivity : 0<d*C^i)]
    exact (div_le_one (by positivity)).mpr (bound i)
  apply strict_of_log_stability p d C hd hC zero first _ k lo hi
  apply stability_of_unit normalized
  simp [normalB,first_logDerivative p zero,first,hd.ne']

end
end LinearShell
#print axioms LinearShell.strict_from_logDerivative
