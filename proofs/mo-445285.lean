import OMAStatements.S_mo_445285
import Mathlib
/-!
# The involution and long-cycle recurrence

Mikhail Kurkov posed the recurrence in MathOverflow question 445285. We prove it
using the exponential generating functions of involutions and permutations with
all cycles of length at least three. Multiplication by degree is realized by the
Euler derivative, and conjugating this operator gives the proposed array rule.
-/
namespace OMA.S_mo_445285
open PowerSeries
noncomputable section

def u (k : ℕ) : ℚ := (involutions k:ℚ)/(k.factorial:ℚ)
def v (k : ℕ) : ℚ := (longCycles k:ℚ)/(k.factorial:ℚ)
def A : ℚ⟦X⟧ := mk u
def B : ℚ⟦X⟧ := mk v
def D : ℚ⟦X⟧ := (1-X)*B

lemma u_step (k : ℕ) : u (k+2)*(k+2:ℚ)=u (k+1)+u k := by
  simp only [u,involutions,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  field_simp
  ring

lemma v_step (k : ℕ) : v (k+3)*(k+3:ℚ)=(k+2:ℚ)*v (k+2)+v k := by
  simp only [v,longCycles,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  push_cast
  field_simp
  ring

lemma A_diff : derivative ℚ A = (1+X)*A := by
  ext k
  rw [coeff_derivative,add_mul,one_mul,map_add]
  cases k with
  | zero => norm_num [A,u,involutions,coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_succ_X_mul]
    simpa [A,add_assoc,show (1:ℚ)+1=2 by norm_num] using u_step k

lemma B_diff : (1-X)*derivative ℚ B = X^2*B := by
  ext k
  rw [sub_mul,one_mul,map_sub,coeff_derivative]
  rcases k with _|(_|k)
  · norm_num [B,v,longCycles,coeff_zero_eq_constantCoeff_apply]
  · norm_num [B,v,longCycles,coeff_succ_X_mul,coeff_derivative,coeff_X_pow_mul']
  · rw [coeff_succ_X_mul,coeff_derivative,coeff_X_pow_mul B 2 k]
    simp only [B,coeff_mk,Nat.cast_add,Nat.cast_one]
    have h := v_step k
    linarith

lemma D_diff : derivative ℚ D= -(1+X)*D := by
  unfold D
  rw [Derivation.leibniz,map_sub,derivative_one,derivative_X]
  simp only [smul_eq_mul,zero_sub,B_diff]
  ring

lemma DA_one : D*A=1 := by
  have hd : derivative ℚ (D*A)=0 := by
    rw [Derivation.leibniz,A_diff,D_diff,smul_eq_mul,smul_eq_mul];ring
  ext k
  cases k with
  | zero => norm_num [D,A,B,u,v,involutions,longCycles,coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    have e := congrArg (coeff (R:=ℚ) k) hd
    rw [coeff_derivative,map_zero] at e
    rcases mul_eq_zero.mp e with hh|hh
    · simp [hh,coeff_one]
    · exact (by positivity : (k:ℚ)+1 ≠ 0) hh |>.elim

end
end OMA.S_mo_445285

namespace OMA.S_mo_445285
open PowerSeries
noncomputable section

def euler (P : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative ℚ P
def g (n : ℕ) : ℚ⟦X⟧ := D * (euler^[n]) A
def rSeries (n : ℕ) : ℚ⟦X⟧ := (euler^[n]) A * B

lemma coeff_euler (P : ℚ⟦X⟧) (k : ℕ) : coeff k (euler P)=(k:ℚ)*coeff k P := by
  cases k with
  | zero => simp [euler,coeff_zero_eq_constantCoeff_apply]
  | succ k => rw [euler,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma coeff_euler_pow (n j : ℕ) : coeff j ((euler^[n]) A)=(j:ℚ)^n * u j := by
  induction n with
  | zero => simp [A]
  | succ n ih => rw [Function.iterate_succ_apply',coeff_euler,ih,pow_succ];ring

lemma coeff_rSeries (n k : ℕ) : coeff k (rSeries n)=R n k := by
  rw [rSeries,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,R,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hf : (k.choose j:ℚ)*(j.factorial:ℚ)*((k-j).factorial:ℚ)=(k.factorial:ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [coeff_euler_pow]
  simp only [B,coeff_mk,u,v]
  apply (eq_div_iff (by positivity : (k.factorial:ℚ) ≠ 0)).mpr
  rw [←hf]
  field_simp

lemma g_step (n : ℕ) : g (n+1)=euler (g n)+(X+X^2)*g n := by
  simp only [g,Function.iterate_succ_apply',euler,Derivation.leibniz,D_diff,smul_eq_mul]
  ring

lemma coeff_g (n : ℕ) : ∀ k, coeff k (g n)=(T n k:ℚ) := by
  induction n with
  | zero =>
    intro k
    simp [g,DA_one,T,coeff_one]
  | succ n ih =>
    intro k
    rw [g_step,add_mul,map_add,map_add,coeff_euler]
    rcases k with _|(_|k)
    · simp [coeff_zero_eq_constantCoeff_apply,T]
    · simp [coeff_succ_X_mul,coeff_X_pow_mul',ih,T]
    · rw [coeff_succ_X_mul,coeff_X_pow_mul (g n) 2 k,ih,ih,ih]
      simp [T,Nat.cast_add,Nat.cast_mul]
      ring

lemma recurrence_solution (n k : ℕ) :
    R n k=(T n k:ℚ)+(if k=0 then 0 else R n (k-1)) := by
  have rel : g n=(1-X)*rSeries n := by unfold g D rSeries;ring
  have he := coeff_g n k
  rw [rel,sub_mul,one_mul,map_sub,coeff_rSeries] at he
  cases k with
  | zero =>
    simpa [coeff_zero_eq_constantCoeff_apply] using he
  | succ j =>
    rw [coeff_succ_X_mul,coeff_rSeries] at he
    simpa using (sub_eq_iff_eq_add.mp he)

end
end OMA.S_mo_445285
theorem OMA.solution : type_of% @OMA.S_mo_445285.main := OMA.S_mo_445285.recurrence_solution
