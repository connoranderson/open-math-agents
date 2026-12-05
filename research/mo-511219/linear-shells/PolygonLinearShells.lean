import PolymerDeletionNorm
import LinearLogDerivative
import LinearNewton

/-! Uniform strict log-concavity at all indices k with 8192k at most the number
of internal diagonals of the rooted polygon triangulation. -/
open Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219
namespace PolygonShell

theorem logDerivative_shell_bound {n : ℕ} (hn : 3≤n) (T : Tri n) (j : ℕ) :
    |coeff (j+1) (logDerivative (partitionUnit (by omega) T T.val))|≤(T.val.card:ℝ)*512^j := by
  let p:=partitionUnit (by omega) T T.val
  have h2 : 2≤n := by omega
  have constant : coeff 0 (p:Series)=1:=partition_zero_real h2 T T.val
  have first : coeff 1 (p:Series)=T.val.card:=partition_one_real hn T T.val Subset.rfl
  rcases (by omega : j=0 ∨ j=1 ∨ 2≤j) with rfl|rfl|large
  · change |coeff 1 (logDerivative p)|≤_
    rw [first_logDerivative p constant,first]
    simp
  · change |coeff 2 (logDerivative p)|≤_
    rw [second_logDerivative p constant,first]
    have two:=partition_two_estimate h2 T
    exact two.trans (by simp only [pow_one];nlinarith [Nat.cast_nonneg (α:=ℝ) T.val.card])
  · have all:=total_logDerivative_bound (by norm_num : 0≤radius) (by norm_num : 0≤delta)
      (by norm_num : delta<1) (partitionUnit h2 T) (partitionUnit_empty h2 T)
      (j+1) T.val (fun U sub x hx=>deletion_norm hn T (j+1) U sub x hx)
    have termBound:=(term_le_mass (by norm_num : 0≤radius) (i:=j+1) (M:=j+1) le_rfl
      (logDerivative p)).trans all
    change |coeff (j+1) (logDerivative p)| * (1/128)^(j+1)≤
      (T.val.card:ℝ)*(((j+1:ℕ):ℝ)*(1/32)/(1-1/32)) at termBound
    rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)] at termBound
    have const:=higher_log_coefficient j large
    have scale:=mul_le_mul_of_nonneg_left const (Nat.cast_nonneg (α:=ℝ) T.val.card)
    change |coeff (j+1) (logDerivative p)|≤_
    push_cast at termBound
    apply termBound.trans
    calc
      _ = (T.val.card:ℝ)*(((j:ℝ)+1)*128^(j+1)/31) := by ring
      _ ≤ _ := scale

theorem strict_linear_shell {n k : ℕ} (hn : 3≤n) (T : Tri n) (lo : 1≤k) (range : 8192*k≤n-3) :
    s n T (k-1)*s n T (k+1)<(s n T k)^2 := by
  have h2 : 2≤n:=by omega
  let p:=partitionUnit h2 T T.val
  have zero : coeff 0 (p:Series)=1:=partition_zero_real h2 T T.val
  have first : coeff 1 (p:Series)=T.val.card:=partition_one_real hn T T.val Subset.rfl
  have size:=AssocEnum.size_tri h2 T
  have pos : 0<T.val.card:=by omega
  have lim : (8192:ℝ)*k≤T.val.card:=by exact_mod_cast (by omega : 8192*k≤T.val.card)
  have proof:=strict_from_logDerivative p (T.val.card:ℝ) 512 (by exact_mod_cast pos) (by norm_num)
    zero first (logDerivative_shell_bound hn T) k lo (by linarith only [lim])
  simp only [p,partitionUnit_val,coeff_partition_all_real] at proof
  exact_mod_cast proof

end PolygonShell
#print axioms PolygonShell.logDerivative_shell_bound
#print axioms PolygonShell.strict_linear_shell
