import PolygonLinearShells
import PolymerBernoulliNorm
import LinearHornerEnvelope

/-! The fourth-order local estimates are unnecessary for this all-index bound.
The first two shell sizes and the deletion norm at radius 1/56 suffice. -/
open Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219
namespace PolygonShell

theorem strict_linear_1024 {n k : ℕ} (hn : 3≤n) (T : Tri n) (lo : 1≤k) (range : 1024*k≤n-3) :
    s n T (k-1)*s n T (k+1)<(s n T k)^2 := by
  have h2 : 2≤n:=by omega
  let p:=partitionUnit h2 T T.val
  let d : ℝ:=T.val.card
  have size:=AssocEnum.size_tri h2 T
  have dn : 0<T.val.card:=by omega
  have hd : 0<d:=by dsimp [d];exact_mod_cast dn
  have zero : coeff 0 (p:Series)=1:=partition_zero_real h2 T T.val
  have first : coeff 1 (p:Series)=d:=partition_one_real hn T T.val Subset.rfl
  have bound (j : ℕ) : |normalB d 64 p j|≤6 := by
    have all:=total_logDerivative_bound (by norm_num : (0:ℝ)≤1/56)
      (by norm_num : 0≤delta) (by norm_num : delta<1) (partitionUnit h2 T)
      (partitionUnit_empty h2 T) (j+1) T.val (fun U sub x hx=>bernoulli_deletion_norm hn T (j+1) U sub x hx)
    have termBound:=(term_le_mass (by norm_num : (0:ℝ)≤1/56) (i:=j+1) (M:=j+1) le_rfl
      (logDerivative p)).trans all
    change |coeff (j+1) (logDerivative p)| * (1/56)^(j+1)≤d*(((j+1:ℕ):ℝ)*(1/32)/(1-1/32)) at termBound
    rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)] at termBound
    push_cast at termBound
    rw [normalB,abs_div,abs_of_pos (by positivity : 0<d*64^j),div_le_iff₀ (by positivity)]
    apply termBound.trans
    have scale:=mul_le_mul_of_nonneg_left (coefficient_56 j) hd.le
    calc
      _ = d*(((j:ℝ)+1)*56^(j+1)/31) := by ring
      _ ≤ d*(6*64^j) := scale
      _ = _ := by ring
  have b0 : normalB d 64 p 0=1 := by simp [normalB,first_logDerivative p zero,first,hd.ne']
  have b1 : |normalB d 64 p 1|≤1/8 := by
    rw [normalB,abs_div,abs_of_pos (by positivity : 0<d*64^1),div_le_iff₀ (by positivity),
      second_logDerivative p zero,first]
    have h:=partition_two_estimate h2 T
    change |2*coeff 2 (p:Series)-d^2|≤3*d at h
    norm_num1
    linarith
  have lim : (1024:ℝ)*k≤d:=by dsimp [d];exact_mod_cast (by omega : 1024*k≤T.val.card)
  have proof:=strict_of_log_stability p d 64 hd (by norm_num) zero first
    (stability_of_six bound b0 b1) k lo (by linarith only [lim])
  simp only [p,partitionUnit_val,coeff_partition_all_real] at proof
  exact_mod_cast proof

end PolygonShell
#print axioms PolygonShell.strict_linear_1024
