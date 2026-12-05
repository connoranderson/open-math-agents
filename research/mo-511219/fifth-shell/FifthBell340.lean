import FifthBellBudget
import FifthBellFifth
import PolymerBernoulliNorm
import LinearNewton

open Classical Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219
namespace PolygonShell.FifthBell
noncomputable section

def numeratorFive (j:ℕ) : ℝ := if j=1 then 3 else if j=2 then 16 else if j=3 then 200 else if j=4 then 660000 else ((j:ℝ)+1)*56^(j+1)/31
def capFive (j:ℕ) : ℝ := if j=0 then 1 else numeratorFive j/340^j

theorem fifth_from_340 {n} (hn : 3≤n) (T : Tri n) (large : 340≤T.val.card) :
    s n T 4*s n T 6<s n T 5^2 := by
  have h2 : 2 ≤ n:=by omega
  let p:=partitionUnit h2 T T.val
  let d : ℝ:=T.val.card
  have big : 340 ≤ d:=by dsimp [d]; exact_mod_cast large
  have hd : 0<d:=by linarith
  have zero : coeff 0 (p:Series)=1:=partition_zero_real h2 T T.val
  have one : coeff 1 (p:Series)=d:=partition_one_real hn T T.val Subset.rfl
  have n0 : normalA d p 0=1:=by simp [normalA,zero]
  have b0 : normalB d d p 0=1:=by simp [normalB,first_logDerivative p zero,one,hd.ne']
  have hi (j : ℕ) : |coeff (j+1) (logDerivative p)| ≤ d*((j:ℝ)+1)*56^(j+1)/31 := by
    have all:=total_logDerivative_bound (by norm_num : (0:ℝ) ≤ 1/56)
      (by norm_num : 0 ≤ delta) (by norm_num : delta<1) (partitionUnit h2 T)
      (partitionUnit_empty h2 T) (j+1) T.val (fun U sub x hx=>bernoulli_deletion_norm hn T (j+1) U sub x hx)
    have termBound:=(term_le_mass (by norm_num : (0:ℝ) ≤ 1/56) (i:=j+1) le_rfl (logDerivative p)).trans all
    change |coeff (j+1) (logDerivative p)| * (1/56)^(j+1) ≤ d*(((j+1:ℕ):ℝ)*(1/32)/(1-1/32)) at termBound
    rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)] at termBound
    push_cast at termBound
    exact termBound.trans_eq (by ring)
  have localCoeffs:=local_bounds hn T (by omega)
  have localFive:=fifth_log_bound hn T (by omega)
  have allBounds (j:ℕ) : |normalB d d p j|≤capFive j := by
    by_cases j0:j=0
    · subst j;rw [b0];norm_num [capFive]
    have pos:0≤numeratorFive j:=by unfold numeratorFive;split_ifs <;> positivity
    have bound : |coeff (j+1) (logDerivative p)|≤d*numeratorFive j := by
      by_cases j1:j=1
      · subst j
        rw [show 1+1=2 by decide,second_logDerivative p zero,one]
        simpa [numeratorFive,d,p,mul_comm] using partition_two_estimate h2 T
      by_cases j2:j=2
      · subst j;simpa [numeratorFive,d,p,mul_comm] using localCoeffs.1
      by_cases j3:j=3
      · subst j;simpa [numeratorFive,d,p,mul_comm] using localCoeffs.2
      by_cases j4:j=4
      · subst j;simpa [numeratorFive,d,p,mul_comm] using localFive
      simpa [numeratorFive,j1,j2,j3,j4,mul_assoc,mul_div_assoc] using hi j
    have pw:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤340) big j
    rw [normalB,abs_div,abs_of_pos (by positivity : 0<d*d^j),capFive,if_neg j0,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (d*numeratorFive j)*340^j:=mul_le_mul_of_nonneg_right bound (by positivity)
      _ ≤ numeratorFive j*(d*d^j):=by rw [mul_assoc,mul_left_comm d (numeratorFive j)];gcongr
  have stepRec (k : ℕ) (_ : k ≤ 5) : ((k:ℝ)+1)*normalA d p (k+1)=convolution (normalB d d p) (normalA d p) 0 k := by
    simpa only [div_self hd.ne',mul_one] using scaled_newton d d hd hd p k
  have result:=fifth_strict_of_budget _ (by norm_num [capFive,numeratorFive,terms,budget,mon,List.map,List.prod]) _ _ n0 b0 allBounds stepRec
  simp only [normalA] at result
  have same : d^4*d^6=(d^5)^2 :=by ring
  rw [div_mul_div_comm,div_pow,same,div_lt_div_iff_of_pos_right (by positivity)] at result
  simp only [p,partitionUnit_val,coeff_partition_all_real] at result
  exact_mod_cast result

end
end PolygonShell.FifthBell
#print axioms PolygonShell.FifthBell.fifth_from_340
