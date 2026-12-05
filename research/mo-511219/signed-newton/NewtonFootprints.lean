import UnionWeights
import PolymerUnits
import LinearNewton

open Classical Finset PowerSeries LinearShell OMA.S_mo_511219 AssocCuts AssocFar PolygonPolymer
namespace PolygonShell.NewtonFootprints
open BooleanUnionWeights

/-- The coefficient indexed by k+1 of zP'/P, in terms of the integer coefficients of P. -/
def newtonInt (p : ℕ→ℤ) (k : ℕ) : ℤ :=
  (k+1)*p (k+1)-∑i : Fin k, newtonInt p i.val*p (k-i.val)
termination_by k
decreasing_by exact i.isLt

noncomputable def raw {n} (T:Tri n) (j:ℕ) (S:Finset (Diag n)) : ℤ:=(partition T S).coeff j
noncomputable def moment {n} (T:Tri n) (k:ℕ) (S:Finset (Diag n)) : ℤ:=newtonInt (fun j=>raw T j S) k

theorem raw_rank {n} (hn:2≤n) (T:Tri n) (j:ℕ) : bounded j (raw T j) := by
  have eq : raw T j=zeta (fun A=>(residual T A j:ℤ)) := by
    funext S; simp only [raw,partition,Polynomial.finsetSum_coeff,coeff_activity,Nat.cast_sum,zeta]
  rw [eq]
  apply bounded_zeta
  intro S big; rw [residual_le_rank hn T S j big,Nat.cast_zero]

theorem bounded_sum {α ι : Type*} [DecidableEq α] (t : Finset ι) (r : ℕ) (f : ι→Finset α→ℤ)
    (bounds : ∀i∈t,bounded r (f i)) : bounded r (fun S=>∑i∈t,f i S) := by
  classical
  intro S large
  simp only [BooleanDiff.diff,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi;exact bounds i hi S large

theorem moment_rank {n} (hn:2≤n) (T:Tri n) (k:ℕ) : bounded (k+1) (moment T k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have term (i : Fin k) : bounded (k+1) (fun S=>moment T i.val S*raw T (k-i.val) S) := by
      have mult:=bounded_mul (ih i i.isLt) (raw_rank hn T (k-i.val))
      rwa [show i.val+1+(k-i.val)=k+1 by omega] at mult
    have sum:=bounded_sum univ (k+1) _ (fun i _=>term i)
    have neg:=bounded_scale sum (-1)
    have main:=bounded_scale (raw_rank hn T (k+1)) ((k:ℤ)+1)
    have eq : moment T k = fun S=>((k:ℤ)+1)*raw T (k+1) S+
        (-1)*(∑i:Fin k,moment T i.val S*raw T (k-i.val) S) := by
      funext S;rw [moment,newtonInt];simp [moment,sub_eq_add_neg]
    rw [eq];exact bounded_add main neg

theorem moment_real {n} (hn:2≤n) (T:Tri n) (k:ℕ) (S:Finset (Diag n)) :
    (moment T k S:ℝ)=coeff (k+1) (logDerivative (partitionUnit hn T S)) := by
  let u:=partitionUnit hn T S
  have val (j:ℕ) : (raw T j S:ℝ)=coeff j (u:Series) := by
    simp [raw,u]
  have zero : coeff 0 (u:Series)=1:=partition_zero_real hn T S
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have e:=newton u k
    rw [sum_range_succ,tsub_self,zero,mul_one,←Fin.sum_univ_eq_sum_range] at e
    rw [moment,newtonInt]
    push_cast
    simp_rw [val]
    have vals (i:Fin k) : (newtonInt (fun j=>raw T j S) i.val:ℝ)=
        coeff (i.val+1) (logDerivative u) :=ih i.val i.isLt
    simp_rw [vals]
    linarith only [e]

end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.moment_rank
#print axioms PolygonShell.NewtonFootprints.moment_real
