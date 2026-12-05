import PolymerInitial
import PolymerTraces
import IncidentBudget

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell
open LinearShell
noncomputable section
namespace PolygonPolymer

def partitionUnit {n} (hn : 2≤n) (T : Tri n) (U : Finset (Diag n)) : Seriesˣ :=
  (show IsUnit (realSeries (partition T U)) from by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_realSeries,coeff_partition_zero hn]
    simp).unit

@[simp] theorem partitionUnit_val {n} (hn : 2≤n) (T : Tri n) (U : Finset (Diag n)) :
    (↑(partitionUnit hn T U):Series)=realSeries (partition T U) := IsUnit.unit_spec _

@[simp] theorem partitionUnit_empty {n} (hn : 2≤n) (T : Tri n) :
    partitionUnit hn T ∅=1 := by
  apply Units.ext
  simp [partition]

theorem partition_zero_real {n} (hn : 2≤n) (T : Tri n) (U : Finset (Diag n)) :
    PowerSeries.coeff 0 (realSeries (partition T U))=1 := by
  rw [coeff_realSeries,coeff_partition_zero hn,Nat.cast_one]

theorem partition_one_real {n} (hn : 3≤n) (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) :
    PowerSeries.coeff 1 (realSeries (partition T U))=(U.card : ℝ) := by
  rw [coeff_realSeries,coeff_partition_one hn T U sub]

theorem partition_two_estimate {n} (hn : 2≤n) (T : Tri n) :
    |2*PowerSeries.coeff 2 (realSeries (partition T T.val))-(T.val.card:ℝ)^2|≤3*(T.val.card:ℝ) := by
  have choose (d : ℕ) : 2*(d.choose 2:ℝ)=(d:ℝ)^2-d := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
      linarith only [ih]
  rw [coeff_partition_all_real,two_shell_exact hn,Nat.cast_add]
  have cap := conflict_incidence_bound T
  have bound : ((conflictPairs T).card:ℝ)≤2*T.val.card := by
    exact_mod_cast (show (conflictPairs T).card≤2*T.val.card by omega)
  have nonneg : (0:ℝ)≤(conflictPairs T).card := by positivity
  rw [abs_le]
  constructor <;> linarith only [choose T.val.card,bound,nonneg,Nat.cast_nonneg (α:=ℝ) T.val.card]

end PolygonPolymer
#print axioms PolygonPolymer.partition_two_estimate
