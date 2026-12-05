import PolymerActivity
import PolymerWeighted

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell
namespace PolygonPolymer

theorem coeff_partition_zero {n} (hn : 2≤n) (T : Tri n) (U : Finset (Diag n)) :
    (partition T U).coeff 0=1 := by
  classical
  rw [partition,Polynomial.finsetSum_coeff,sum_eq_single ∅,activity_empty,Polynomial.coeff_one_zero]
  · intro S _ ne
    rw [coeff_activity]
    exact residual_le_rank hn T S 0 (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
  · intro h
    exact (h (mem_powerset.mpr (empty_subset _))).elim

theorem coeff_partition_one {n} (hn : 3≤n) (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) :
    (partition T U).coeff 1=U.card := by
  classical
  have eq (S) (su : S∈U.powerset) : (activity T S).coeff 1 = if S.card=1 then 1 else 0 := by
    by_cases one : S.card=1
    · obtain ⟨a,rfl⟩:=card_eq_one.mp one
      rw [activity_singleton hn T (sub (mem_powerset.mp su (mem_singleton_self a))),if_pos one]
      simp
    · rw [if_neg one]
      by_cases e : S=∅
      · subst S;simp [Polynomial.coeff_one]
      · rw [coeff_activity]
        have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        exact residual_le_rank (by omega) T S 1 (by omega)
  rw [partition,Polynomial.finsetSum_coeff,sum_congr rfl eq,←card_filter]
  have same : U.powerset.filter (fun S=>S.card=1)=U.powersetCard 1 := by ext;simp
  simp [same]

theorem coeff_partition_all_real {n} (T : Tri n) (k : ℕ) :
    PowerSeries.coeff k (realSeries (partition T T.val))=(s n T k : ℝ) := by
  rw [coeff_realSeries,coeff_partition_all]

@[simp] theorem realSeries_X : realSeries Polynomial.X=PowerSeries.X := by
  simp [realSeries]

theorem weighted_singleton {n} (hn : 3≤n) (T : Tri n) {a} (ha : a∈T.val)
    (r : ℝ) (hr : 0≤r) (M : ℕ) :
    LinearShell.mass r M (realSeries (activity T {a}))≤r := by
  rw [activity_singleton hn T ha]
  exact (mass_realSeries r hr M Polynomial.X).trans_eq (Polynomial.eval₂_X ..)

end PolygonPolymer
#print axioms PolygonPolymer.coeff_partition_zero
#print axioms PolygonPolymer.coeff_partition_one
