import GlobalShellSums

open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts AssocMarked AssocFar
namespace PolygonShell

noncomputable def minimum {n : ℕ} (T : Tri n) (S : Finset (Diag n)) := residual T S S.card

theorem min_empty {n : ℕ} (T : Tri n) : minimum T ∅=1 := by
  have h:=congrArg (PowerSeries.coeff 0) (profile_empty T)
  simpa only [minimum,card_empty,AssocCuts.profile,PowerSeries.coeff_mk,PowerSeries.coeff_zero_one] using h

theorem min_single {n : ℕ} (hn : 3≤n) {T : Tri n} {a : Diag n} (ha : a∈T.val) : minimum T {a}=1 := by
  have sub:=singleton_subset_iff.mpr ha
  obtain ⟨v,hv,eq⟩:=RankFour.tables hn T {a} sub (by simp)
  have v1 : v=(1,0) := by simpa [RankFour.allowed] using hv
  simp [minimum,eq,v1]

theorem min_pair {n : ℕ} (hn : 2≤n) {T : Tri n} {a b : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (ab : a≠b) :
    minimum T {a,b}=1+(if {a,b}∈conflictPairs T then 1 else 0) := by
  have eq : {V : Tri n | residualProp T {a,b} 2 V}={V : Tri n | T.val \ V.val={a,b}} := by
    ext V
    constructor
    · exact And.right
    · intro del
      change T.val \ V.val={a,b} at del
      have two : (T.val \ V.val).card=2:=by rw [del,card_pair ab]
      obtain ⟨W,w,v⟩:=two_deleted_path hn two
      let path : (assoc n).Walk T V:=.cons w (.cons v .nil)
      have near : (assoc n).dist T V≤2 := (assoc n).dist_le path
      have reach : (assoc n).Reachable T V:=⟨path⟩
      exact ⟨⟨reach,by have low:=deleted_le_dist hn reach;omega⟩,del⟩
  rw [minimum,card_pair ab,AssocCuts.residual,eq,pair_fiber hn ha hb ab ]
  simp only [pair_conflict_iff ha hb ab]
  split <;> rfl

theorem minimum_product {n : ℕ} (hn : 2≤n) (T : Tri n) {A B : Finset (Diag n)}
    (dis : Disjoint A B) (indep : profile T (A∪B)=profile T A*profile T B) :
    minimum T (A∪B)=minimum T A*minimum T B := by
  have eq:=congrArg (PowerSeries.coeff (A.card+B.card)) indep
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    AssocCuts.profile,PowerSeries.coeff_mk] at eq
  rw [minimum,card_union_of_disjoint dis,eq]
  rw [sum_eq_single A.card]
  · simp [minimum]
  · intro i hi ne
    have := mem_range.mp hi
    by_cases lt : i<A.card
    · rw [residual_le_rank hn T A i lt,zero_mul]
    · rw [residual_le_rank hn T B _ (by omega),mul_zero]
  · intro no
    exact False.elim (no (mem_range.mpr (by omega)))

end PolygonShell
#print axioms PolygonShell.min_pair
#print axioms PolygonShell.minimum_product
