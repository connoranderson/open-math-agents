import FifthWeights
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Fifth

theorem inversion_min {n : ℕ} (T : Tri n) (S : Finset (Diag n)) :
    (∑r∈range (S.card+1),∑A∈S.powersetCard r,minWeight T A)=(minimum T S:ℤ) := by
  rw [←Finset.sum_powerset]
  exact BooleanDiff.inversion _ _

theorem minWeight_two {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (size : S.card=2) :
    minWeight T S=flag (S∈conflictPairs T) := by
  have inv:=inversion_min T S
  have one : ∑A∈S.powersetCard 1,minWeight T A=0 := by
    apply sum_eq_zero
    intro A h
    obtain ⟨a,sz⟩:=mem_powersetCard.mp h
    exact minWeight_one hn T A (a.trans sub) sz
  have two : S.powersetCard 2={S}:=by rw [←size,powersetCard_self]
  rw [size] at inv
  simp only [sum_range_succ,sum_range_zero,powersetCard_zero,sum_singleton,minWeight_empty,one,two,zero_add,add_zero] at inv
  rw [minimum_small hn T S sub size.le,h_pair _ _ size] at inv
  unfold flag
  by_cases e : S∈conflictPairs T <;> simp [e] at inv ⊢ <;> omega

theorem sum_two {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) :
    (∑A∈S.powersetCard 2,minWeight T A)=(h T S:ℤ) := by
  have eq : (S.powersetCard 2).filter (·∈conflictPairs T)=(conflictPairs T).filter (·⊆S) := by
    ext A
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun e=>⟨e.2,e.1.1⟩,fun e=>⟨⟨e.2,(mem_powersetCard.mp (conflicts_two T e.1)).2⟩,e.1⟩⟩
  calc
    _ = ∑A∈S.powersetCard 2,if A∈conflictPairs T then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨a,sz⟩:=mem_powersetCard.mp ha
      rw [minWeight_two hn T A (a.trans sub) sz]
      by_cases hit : A∈conflictPairs T <;> simp [flag,hit]
    _ = _ := by rw [←sum_filter,eq];simp [h,AssocMarked.RankThree.count]

theorem minWeight_three {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (size : S.card=3) :
    minWeight T S=tripleCorrection T S := by
  have inv:=inversion_min T S
  have one : ∑A∈S.powersetCard 1,minWeight T A=0 := by
    apply sum_eq_zero
    intro A h
    obtain ⟨a,sz⟩:=mem_powersetCard.mp h
    exact minWeight_one hn T A (a.trans sub) sz
  have three : S.powersetCard 3={S}:=by rw [←size,powersetCard_self]
  rw [size] at inv
  simp only [sum_range_succ,sum_range_zero,powersetCard_zero,sum_singleton,minWeight_empty,one,three,
    sum_two hn T S sub,zero_add,add_zero,minimum,size] at inv
  unfold tripleCorrection
  omega

theorem next_small {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (small : S.card≤2) :
    nextCount T S=0 := by
  obtain ⟨v,hv,eq⟩:=RankFour.tables hn T S sub (by omega)
  have v2 : v.2=0 := by
    interval_cases sz : S.card <;> simp only [RankFour.allowed,mem_insert,mem_singleton] at hv
    · rw [hv]
    · rw [hv]
    · rcases hv with h|h <;> rw [h]
  simp [nextCount,eq,v2]

theorem nextWeight_small {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (small : S.card≤2) :
    nextWeight T S=0 := by
  apply sum_eq_zero
  intro A ha
  have a:=mem_powerset.mp ha
  rw [next_small hn T A (a.trans sub) ((card_le_card a).trans small),mul_zero]

theorem nextWeight_three {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (sz : S.card=3) :
    nextWeight T S=(residual T S 4:ℤ) := by
  unfold nextWeight BooleanDiff.diff
  rw [sum_eq_single S]
  · simp [sz,nextCount]
  · intro A ha ne
    have a:=mem_powerset.mp ha
    have small : A.card< S.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨a,ne⟩)
    rw [next_small hn T A (a.trans sub) (by omega),mul_zero]
  · exact fun no=>(no (mem_powerset.mpr (Subset.rfl))).elim

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.minWeight_three
#print axioms PolygonShell.Fifth.nextWeight_three
