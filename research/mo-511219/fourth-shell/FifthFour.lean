import FifthLow
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Fifth

theorem nextWeight_four {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (sz : S.card=4) :
    nextWeight T S=(residual T S 5:ℤ)-∑A∈S.powersetCard 3,(residual T A 4:ℤ) := by
  have inv:=BooleanDiff.inversion (nextCount T) S
  change (∑A∈S.powerset,nextWeight T A)=nextCount T S at inv
  rw [sum_powerset,sz] at inv
  have low (k : ℕ) (small : k≤2) : ∑A∈S.powersetCard k,nextWeight T A=0 := by
    apply sum_eq_zero
    intro A ha
    obtain ⟨a,c⟩:=mem_powersetCard.mp ha
    exact nextWeight_small hn T A (a.trans sub) (by omega)
  have three : (∑A∈S.powersetCard 3,nextWeight T A)=∑A∈S.powersetCard 3,(residual T A 4:ℤ) := by
    apply sum_congr rfl;intro A ha
    obtain ⟨a,c⟩:=mem_powersetCard.mp ha
    exact nextWeight_three hn T A (a.trans sub) c
  have four : S.powersetCard 4={S} := by rw [←sz,powersetCard_self]
  simp only [sum_range_succ,sum_range_zero,low 0 (by decide),low 1 (by decide),low 2 (by decide),three,four,sum_singleton,zero_add,nextCount,sz] at inv
  norm_num only at inv
  omega

theorem minWeight_four {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (sz : S.card=4) :
    minWeight T S=(matching T S:ℤ)+quarticCorrection T S := by
  have inv:=inversion_min T S
  have one : ∑A∈S.powersetCard 1,minWeight T A=0 := by
    apply sum_eq_zero;intro A ha
    obtain ⟨a,c⟩:=mem_powersetCard.mp ha
    exact minWeight_one hn T A (a.trans sub) c
  have three : (∑A∈S.powersetCard 3,minWeight T A)=totalCorrection T S := by
    apply sum_congr rfl;intro A ha
    obtain ⟨a,c⟩:=mem_powersetCard.mp ha
    rw [minWeight_three hn T A (a.trans sub) c]
    exact (triple_bounds hn T A (a.trans sub) c).2.2.2.2.symm
  have four : S.powersetCard 4={S} := by rw [←sz,powersetCard_self]
  rw [sz] at inv
  simp only [sum_range_succ,sum_range_zero,powersetCard_zero,sum_singleton,minWeight_empty,one,three,four,
    sum_two hn T S sub,zero_add,add_zero,minimum,sz] at inv
  unfold quarticCorrection
  omega

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
open HeptagonChart in
theorem heptagon_delay (U : Tri 7) : nextWeight U U.val≤
    (if h U U.val=3 then 4 else 0)+(if h U U.val=4 then 2 else 0) := by
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 U
  rw [nextWeight_four (by decide) _ _ (Subset.rfl) (AssocEnum.size_tri (by decide) _)]
  change (residual _ (chart.face (chart.center i)) 5:ℤ)-(∑A∈(chart.row i).powersetCard 3,(residual (chart.vertex i) A 4:ℤ))≤
    (if h (chart.vertex i) (chart.face (chart.center i))=3 then 4 else 0)+(if h (chart.vertex i) (chart.face (chart.center i))=4 then 2 else 0)
  rw [chart.all_triples,sum_image (fun a _ b _ eq=>chart.inj eq),chart.h_eq (by decide),chart.residual_eq]
  simp_rw [chart.residual_eq]
  exact (by decide : ∀i:Fin 42,(chart.count i (chart.center i) 5:ℤ)-(∑u∈chart.triples i,(chart.count i u 4:ℤ))≤
    (if chart.edgeCount i (chart.center i)=3 then 4 else 0)+(if chart.edgeCount i (chart.center i)=4 then 2 else 0)) i

theorem minWeight_map {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n} (model : FaceModel T U f)
    {S : Finset (Diag m)} (sub : S⊆U.val) : minWeight T (S.map f)=minWeight U S := by
  unfold minWeight
  rw [BooleanDiff.diff_map]
  apply BooleanDiff.congr_on;intro A a
  rw [minimum,card_map,model.residual_eq (a.trans sub)];rfl

theorem nextWeight_map {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n} (model : FaceModel T U f)
    {S : Finset (Diag m)} (sub : S⊆U.val) : nextWeight T (S.map f)=nextWeight U S := by
  unfold nextWeight
  rw [BooleanDiff.diff_map]
  apply BooleanDiff.congr_on;intro A a
  rw [nextCount,card_map,model.residual_eq (a.trans sub)];rfl

theorem quintic_map {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n} (model : FaceModel T U f)
    {S : Finset (Diag m)} (sub : S⊆U.val) : quintic T (S.map f)=quintic U S := by
  rw [quintic,quintic,minWeight_map model sub,mixed,mixed,powersetCard_map,sum_map]
  congr 1;apply sum_congr rfl;intro P hp
  have p:=(mem_powersetCard.mp hp).1
  change minWeight T (P.map f)*minWeight T (S.map f \ P.map f)=_
  rw [←Finset.map_sdiff,minWeight_map model (p.trans sub),minWeight_map model (sdiff_subset.trans sub)]

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.heptagon_delay
#print axioms PolygonShell.Fifth.quintic_map
