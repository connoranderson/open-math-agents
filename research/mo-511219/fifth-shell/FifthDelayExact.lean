import FifthFour
import FifthSplit
import FourthQuarticLower

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Fifth
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
open HeptagonChart in
theorem heptagon_delay_exact (U : Tri 7) :
    nextWeight U U.val+quarticCorrection U U.val=
      (if h U U.val=3 then 5 else 0)+(if h U U.val=4 then 1 else 0) := by
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 U
  rw [nextWeight_four (by decide) _ _ (Subset.rfl) (AssocEnum.size_tri (by decide) _)]
  let S:=chart.face (chart.center i)
  change (residual _ S 5:ℤ)-(∑A∈(chart.row i).powersetCard 3,(residual (chart.vertex i) A 4:ℤ))+
    ((residual _ S 4:ℤ)-1-h (chart.vertex i) S-matching (chart.vertex i) S-totalCorrection (chart.vertex i) (chart.row i))=_
  rw [chart.all_triples,sum_image (fun a _ b _ eq=>chart.inj eq)]
  dsimp only [S]
  change _=(if h (chart.vertex i) (chart.face (chart.center i))=3 then 5 else 0)+
    (if h (chart.vertex i) (chart.face (chart.center i))=4 then 1 else 0)
  rw [chart.h_eq (by decide),chart.matching_eq (by decide),chart.correction_eq (by decide)]
  simp_rw [chart.residual_eq]
  exact (by decide : ∀i:Fin 42,(chart.count i (chart.center i) 5:ℤ)-(∑u∈chart.triples i,(chart.count i u 4:ℤ))+
    ((chart.count i (chart.center i) 4:ℤ)-1-chart.edgeCount i (chart.center i)-chart.matchingCount i (chart.center i)-chart.correctionSum i)=
    (if chart.edgeCount i (chart.center i)=3 then 5 else 0)+(if chart.edgeCount i (chart.center i)=4 then 1 else 0)) i

theorem delay_exact {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (size : S.card=4) :
    nextWeight T S+quarticCorrection T S=
      (if linked T S ∧ h T S=3 then 5 else 0)+(if linked T S ∧ h T S=4 then 1 else 0) := by
  classical
  rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,labels,model⟩|cut
  · obtain rfl : m=7 := by omega
    have connected : linked T S:=labels ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by decide) U)
    simp only [connected,true_and]
    simp only [←labels,nextWeight_map model (Subset.rfl),model.h_eq (Subset.rfl)]
    have base:=heptagon_delay_exact U
    unfold quarticCorrection at base ⊢
    rw [model.residual_eq (Subset.rfl),model.h_eq (Subset.rfl),model.matching_eq (Subset.rfl),model.totalCorrection_eq (Subset.rfl)]
    exact base
  · rw [nextWeight_split hn T S sub size cut,correction_disconnected_split hn T S sub size cut]
    obtain ⟨L,R,rfl,dis,l,r,prod⟩:=cut
    have ind : Independent T L R:=⟨dis,prod⟩
    have off : ¬linked T (L∪R) := by
      intro on
      obtain ⟨x,hx,y,hy,hit⟩:=on.2 L R rfl dis l r
      exact ind.clear hn (subset_union_left.trans sub) (subset_union_right.trans sub) hx hy hit
    simp [off]

theorem sum_delay_exact {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑S∈T.val.powersetCard 4,nextWeight T S)+totalZ T=5*(fourPaths T:ℤ)+connectedClass T 4 4 := by
  classical
  unfold totalZ
  rw [←sum_add_distrib]
  calc
    _ = ∑S∈T.val.powersetCard 4,((if linked T S ∧ h T S=3 then (5:ℤ) else 0)+
        (if linked T S ∧ h T S=4 then 1 else 0)) := by
      apply sum_congr rfl;intro S hs
      obtain ⟨s,sz⟩:=mem_powersetCard.mp hs
      exact delay_exact hn T S s sz
    _ = _ := by rw [sum_add_distrib,←sum_filter,←sum_filter];simp [fourPaths,connectedClass,mul_comm]
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.sum_delay_exact
