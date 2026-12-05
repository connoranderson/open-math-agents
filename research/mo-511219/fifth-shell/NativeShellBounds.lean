import TripleSums
import JointQuartets

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell

noncomputable def totalZ {n : ℕ} (T : Tri n) : ℤ :=
  ∑S∈T.val.powersetCard 4,quarticCorrection T S

theorem sum_quartic_bound {n : ℕ} (hn : 3≤n) (T : Tri n) :
    totalZ T ≤ 5*(fourPaths T:ℤ) := by
  classical
  let good (S : Finset (Diag n)) := linked T S ∧ h T S=3
  calc
    totalZ T ≤ ∑S∈T.val.powersetCard 4,if good S then (5:ℤ) else 0 := by
      apply sum_le_sum
      intro S hs
      exact quartet_upper hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
    _ = _ := by
      rw [←sum_filter]
      simp [fourPaths,good,mul_comm]

theorem four_paths_small {n : ℕ} (T : Tri n) : fourPaths T≤T.val.card.choose 4 := by
  rw [←card_powersetCard (s:=T.val)]
  exact card_le_card (filter_subset ..)

theorem sum_total_correction {n : ℕ} (hn : 3≤n) (T : Tri n) (rank : 3≤T.val.card) :
    (∑S∈T.val.powersetCard 4,totalCorrection T S)=((T.val.card:ℤ)-3)*totalE T := by
  let e (S : Finset (Diag n)) : ℤ:=if 2≤h T S then tripleCorrection T S else 0
  have eq:=sum_subset_weights T.val 4 3 (by decide) e
  change (∑S∈T.val.powersetCard 4,totalCorrection T S)=_ at eq
  have same : (∑S∈T.val.powersetCard 3,e S)=totalE T := by
    apply sum_congr rfl
    intro S hs
    exact (triple_bounds hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2).2.2.2.2
  rw [eq,same]
  simp [Nat.cast_sub rank]

theorem shell_four_exact {n : ℕ} (hn : 3≤n) (T : Tri n) (rank : 3≤T.val.card) :
    (s n T 4:ℤ) = T.val.card.choose 4+((T.val.card-2).choose 2:ℤ)*(conflictPairs T).card+
      (conflictPairs T).card.choose 2+((T.val.card:ℤ)-4)*totalE T+tripleClass T 2-
      3*tripleClass T 3+totalZ T := by
  let G:=T.val.powersetCard 4
  have sumH:=Incidence.edges_over_rank (conflicts_two T) 4 (by decide)
  change (∑S∈G,h T S)=(T.val.card-2).choose 2*(conflictPairs T).card at sumH
  have sumZ:=congrArg (fun z:ℕ=>(z:ℤ)) sumH
  push_cast at sumZ
  have single (S : Finset (Diag n)) : (residual T S 4:ℤ)=
      1+(h T S:ℤ)+(matching T S:ℤ)+totalCorrection T S+quarticCorrection T S := by
    unfold quarticCorrection
    ring
  have suma : (∑S∈G,(residual T S 4:ℤ))=
      G.card+(∑S∈G,(h T S:ℤ))+(∑S∈G,(matching T S:ℤ))+
      (∑S∈G,totalCorrection T S)+∑S∈G,quarticCorrection T S := by
    simp_rw [single]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [shell_four hn T,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,sum_delayed_eq hn]
  change 2*(tripleClass T 2:ℤ)-totalE T+(∑S∈G,(residual T S 4:ℤ))=_
  rw [suma,sumZ]
  change 2*(tripleClass T 2:ℤ)-totalE T+
      (((((T.val.powersetCard 4).card:ℤ)+_)+_)+_+totalZ T)=_
  rw [card_powersetCard,sum_match_eq hn T,sum_total_correction hn T rank]
  ring

theorem shell_four_bound {n : ℕ} (hn : 3≤n) (T : Tri n) (rank : 3≤T.val.card) :
    (s n T 4:ℤ) ≤ T.val.card.choose 4+((T.val.card-2).choose 2:ℤ)*(conflictPairs T).card+
      (conflictPairs T).card.choose 2+((T.val.card:ℤ)-4)*totalE T+tripleClass T 2-
      3*tripleClass T 3+5*fourPaths T := by
  rw [shell_four_exact hn T rank]
  linarith [sum_quartic_bound hn T]

end PolygonShell
#print axioms PolygonShell.shell_four_exact
#print axioms PolygonShell.shell_four_bound
