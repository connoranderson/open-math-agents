import FifthFour
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Fifth

theorem fifth_partition {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (s n T 5:ℤ)=(∑S∈T.val.powersetCard 4,(residual T S 5:ℤ))+
      ∑S∈T.val.powersetCard 5,(minimum T S:ℤ) := by
  have low (r : ℕ) (hr : r≤3) : ∑S∈T.val.powersetCard r,residual T S 5=0 := by
    apply sum_eq_zero;intro S hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    obtain ⟨v,_,eq⟩:=RankFour.tables hn T S sub (by omega)
    rw [eq,if_neg (by omega),if_neg (by omega),add_zero]
  rw [shell_by_rank (by omega) T 5]
  simp only [sum_range_succ,sum_range_zero,low 0 (by decide),low 1 (by decide),low 2 (by decide),
    low 3 (by decide),zero_add,Nat.cast_add,Nat.cast_sum]
  congr 1;apply sum_congr rfl;intro S hs
  rw [minimum,(mem_powersetCard.mp hs).2]

theorem fifth_delayed {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 3≤T.val.card) :
    (∑S∈T.val.powersetCard 4,(residual T S 5:ℤ)) =
    ((T.val.card:ℤ)-3)*(2*(tripleClass T 2:ℤ)-totalE T)+∑S∈T.val.powersetCard 4,nextWeight T S := by
  have expand : (∑S∈T.val.powersetCard 4,(residual T S 5:ℤ))=∑S∈T.val.powersetCard 4,
      ((∑A∈S.powersetCard 3,(residual T A 4:ℤ))+nextWeight T S) := by
    apply sum_congr rfl;intro S hs
    rw [nextWeight_four hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2];ring
  rw [expand,sum_add_distrib,sum_subset_weights T.val 4 3 (by decide),nsmul_eq_mul,sum_delayed_eq hn T]
  simp only [show 4-3=1 by decide,Nat.choose_one_right,Nat.cast_sub hd,Nat.cast_ofNat]
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fifth_partition
#print axioms PolygonShell.Fifth.fifth_delayed
