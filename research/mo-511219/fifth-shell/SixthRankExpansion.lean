import FifthExactAssembly

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Sixth
open PolygonShell.Fifth

theorem small_support_six {n} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (small : S.card≤4) : residual T S 6=0 := by
  obtain ⟨_,_,eq⟩:=RankFour.tables hn T S sub small
  rw [eq,if_neg (by omega),if_neg (by omega),add_zero]

theorem sixth_partition {n} (hn : 3≤n) (T : Tri n) :
    (s n T 6:ℤ)=(∑S∈T.val.powersetCard 5,nextCount T S)+
      ∑S∈T.val.powersetCard 6,(minimum T S:ℤ) := by
  have low (r : ℕ) (hr : r≤4) : ∑S∈T.val.powersetCard r,residual T S 6=0 := by
    apply sum_eq_zero;intro S hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    exact small_support_six hn T S sub (by omega)
  rw [shell_by_rank (by omega) T 6]
  simp only [sum_range_succ,sum_range_zero,low 0 (by decide),low 1 (by decide),low 2 (by decide),
    low 3 (by decide),low 4 (by decide),zero_add,Nat.cast_add,Nat.cast_sum]
  congr 1
  · apply sum_congr rfl;intro S hs
    rw [nextCount,(mem_powersetCard.mp hs).2]
  · apply sum_congr rfl;intro S hs
    rw [minimum,(mem_powersetCard.mp hs).2]

theorem sixth_expansion {n} (hn : 3≤n) (T : Tri n) :
    (s n T 6:ℤ)=
      (∑j∈range 6,((T.val.card-j).choose (5-j):ℤ)*∑A∈T.val.powersetCard j,nextWeight T A)+
       ∑j∈range 7,((T.val.card-j).choose (6-j):ℤ)*∑A∈T.val.powersetCard j,minWeight T A := by
  rw [sixth_partition hn T,rank_transform (nextCount T) T.val 5,
    rank_transform (fun A=>(minimum T A:ℤ)) T.val 6]
  rfl

end PolygonShell.Sixth
#print axioms PolygonShell.Sixth.sixth_expansion
