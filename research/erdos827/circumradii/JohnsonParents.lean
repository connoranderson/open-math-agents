import JohnsonScan
open JohnsonTable
namespace JohnsonNine
private theorem parent_table : ∀ i : Fin 84, ∀ j∈rows[i.val]!.parents,
    j < i.val ∧ ∃ p : Fin 8, p.succ∈tri i ∧ p.castSucc∉tri i ∧
      rows[j]!.tri = insert p.castSucc ((tri i).erase p.succ) := by decide +kernel

def pick (F : Finset (Finset (Fin 9))) (i : ℕ) : Bool :=
  decide (rows[i]!.tri∈F)

theorem pick_legal {F : Finset (Finset (Fin 9))} (hF : downward F) : Scan.legal (pick F) := by
  intro i hi h j hj
  obtain ⟨hji,p,hp,hp',he⟩ := parent_table ⟨i,hi⟩ j hj
  refine ⟨hji,?_⟩
  have hmem : tri ⟨i,hi⟩ ∈ F := of_decide_eq_true h
  exact decide_eq_true (he ▸ hF _ hmem p hp hp')
end JohnsonNine
