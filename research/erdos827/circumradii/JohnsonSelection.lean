import JohnsonCompact
import JohnsonClosure


open Finset JohnsonTable
namespace JohnsonNine
set_option maxRecDepth 40000

private theorem table_down : ∀ i : Fin 84, ∀ j∈JohnsonCompact.downList i, JohnsonClosure.below j i := by
  decide +kernel

private theorem table_up : ∀ i : Fin 84, ∀ j∈JohnsonCompact.upList i, JohnsonClosure.below i j := by
  decide +kernel

theorem selection_bound {F : Finset (Finset (Fin 9))} (hd : downward F)
    (hq : 18 ≤ ∑ i : Fin 84, if tri i ∈ F then rows[i.val]!.quads else 0) :
    108*(84-(∑ i : Fin 84, if tri i ∈ F then 1 else 0))+
      29*(2*∑ i : Fin 84, if tri i ∈ F then rows[i.val]!.edges else 0) ≤
      522*(∑ i : Fin 84, if tri i ∈ F then 1 else 0) := by
  classical
  let I := univ.filter (fun i : Fin 84 => tri i ∈ F)
  have hi (i : Fin 84) : i∈I ↔ tri i∈F := by simp [I]
  have hdown : ∀ i∈I, JohnsonCompact.downList i ⊆ I := by
    intro i h j hj
    exact (hi j).mpr (JohnsonClosure.downward_below hd (table_down i j hj) ((hi i).mp h))
  have hup : ∀ i, i∉I → Disjoint I (JohnsonCompact.upList i) := by
    intro i h
    apply disjoint_left.mpr
    intro j hj hp
    exact h ((hi i).mpr (JohnsonClosure.downward_below hd (table_up i j hp) ((hi j).mp hj)))
  have hq' : 18 ≤ ∑ i∈I,JohnsonCompact.quads i := by
    simpa only [I,sum_filter,JohnsonCompact.quads] using hq
  have h := JohnsonCompact.bound I hdown hup hq'
  simpa only [I,card_filter,sum_filter] using h

end JohnsonNine
