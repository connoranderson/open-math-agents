import OrderedFlips
import TwoDeleted
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

private theorem walk_three {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (len : p.length=3) : ∃w x,G.Adj u w ∧ G.Adj w x ∧ G.Adj x v := by
  cases p with
  | nil => simp at len
  | cons aa p =>
    cases p with
    | nil => simp at len
    | cons ab p =>
      cases p with
      | nil => simp at len
      | cons ac p =>
        cases p with
        | nil => exact ⟨_,_,aa,ab,ac⟩
        | cons ad p =>
          simp only [SimpleGraph.Walk.length_cons] at len
          omega

theorem threeOrders_mem {n : ℕ} (hn : 2≤n) {T U : Tri n} {a b c : Diag n}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (del : T.val \ U.val={a,b,c})
    (reach : (assoc n).Reachable T U) (dist3 : (assoc n).dist T U=3) :
    U∈threeOrders T a b c := by
  classical
  obtain ⟨path,len⟩:=reach.exists_walk_length_eq_dist
  obtain ⟨W,Q,hW,hQ,hU⟩:=walk_three path (len.trans dist3)
  obtain ⟨x,_,rfl⟩:=adj_move hn hW
  obtain ⟨y,_,rfl⟩:=adj_move hn hQ
  obtain ⟨z,_,rfl⟩:=adj_move hn hU
  have missed (e) (he : e∈({a,b,c} : Finset _)) : e=x ∨ e=y ∨ e=z := by
    have t:=mem_sdiff.mp (del.symm ▸ he)
    by_contra! m
    exact t.2 (move_keep (move_keep (move_keep t.1 m.1) m.2.1) m.2.2)
  have ma := missed a (by simp)
  have mb := missed b (by simp)
  have mc := missed c (by simp)
  simp only [threeOrders,mem_insert,mem_singleton,move3]
  grind

#print axioms threeOrders_mem
end AssocFar
