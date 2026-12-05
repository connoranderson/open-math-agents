import ConflictPairs
import Conflict
import TripleLocal
import IsolatedAfter
import ThreeOrdersBound

open Classical Finset OMA.S_mo_511219 AssocCuts AssocMarked
namespace AssocFar

theorem threeOrders_isolated {n : ℕ} {T : Tri n} {a b c : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (hc : c∈T.val)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ca : ¬Crosses (replacement T a) (replacement T c))
    (cb : ¬Crosses (replacement T b) (replacement T c)) :
    (threeOrders T a b c).card ≤ 2 :=
  isolated_orders_of_local ha hb hc ab ac bc ca cb
    (isolated_after ha hb hc ab ac bc ca cb)
    (isolated_after hb ha hc ab.symm bc ac cb ca)

theorem orders_six {n : ℕ} (T : Tri n) (a b c : Diag n) : (threeOrders T a b c).card ≤ 6 := by
  classical
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ card_le_four)))

theorem threeOrders_one_clear {n : ℕ} {T : Tri n} {a b c : Diag n} (ha : a∈T.val)
    (hb : b∈T.val) (ab : a≠b) (clear : ¬Crosses (replacement T a) (replacement T b)) :
    (threeOrders T a b c).card ≤ 5 := by
  classical
  let p:=move3 T a b c
  let q:=move3 T a c b
  let r:=move3 T b c a
  let u:=move3 T c a b
  let v:=move3 T c b a
  have eq : move3 T b a c=p := congrArg (move · c) (move_comm ha hb ab clear).symm
  have sub : threeOrders T a b c ⊆ {p,q,r,u,v} := by
    intro x hx
    simp only [threeOrders,eq,mem_insert,mem_singleton] at hx
    simp only [mem_insert,mem_singleton]
    change x=p ∨ x=q ∨ x=p ∨ x=r ∨ x=u ∨ x=v at hx
    tauto
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_four))

theorem threeOrders_clean {n : ℕ} {T : Tri n} {a b c : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (hc : c∈T.val)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (cab : ¬Crosses (replacement T a) (replacement T b))
    (cac : ¬Crosses (replacement T a) (replacement T c))
    (cbc : ¬Crosses (replacement T b) (replacement T c)) :
    (threeOrders T a b c).card ≤ 1 := by
  classical
  have first := move_comm ha hb ab cab
  have left := move_comm ha hc ac cac
  have right := move_comm hb hc bc cbc
  have afterA := move_comm (move_keep hb ab.symm) (move_keep hc ac.symm) bc (isolated_after ha hb hc ab ac bc cac cbc)
  have afterB := move_comm (move_keep ha ab) (move_keep hc bc.symm) ac (isolated_after hb ha hc ab.symm bc ac cbc cac)
  unfold threeOrders move3
  rw [←left,←right,←afterA,←afterB,←first]
  simp

private theorem six_rotate {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a,b,c,d,e,f}:Finset α)={d,c,f,e,a,b} := by
  ext x
  simp only [mem_insert,mem_singleton]
  apply Iff.of_eq
  ac_rfl

private theorem six_swap {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a,b,c,d,e,f}:Finset α)={c,d,a,b,f,e} := by
  ext x
  simp only [mem_insert,mem_singleton]
  apply Iff.of_eq
  ac_rfl

theorem threeOrders_rotate {n : ℕ} (T : Tri n) (a b c : Diag n) :
    threeOrders T a b c=threeOrders T b c a := six_rotate ..

theorem threeOrders_swap {n : ℕ} (T : Tri n) (a b c : Diag n) :
    threeOrders T a b c=threeOrders T b a c := six_swap ..

theorem connected_conflict_edge {n : ℕ} (T : Tri n) (e) (ee : e∈conflictPairs T) :
    ((RankThree.connected T.val (conflictPairs T)).filter (e⊆·)).card ≤ 6 := by
  apply RankThree.connected_edge_local (filter_subset ..) _ e ee
  intro x hx
  apply le_trans _ (conflict_degree T (replacement T) (exclusive T) x hx)
  apply card_le_card
  intro y hy
  obtain ⟨yt,_,edge⟩:=mem_filter.mp hy
  obtain ⟨a,ha,b,hb,cross⟩:=(mem_filter.mp edge).2
  refine mem_filter.mpr ⟨yt,?_⟩
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simp [Crosses] at cross
  · exact cross
  · exact cross.symm
  · simp [Crosses] at cross

end AssocFar
#print axioms AssocFar.threeOrders_isolated
#print axioms AssocFar.connected_conflict_edge
