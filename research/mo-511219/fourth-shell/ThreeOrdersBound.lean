import OrderedFlips
import ThirdIsolated

open Finset OMA.S_mo_511219 AssocCuts
namespace AssocFar

theorem isolated_orders_of_local {n : ℕ} {T : Tri n} {a b c : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (hc : c∈T.val)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (aclear : ¬Crosses (replacement T a) (replacement T c))
    (bclear : ¬Crosses (replacement T b) (replacement T c))
    (afterA : ¬Crosses (replacement (move T a) b) (replacement (move T a) c))
    (afterB : ¬Crosses (replacement (move T b) a) (replacement (move T b) c)) :
    (threeOrders T a b c).card ≤ 2 := by
  classical
  exact six_orders_isolated move T a b c (move_comm ha hc ac aclear) (move_comm hb hc bc bclear)
    (move_comm (move_keep hb ab.symm) (move_keep hc ac.symm) bc afterA)
    (move_comm (move_keep ha ab) (move_keep hc bc.symm) ac afterB)

end AssocFar
#print axioms AssocFar.isolated_orders_of_local
