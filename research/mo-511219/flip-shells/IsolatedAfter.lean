import ConflictWalls
import OrderedFlips

/-! A diagonal independent of two other flips stays independent after the first one. -/
open OMA.S_mo_511219 AssocCuts
namespace AssocFar

theorem isolated_after {n : ℕ} {T : Tri n} {a b c : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (hc : c∈T.val)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (na : ¬Crosses (replacement T a) (replacement T c))
    (nb : ¬Crosses (replacement T b) (replacement T c)) :
    ¬Crosses (replacement (move T a) b) (replacement (move T a) c) := by
  intro hit
  have wall := (conflict_iff_wall (move_keep hc ac.symm) (move_keep hb ab.symm) bc.symm).mp hit.symm
  rw [replacement_after_independent ha hc ac na] at wall
  exact nb ((conflict_iff_wall hc hb bc.symm).mpr wall).symm

end AssocFar
#print axioms AssocFar.isolated_after
