import EveryContraction
import CutRetraction

open Classical OMA.S_mo_511219 AssocContraction
namespace AssocCuts.Cut
variable {n : ℕ} (C : Cut n)

/-- Exact ambient flip distance across every polygon chord. -/
theorem edist_cut (A A' : Tri C.iSize) (B B' : Tri C.oSize) :
    (assoc n).edist (C.frame.equiv (A,B)).1 (C.frame.equiv (A',B')).1 =
      (assoc C.iSize).edist A A' + (assoc C.oSize).edist B B' := by
  have hn : 0 < n := by have := C.l.isLt;omega
  have hi : 0 < C.iSize := by simp [iSize]
  have ho : 0 < C.oSize := by have := C.r.isLt;dsimp only [oSize,gap];omega
  let P (U : Tri n) : Tri C.iSize:=⟨_,surjective_project_valid hn hi C.inProj (fun x=>⟨_,C.inProj_inside x⟩) U⟩
  let Q (U : Tri n) : Tri C.oSize:=⟨_,surjective_project_valid hn ho C.outProj (fun x=>⟨_,C.outProj_outside x⟩) U⟩
  exact C.metric_of_projections P Q (fun _=>rfl) (fun _=>rfl) A A' B B'

theorem dist_cut (A A' : Tri C.iSize) (B B' : Tri C.oSize)
    (ra : (assoc C.iSize).Reachable A A') (rb : (assoc C.oSize).Reachable B B') :
    (assoc n).dist (C.frame.equiv (A,B)).1 (C.frame.equiv (A',B')).1 =
      (assoc C.iSize).dist A A' + (assoc C.oSize).dist B B' := by
  have all:=C.edist_cut A A' B B'
  rw [←ra.coe_dist_eq_edist,←rb.coe_dist_eq_edist,←Nat.cast_add] at all
  exact congrArg ENat.toNat all

end AssocCuts.Cut
#print axioms AssocCuts.Cut.edist_cut
#print axioms AssocCuts.Cut.dist_cut
