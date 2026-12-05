import FifthEndpoints
import FifthFinal
import FourthParamCheck
open Classical Finset OMA.S_mo_511219 AssocFar

namespace PolygonShell.Fifth

theorem native_of_safe {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 5≤T.val.card) {f corr : ℕ}
    (fp : fourPaths T≤f) (cp : 4*fourPaths T+14*connectedClass T 5 4≤corr)
    (safe : AssocFourth.Small.safe T.val.card (tripleClass T 3) (tripleClass T 2) f corr=true) :
    s n T 3*s n T 5<s n T 4^2 := by
  have tree:=dual_tree_budget hn T (by omega)
  have l:=totalZ_lower hn T
  have forks:=four_forks_le hn T
  have zero : -6*(tripleClass T 3:ℤ)≤totalZ T:=by omega
  have zcap : totalZ T≤5*(f:ℤ):=(sum_quartic_bound hn T).trans (by omega)
  have five:=shell_five_actual hn T hd
  have cap : 4*(fourPaths T:ℤ)+14*connectedClass T 5 4≤corr:=by exact_mod_cast cp
  have bound : (s n T 5:ℤ)≤AssocFourth.Small.fifth T.val.card (conflictPairs T).card (tripleClass T 3)
      (tripleClass T 2) 0 (totalE T)+corr+((T.val.card:ℤ)-4)*totalZ T := by
    unfold upperFive AssocFourth.Small.fifth at five;unfold AssocFourth.Small.fifth
    linarith only [five,cap]
  have res:=AssocFourth.Small.strict_of_safe T.val.card (conflictPairs T).card (tripleClass T 3)
    (tripleClass T 2) f corr (totalE T) (totalZ T) (s n T 3) (s n T 4) (s n T 5)
    safe tree.pairs (sum_E_lower hn T) (sum_E_bounds hn T).2 zero zcap (by positivity)
    (shell_three_exact hn T (by omega)) (shell_four_exact hn T (by omega)) bound
  exact_mod_cast res

theorem native_medium {n : ℕ} (hn : 3≤n) (T : Tri n) (lo : 11≤T.val.card) (hi : T.val.card≤13) :
    s n T 3*s n T 5<s n T 4^2 := by
  let d:=T.val.card
  let a:=(conflictPairs T).card
  let b:=tripleClass T 3
  let w:=tripleClass T 2
  let f:=fourPaths T
  let p:=connectedClass T 5 4
  have tree:=dual_tree_budget hn T (by omega)
  have eq : a=d-1+b:=tree.pairs
  have ep : p+f+w+a≤d.choose 2:=fifth_endpoint_budget hn T
  have grow : f≤2*w:=tree.extensions
  have chain : b=0 → f≤w:=tree.chain
  have paths : p≤2*f:=five_paths_le hn T
  have pathCap : f≤AssocThird.Small.pathCap d b w := by
    unfold AssocThird.Small.pathCap AssocThird.Small.adjacent
    rw [←eq]
    refine le_min (four_paths_small T) (le_min ?_ (by omega))
    by_cases z : b=0
    · simpa only [if_pos z] using chain z
    · simpa only [if_neg z] using grow
  have cw : w≤d-2+3*b:=tree.paths
  have check:=AssocFourth.Small.safe_medium (d:=d) (b:=b) (w:=w) lo hi tree.stars (by omega)
  apply native_of_safe hn T (by omega) pathCap _ check
  change 4*f+14*p≤AssocFourth.Small.budget d b w
  unfold AssocFourth.Small.budget
  rw [←eq]
  omega

theorem fourth_from_fourteen {n : ℕ} (hn : 14≤n) (T : Tri n) :
    s n T 3*s n T 5<s n T 4^2 := by
  by_cases large : 17≤n
  · exact all_roots_fourth_large large T
  · have d:=AssocEnum.size_tri (by omega : 2≤n) T
    exact native_medium (by omega) T (by omega) (by omega)

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.native_of_safe
#print axioms PolygonShell.Fifth.fourth_from_fourteen
