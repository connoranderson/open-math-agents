import FifthNonleaves

open Finset OMA.S_mo_511219 AssocFar
namespace PolygonShell.Fifth

private def tenTable := (List.range 5).all fun b=>
  (List.range (min (10-2+3*b) ((10:ℕ).choose 2-(10-1+b))+1)).all fun w=>
    if 10≤w+b+2 then AssocFourth.Small.safe 10 b w (AssocThird.Small.pathCap 10 b w) (AssocFourth.Small.budget 10 b w) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem tenRows : tenTable=true := by decide +kernel

theorem native_ten {n : ℕ} (hn : 4≤n) (T : Tri n) (d : T.val.card=10) :
    s n T 3*s n T 5<s n T 4^2 := by
  let a:=(conflictPairs T).card
  let b:=tripleClass T 3
  let w:=tripleClass T 2
  let f:=fourPaths T
  let p:=connectedClass T 5 4
  have h3 : 3≤n:=by omega
  have tree:=dual_tree_budget h3 T (by omega)
  have eq : a=10-1+b:=d ▸ tree.pairs
  have ep : p+f+w+a≤(10:ℕ).choose 2:=d ▸ fifth_endpoint_budget h3 T
  have grow : f≤2*w:=tree.extensions
  have chain : b=0 → f≤w:=tree.chain
  have paths : p≤2*f:=five_paths_le h3 T
  have choose : f≤(10:ℕ).choose 4:=d ▸ four_paths_small T
  have cap : f≤AssocThird.Small.pathCap 10 b w := by
    unfold AssocThird.Small.pathCap AssocThird.Small.adjacent
    rw [←eq]
    apply le_min choose (le_min _ (by omega))
    split <;> omega
  have bw : 2*b≤10-1:=d ▸ tree.stars
  have up : w≤10-2+3*b:=d ▸ tree.paths
  have low : 10≤w+b+2:=d ▸ native_path_lower hn T
  have all:=tenRows
  unfold tenTable at all
  rw [List.all_eq_true] at all
  have row:=all b (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at row
  have yes:=row w (List.mem_range.mpr (by omega))
  rw [if_pos low] at yes
  apply native_of_safe h3 T (by omega) cap
  · change 4*f+14*p≤AssocFourth.Small.budget 10 b w
    unfold AssocFourth.Small.budget
    rw [←eq]
    omega
  · simpa only [d] using yes

theorem fourth_from_thirteen {n : ℕ} (hn : 13≤n) (T : Tri n) :
    s n T 3*s n T 5<s n T 4^2 := by
  by_cases big : 14≤n
  · exact fourth_from_fourteen big T
  · have sz:=AssocEnum.size_tri (by omega : 2≤n) T
    exact native_ten (by omega) T (by omega)
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fourth_from_thirteen
