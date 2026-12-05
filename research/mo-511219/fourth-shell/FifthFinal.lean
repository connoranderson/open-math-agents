import FifthSumRank
import FifthConnected
import FifthMixed
import FifthShellPartition
import FourthShellApplication

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts
namespace PolygonShell.Fifth

theorem shell_five_actual {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 5≤T.val.card) :
    (s n T 5:ℤ)≤upperFive T-28*(fourPaths T:ℤ)+14*connectedClass T 5 4 := by
  rw [fifth_partition hn T,fifth_delayed hn T (by omega),rank_five hn T hd]
  have x:=sum_mixed hn T
  have y:=sum_quintic_classes hn T
  have z:=sum_next hn T
  have b : (connectedClass T 5 6:ℤ)≤tripleClass T 3 := by exact_mod_cast double_forks_le hn T
  unfold upperFive AssocFourth.Small.fifth
  linarith only [x,y,z,b]

theorem shell_five_upper {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 5≤T.val.card) :
    (s n T 5:ℤ)≤upperFive T := by
  rw [fifth_partition hn T,fifth_delayed hn T (by omega),rank_five hn T hd]
  have x:=sum_mixed hn T
  have y:=sum_quintic hn T
  have z:=sum_next hn T
  unfold upperFive AssocFourth.Small.fifth
  linarith only [x,y,z]

theorem all_roots_fourth_large {n : ℕ} (hn : 17≤n) (T : Tri n) :
    s n T 3*s n T 5<s n T 4^2 := by
  have d:=AssocEnum.size_tri (by omega : 2≤n) T
  exact fourth_strict_of_five hn T (shell_five_upper (by omega) T (by omega))

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.shell_five_upper
#print axioms PolygonShell.Fifth.all_roots_fourth_large
