import FifthFinal
import FifthDelayExact

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts
namespace PolygonShell.Fifth

/-- Exact distance-five sphere, expressed by the ranks of the deleted diagonal sets and
the two rank-five correction terms. -/
theorem shell_five_exact {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 5≤T.val.card) :
    (s n T 5:ℤ)=
      T.val.card.choose 5+((T.val.card-2).choose 3:ℤ)*(conflictPairs T).card+
      ((T.val.card-3).choose 2:ℤ)*totalE T+
      ((T.val.card:ℤ)-4)*((conflictPairs T).card.choose 2-(tripleClass T 2:ℤ)-3*tripleClass T 3)+
      ((T.val.card:ℤ)-3)*(2*(tripleClass T 2:ℤ)-totalE T)+((T.val.card:ℤ)-5)*totalZ T+
      5*fourPaths T+connectedClass T 4 4+
      (∑S∈T.val.powersetCard 5,mixed T S)+(∑S∈T.val.powersetCard 5,quintic T S) := by
  rw [fifth_partition hn T,fifth_delayed hn T (by omega),rank_five hn T hd]
  linarith only [sum_delay_exact hn T]

theorem shell_five_refined {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 5≤T.val.card) :
    (s n T 5:ℤ)≤
      T.val.card.choose 5+((T.val.card-2).choose 3:ℤ)*(conflictPairs T).card+
      ((T.val.card-3).choose 2:ℤ)*totalE T+
      ((T.val.card:ℤ)-4)*((conflictPairs T).card.choose 2-(tripleClass T 2:ℤ)-3*tripleClass T 3)+
      ((T.val.card:ℤ)-3)*(2*(tripleClass T 2:ℤ)-totalE T)+((T.val.card:ℤ)-5)*totalZ T+
      5*fourPaths T+connectedClass T 4 4+
      (((conflictPairs T).card:ℤ)-2)*totalE T+7*tripleClass T 3+
      14*connectedClass T 5 4+2*connectedClass T 5 6 := by
  rw [shell_five_exact hn T hd]
  linarith only [sum_mixed hn T,sum_quintic_classes hn T]

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.shell_five_exact
#print axioms PolygonShell.Fifth.shell_five_refined
