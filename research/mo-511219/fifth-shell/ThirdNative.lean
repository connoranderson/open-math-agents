import NativeShellBounds
import ThirdShellInteger

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell

theorem small_rank_four_zero {n : ℕ} (hn : 3≤n) (T : Tri n) (small : T.val.card<3) : s n T 4=0 := by
  rw [shell_four hn T,powersetCard_eq_empty.mpr small,powersetCard_eq_empty.mpr (by omega)]
  simp

theorem third_of_large_tree {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 10≤T.val.card)
    (pairs : (conflictPairs T).card=T.val.card-1+tripleClass T 3)
    (stars : 2*tripleClass T 3≤T.val.card-1)
    (paths : tripleClass T 2≤T.val.card-2+3*tripleClass T 3)
    (fours : fourPaths T≤2*tripleClass T 2) : s n T 2*s n T 4<s n T 3^2 := by
  have two := two_shell_exact (by omega : 2≤n) T
  have s₂ : (s n T 2:ℤ)=T.val.card.choose 2+((conflictPairs T).card:ℤ) := by exact_mod_cast two
  have F : (fourPaths T:ℤ)≤2*(tripleClass T 2:ℤ) := by exact_mod_cast fours
  have ez:=sum_E_bounds hn T
  have eW:=sum_E_lower hn T
  have four:=shell_four_bound hn T (by omega)
  have std : (s n T 4:ℤ) ≤ T.val.card.choose 4+((T.val.card-2).choose 2:ℤ)*(conflictPairs T).card+
      (conflictPairs T).card.choose 2+((T.val.card:ℤ)-3)*totalE T+10*tripleClass T 2-2*tripleClass T 3 := by
    nlinarith
  have out:=AssocThird.integer_bounds T.val.card (conflictPairs T).card (tripleClass T 3) (tripleClass T 2)
    (totalE T) (s n T 2) (s n T 3) (s n T 4) hd pairs stars paths ez.1 ez.2 s₂ (shell_three_exact hn T (by omega)) std
  exact_mod_cast out

end PolygonShell
#print axioms PolygonShell.third_of_large_tree
