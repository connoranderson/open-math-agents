import FourthEquality
import FirstThreeShells
import SmallPolygonShells
import AllShells8
import AllShells9
import AllShells10

open Finset OMA.S_mo_511219
namespace PolygonShell

private theorem small_occupied {n k : ℕ} (hn : 3≤n) (hi : n≤5) (T : Tri n)
    (lo : 1≤k) (pos : 0<s n T k) : k≤2 ∧ k+3≤n := by
  have h2 : 2≤n := by omega
  obtain ⟨_,s1,b2⟩:=AssocMarked.first_shell_counts h2 T
  have rank:=AssocEnum.size_tri h2 T
  have b3:=AssocFar.third_shell_bound h2 T
  rw [powersetCard_eq_empty.mpr (by omega : T.val.card<3)] at b3
  simp only [sum_empty] at b3
  have k2 : k≤2 := by
    by_contra! big
    have := shell_pos_downward T (by omega : 3≤k) pos
    omega
  refine ⟨k2,?_⟩
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · omega
  · by_contra! h
    rw [show n-4=0 by omega,Nat.mul_zero] at b2
    omega

/-- Through the decagon every occupied shell of positive index satisfies
strict log-concavity, for every labelled root. -/
theorem strict_through_ten {n k : ℕ} (hn : 3≤n) (hi : n≤10) (T : Tri n)
    (lo : 1≤k) (pos : 0<s n T k) :
    s n T (k-1)*s n T (k+1)<(s n T k)^2 := by
  rcases (show n≤5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with h|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨bound,rank⟩ := small_occupied hn h T lo pos
    exact ((first_three hn T lo (by omega)).2).mpr rank
  · exact Hexagon.strict_shell T k lo pos
  · exact Heptagon.strict_shell T k lo pos
  · exact Octagon.strict_at_occupied T k lo pos
  · exact Finite9.strict_at_occupied T k lo pos
  · exact Finite10.strict_at_occupied T k lo pos

/-- Equality occurs exactly at the empty shells. -/
theorem all_shells_through_ten {n k : ℕ} (hn : 3≤n) (hi : n≤10) (T : Tri n) (lo : 1≤k) :
    s n T (k-1)*s n T (k+1)≤(s n T k)^2 ∧
    (s n T (k-1)*s n T (k+1)=(s n T k)^2 ↔ s n T k=0) := by
  by_cases pos : 0<s n T k
  · have h:=strict_through_ten hn hi T lo pos
    exact ⟨h.le,⟨fun eq=>(h.ne eq).elim,fun z=>(Nat.ne_of_gt pos z).elim⟩⟩
  · have z : s n T k=0 := by omega
    have endz : s n T (k+1)=0 := by
      by_contra! ne
      exact pos (shell_pos_downward T (by omega : k≤k+1) (by omega))
    simp [z,endz]

end PolygonShell
#print axioms PolygonShell.all_shells_through_ten
