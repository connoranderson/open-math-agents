import JohnsonParents
open Finset JohnsonTable

namespace JohnsonClosure

/-- Lexicographically indexed increasing coordinate representatives of the table triples. -/
def coords : Array (Fin 9 × Fin 9 × Fin 9) := #[
  (0, 1, 2),
  (0, 1, 3),
  (0, 1, 4),
  (0, 1, 5),
  (0, 1, 6),
  (0, 1, 7),
  (0, 1, 8),
  (0, 2, 3),
  (0, 2, 4),
  (0, 2, 5),
  (0, 2, 6),
  (0, 2, 7),
  (0, 2, 8),
  (0, 3, 4),
  (0, 3, 5),
  (0, 3, 6),
  (0, 3, 7),
  (0, 3, 8),
  (0, 4, 5),
  (0, 4, 6),
  (0, 4, 7),
  (0, 4, 8),
  (0, 5, 6),
  (0, 5, 7),
  (0, 5, 8),
  (0, 6, 7),
  (0, 6, 8),
  (0, 7, 8),
  (1, 2, 3),
  (1, 2, 4),
  (1, 2, 5),
  (1, 2, 6),
  (1, 2, 7),
  (1, 2, 8),
  (1, 3, 4),
  (1, 3, 5),
  (1, 3, 6),
  (1, 3, 7),
  (1, 3, 8),
  (1, 4, 5),
  (1, 4, 6),
  (1, 4, 7),
  (1, 4, 8),
  (1, 5, 6),
  (1, 5, 7),
  (1, 5, 8),
  (1, 6, 7),
  (1, 6, 8),
  (1, 7, 8),
  (2, 3, 4),
  (2, 3, 5),
  (2, 3, 6),
  (2, 3, 7),
  (2, 3, 8),
  (2, 4, 5),
  (2, 4, 6),
  (2, 4, 7),
  (2, 4, 8),
  (2, 5, 6),
  (2, 5, 7),
  (2, 5, 8),
  (2, 6, 7),
  (2, 6, 8),
  (2, 7, 8),
  (3, 4, 5),
  (3, 4, 6),
  (3, 4, 7),
  (3, 4, 8),
  (3, 5, 6),
  (3, 5, 7),
  (3, 5, 8),
  (3, 6, 7),
  (3, 6, 8),
  (3, 7, 8),
  (4, 5, 6),
  (4, 5, 7),
  (4, 5, 8),
  (4, 6, 7),
  (4, 6, 8),
  (4, 7, 8),
  (5, 6, 7),
  (5, 6, 8),
  (5, 7, 8),
  (6, 7, 8)]

def below (i j : Fin 84) : Prop :=
  let a := coords[i.val]!
  let b := coords[j.val]!
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

instance (i j : Fin 84) : Decidable (below i j) := by unfold below; infer_instance

theorem coords_tri (i : Fin 84) :
    let a := coords[i.val]!
    a.1 < a.2.1 ∧ a.2.1 < a.2.2 ∧ tri i = {a.1,a.2.1,a.2.2} := by
  fin_cases i <;> decide +kernel

private theorem path_step : ∀ j i : Fin 84, below i j → i ≠ j →
    ∃ k ∈ rows[j.val]!.parents, ∃ hk : k < j.val,
      below i (⟨k, Nat.lt_trans hk j.isLt⟩ : Fin 84) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 20000000 in
  decide +kernel

theorem below_of_parents {b : ℕ → Bool} (hb : JohnsonNine.Scan.legal b)
    {i j : Fin 84} (h : below i j) (hj : b j.val=true) : b i.val=true := by
  by_cases he : i=j
  · exact he ▸ hj
  · obtain ⟨k,hk,hlt,hi⟩ := path_step j i h he
    exact below_of_parents hb hi (hb j.val j.isLt hj k hk).2
termination_by j.val
decreasing_by exact hlt

theorem downward_below {F : Finset (Finset (Fin 9))} (hF : JohnsonNine.downward F)
    {i j : Fin 84} (h : below i j) (hj : tri j ∈ F) : tri i ∈ F :=
  of_decide_eq_true (below_of_parents (JohnsonNine.pick_legal hF) h (decide_eq_true hj))

end JohnsonClosure
