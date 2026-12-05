import FiveBase

namespace RectangularCircumradii

def FiveGood (x : Fin 5 → ℝ) : Prop :=
  [F (x 0) (x 1) (x 2), F (x 0) (x 1) (x 3), F (x 0) (x 1) (x 4), F (x 0) (x 2) (x 3), F (x 0) (x 2) (x 4), F (x 0) (x 3) (x 4), F (x 1) (x 2) (x 3), F (x 1) (x 2) (x 4), F (x 1) (x 3) (x 4), F (x 2) (x 3) (x 4)].Nodup

theorem five_collision (x : Fin 5 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x)
    (hb : ¬ FiveGood x) :
    F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 3) ∨
    F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) := by
  by_contra! hnone
  rcases hnone with ⟨hn0,hn1,hn2,hn3,hn4⟩
  apply hb
  unfold FiveGood
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  · exact (coordinate (hx 0) (hx 1) (hx 2) le_rfl le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (Or.inr (Or.inr (hord (by decide : (2 : Fin _) < 3))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) le_rfl le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (2 : Fin _) < 4))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (2 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (2 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 2) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (2 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 2)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 2)))).ne
  · exact hn0
  · exact (coordinate (hx 0) (hx 1) (hx 4) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 4) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))).ne
  · exact hn1
  · exact (coordinate (hx 0) (hx 1) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 1) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 2)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 3) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (0 : Fin _) < 2)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))).ne
  · exact hn2
  · exact (coordinate (hx 0) (hx 2) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 2) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 2)))).ne
  · exact hn3
  · exact hn4
  · exact (coordinate (hx 0) (hx 3) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))).ne
  · exact (coordinate (hx 0) (hx 3) (hx 4) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 2)))).ne
  · exact (coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))).ne
  · exact (coordinate (hx 1) (hx 2) (hx 3) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))).ne
  · exact (coordinate (hx 1) (hx 2) (hx 3) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))).ne
  · exact (coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))).ne
  · exact (coordinate (hx 1) (hx 2) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))).ne
  · exact (coordinate (hx 1) (hx 3) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))).ne
  · simp

end RectangularCircumradii
