import SevenDefs

namespace RectangularCircumradii

set_option linter.unusedSimpArgs false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint1 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 61 → ¬ Collides x 31 → ¬ Collides x 13 → ¬ Collides x 4 → ¬ Collides x 1 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint2 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 64 → ¬ Collides x 34 → ¬ Collides x 16 → ¬ Collides x 7 → ¬ Collides x 2 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 3, 5]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint3 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 67 → ¬ Collides x 37 → ¬ Collides x 19 → ¬ Collides x 10 → ¬ Collides x 3 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 3, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint4 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 70 → ¬ Collides x 40 → ¬ Collides x 22 → ¬ Collides x 8 → ¬ Collides x 5 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 4, 5]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint5 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 73 → ¬ Collides x 43 → ¬ Collides x 25 → ¬ Collides x 11 → ¬ Collides x 6 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 4, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint6 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 76 → ¬ Collides x 46 → ¬ Collides x 28 → ¬ Collides x 12 → ¬ Collides x 9 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 2, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint7 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 79 → ¬ Collides x 49 → ¬ Collides x 23 → ¬ Collides x 17 → ¬ Collides x 14 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 3, 4, 5]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint8 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 82 → ¬ Collides x 52 → ¬ Collides x 26 → ¬ Collides x 20 → ¬ Collides x 15 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 3, 4, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint9 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 85 → ¬ Collides x 55 → ¬ Collides x 29 → ¬ Collides x 21 → ¬ Collides x 18 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 3, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint10 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 88 → ¬ Collides x 58 → ¬ Collides x 30 → ¬ Collides x 27 → ¬ Collides x 24 → False := by
  let v : Fin 5 → Fin 7 := ![0, 1, 4, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint11 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 91 → ¬ Collides x 50 → ¬ Collides x 41 → ¬ Collides x 35 → ¬ Collides x 32 → False := by
  let v : Fin 5 → Fin 7 := ![0, 2, 3, 4, 5]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint12 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 94 → ¬ Collides x 53 → ¬ Collides x 44 → ¬ Collides x 38 → ¬ Collides x 33 → False := by
  let v : Fin 5 → Fin 7 := ![0, 2, 3, 4, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint13 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 97 → ¬ Collides x 56 → ¬ Collides x 47 → ¬ Collides x 39 → ¬ Collides x 36 → False := by
  let v : Fin 5 → Fin 7 := ![0, 2, 3, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint14 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 100 → ¬ Collides x 59 → ¬ Collides x 48 → ¬ Collides x 45 → ¬ Collides x 42 → False := by
  let v : Fin 5 → Fin 7 := ![0, 2, 4, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint15 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 103 → ¬ Collides x 60 → ¬ Collides x 57 → ¬ Collides x 54 → ¬ Collides x 51 → False := by
  let v : Fin 5 → Fin 7 := ![0, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint16 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 92 → ¬ Collides x 80 → ¬ Collides x 71 → ¬ Collides x 65 → ¬ Collides x 62 → False := by
  let v : Fin 5 → Fin 7 := ![1, 2, 3, 4, 5]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint17 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 95 → ¬ Collides x 83 → ¬ Collides x 74 → ¬ Collides x 68 → ¬ Collides x 63 → False := by
  let v : Fin 5 → Fin 7 := ![1, 2, 3, 4, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint18 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 98 → ¬ Collides x 86 → ¬ Collides x 77 → ¬ Collides x 69 → ¬ Collides x 66 → False := by
  let v : Fin 5 → Fin 7 := ![1, 2, 3, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint19 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 101 → ¬ Collides x 89 → ¬ Collides x 78 → ¬ Collides x 75 → ¬ Collides x 72 → False := by
  let v : Fin 5 → Fin 7 := ![1, 2, 4, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint20 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 104 → ¬ Collides x 90 → ¬ Collides x 87 → ¬ Collides x 84 → ¬ Collides x 81 → False := by
  let v : Fin 5 → Fin 7 := ![1, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint21 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) (hbad : ¬ SevenGood x) :
    ¬ Collides x 105 → ¬ Collides x 102 → ¬ Collides x 99 → ¬ Collides x 96 → ¬ Collides x 93 → False := by
  let v : Fin 5 → Fin 7 := ![2, 3, 4, 5, 6]
  have hv : StrictMono v := by decide
  intro n₀ n₁ n₂ n₃ n₄
  rcases bad_subfive x hx hord hbad v hv with h | h | h | h | h
  · exact n₀ h
  · exact n₁ h
  · exact n₂ h
  · exact n₃ h
  · exact n₄ h

theorem constraint22 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 2 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 5) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint23 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 3 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint24 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 2 → Collides x 3 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 5) at h₁
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at h₂
  apply (hord.injective.ne (by decide : (5 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint25 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 4 → Collides x 5 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint26 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 4 → Collides x 6 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 6) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint27 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 5 → Collides x 6 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 6) at h₂
  apply (hord.injective.ne (by decide : (5 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint31 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 11 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint32 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 12 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint33 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 12 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint34 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 13 → Collides x 14 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint35 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 13 → Collides x 15 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint36 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 14 → Collides x 15 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (5 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint37 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 16 → Collides x 17 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint38 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 16 → Collides x 18 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint39 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 17 → Collides x 18 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint40 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 19 → Collides x 20 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint41 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 19 → Collides x 21 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint42 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 20 → Collides x 21 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint43 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 22 → Collides x 23 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint44 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 22 → Collides x 24 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint45 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 23 → Collides x 24 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint46 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 25 → Collides x 26 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint47 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 25 → Collides x 27 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint49 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 28 → Collides x 29 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at h₁
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint50 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 28 → Collides x 30 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint51 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 29 → Collides x 30 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint55 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 34 → Collides x 35 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint56 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 34 → Collides x 36 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint57 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 35 → Collides x 36 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint58 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 37 → Collides x 38 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint59 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 37 → Collides x 39 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint60 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 38 → Collides x 39 → False := by
  intro h₁ h₂
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint63 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 41 → Collides x 42 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint64 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 43 → Collides x 44 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint65 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 43 → Collides x 45 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint66 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 44 → Collides x 45 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint68 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 46 → Collides x 48 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint69 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 47 → Collides x 48 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint73 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 52 → Collides x 53 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at h₁
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint74 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 52 → Collides x 54 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint75 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 53 → Collides x 54 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at h₁
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint77 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 55 → Collides x 57 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint78 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 56 → Collides x 57 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at h₁
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint79 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 58 → Collides x 59 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at h₁
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

end RectangularCircumradii
