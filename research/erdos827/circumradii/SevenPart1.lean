import SevenDefs

namespace RectangularCircumradii

set_option linter.unusedSimpArgs false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint82 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 61 → Collides x 62 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 3) at h₁
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint83 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 61 → Collides x 63 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 3) at h₁
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint84 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 62 → Collides x 63 → False := by
  intro h₁ h₂
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 5) at h₁
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (5 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint85 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 64 → Collides x 65 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 3) at h₁
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint86 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 64 → Collides x 66 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 3) at h₁
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint87 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 65 → Collides x 66 → False := by
  intro h₁ h₂
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at h₂
  apply (hord.injective.ne (by decide : (4 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint91 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 70 → Collides x 71 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 4) at h₁
  change F (x 1) (x 3) (x 5) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint92 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 70 → Collides x 72 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint93 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 71 → Collides x 72 → False := by
  intro h₁ h₂
  change F (x 1) (x 3) (x 5) = F (x 2) (x 3) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint94 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 73 → Collides x 74 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at h₁
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint96 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 74 → Collides x 75 → False := by
  intro h₁ h₂
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint97 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 76 → Collides x 77 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at h₁
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint98 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 76 → Collides x 78 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at h₁
  change F (x 1) (x 4) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint99 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 77 → Collides x 78 → False := by
  intro h₁ h₂
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at h₁
  change F (x 1) (x 4) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint102 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 80 → Collides x 81 → False := by
  intro h₁ h₂
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint103 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 82 → Collides x 83 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at h₁
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint104 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 82 → Collides x 84 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint105 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 83 → Collides x 84 → False := by
  intro h₁ h₂
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at h₁
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint106 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 85 → Collides x 86 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at h₁
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint107 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 85 → Collides x 87 → False := by
  intro h₁ h₂
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at h₁
  change F (x 1) (x 4) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint108 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 86 → Collides x 87 → False := by
  intro h₁ h₂
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at h₁
  change F (x 1) (x 4) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (1 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint112 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 91 → Collides x 92 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 5) = F (x 0) (x 3) (x 4) at h₁
  change F (x 1) (x 2) (x 5) = F (x 1) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint113 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 91 → Collides x 93 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 5) = F (x 0) (x 3) (x 4) at h₁
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint114 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 92 → Collides x 93 → False := by
  intro h₁ h₂
  change F (x 1) (x 2) (x 5) = F (x 1) (x 3) (x 4) at h₁
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 6) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 6))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 5)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint115 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 94 → Collides x 95 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at h₁
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint118 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 97 → Collides x 98 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at h₁
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint119 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 97 → Collides x 99 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at h₁
  change F (x 2) (x 4) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint120 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 98 → Collides x 99 → False := by
  intro h₁ h₂
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at h₁
  change F (x 2) (x 4) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 4))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 3)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint121 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 100 → Collides x 101 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at h₁
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint122 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 100 → Collides x 102 → False := by
  intro h₁ h₂
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at h₁
  change F (x 2) (x 3) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint123 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 101 → Collides x 102 → False := by
  intro h₁ h₂
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at h₁
  change F (x 2) (x 3) (x 6) = F (x 3) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 3))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (2 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint124 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 103 → Collides x 104 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at h₁
  change F (x 1) (x 3) (x 6) = F (x 1) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 1))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint125 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 103 → Collides x 105 → False := by
  intro h₁ h₂
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at h₁
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (0 : Fin 7) ≠ 2))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 0)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint126 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 104 → Collides x 105 → False := by
  intro h₁ h₂
  change F (x 1) (x 3) (x 6) = F (x 1) (x 4) (x 5) at h₁
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at h₂
  apply (hord.injective.ne (by decide : (1 : Fin 7) ≠ 2))
  apply one_anchor (lt_of_lt_of_le zero_lt_one (hx 1)) (lt_of_lt_of_le zero_lt_one (hx 2)) (lt_of_lt_of_le zero_lt_one (hx 3)) (lt_of_lt_of_le zero_lt_one (hx 6)) (lt_of_lt_of_le zero_lt_one (hx 4)) (lt_of_lt_of_le zero_lt_one (hx 5)) (hord.injective.ne (by decide : (3 : Fin 7) ≠ 4)) (hord.injective.ne (by decide : (3 : Fin 7) ≠ 5))
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₁ ⊢; exact h₁
  · simp only [F, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] at h₂ ⊢; exact h₂

theorem constraint127 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 7 → False := by
  intro e1 e7
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 3) at e7
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 3) (x 5) := coordinate (hx 0) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  have h1 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e1, e7, h0, h1]

theorem constraint128 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 10 → False := by
  intro e1 e10
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 6))))
  have h1 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e1, e10, h0, h1]

theorem constraint130 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 2 → Collides x 10 → False := by
  intro e2 e10
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 5) at e2
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  have h1 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 5) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 5))))
  linarith only [e2, e10, h0, h1]

theorem constraint132 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 11 → False := by
  intro e3 e11
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  have h0 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  have h1 : F (x 1) (x 2) (x 4) < F (x 1) (x 2) (x 6) := coordinate (hx 1) (hx 2) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 6))))
  linarith only [e3, e11, h0, h1]

theorem constraint133 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 12 → False := by
  intro e3 e12
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  have h0 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := coordinate (hx 0) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 5)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 5))))
  have h1 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := coordinate (hx 1) (hx 2) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e3, e12, h0, h1]

theorem constraint135 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 6 → Collides x 12 → False := by
  intro e6 e12
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 6) at e6
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inr (Or.inl (hord (by decide : (4 : Fin _) < 5))))
  have h1 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := coordinate (hx 1) (hx 2) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e6, e12, h0, h1]

theorem constraint140 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 8 → Collides x 23 → False := by
  intro e8 e23
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at e23
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := coordinate (hx 0) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e8, e23, h0, h1]

theorem constraint141 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 8 → Collides x 41 → False := by
  intro e8 e41
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := coordinate (hx 0) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e8, e41, h0, h1]

theorem constraint143 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 8 → Collides x 50 → False := by
  intro e8 e50
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 4) (x 5) := coordinate (hx 0) (hx 2) (hx 5) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 4))))
  linarith only [e8, e50, h0, h1]

theorem constraint144 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 9 → Collides x 15 → False := by
  intro e9 e15
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 6) at e9
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at e15
  have h0 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := coordinate (hx 1) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inr (Or.inl (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e9, e15, h0, h1]

theorem constraint145 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 9 → Collides x 33 → False := by
  intro e9 e33
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 6) at e9
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  have h0 : F (x 1) (x 2) (x 6) < F (x 2) (x 3) (x 6) := coordinate (hx 1) (hx 2) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inr (Or.inl (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e9, e33, h0, h1]

theorem constraint146 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 22 → False := by
  intro e10 e22
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 4) at e22
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 5) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e10, e22, h0, h1]

theorem constraint147 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 23 → False := by
  intro e10 e23
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at e23
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e10, e23, h0, h1]

theorem constraint148 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 25 → False := by
  intro e10 e25
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e10, e25, h0, h1]

theorem constraint149 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 28 → False := by
  intro e10 e28
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at e28
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 5) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 5))))
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e10, e28, h0, h1]

theorem constraint150 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 40 → False := by
  intro e10 e40
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 4) at e40
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 1) (hx 5) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))
  linarith only [e10, e40, h0, h1]

theorem constraint152 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 43 → False := by
  intro e10 e43
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 1) (hx 6) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))
  linarith only [e10, e43, h0, h1]

theorem constraint153 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 46 → False := by
  intro e10 e46
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 5) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 5))))
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 1) (hx 6) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))
  linarith only [e10, e46, h0, h1]

theorem constraint154 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 49 → False := by
  intro e10 e49
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 1) (hx 5) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))
  linarith only [e10, e49, h0, h1]

theorem constraint155 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 50 → False := by
  intro e10 e50
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 2) (x 3) < F (x 2) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 3) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 5) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e10, e50, h0, h1]

theorem constraint156 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 52 → False := by
  intro e10 e52
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 1) (hx 6) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))
  linarith only [e10, e52, h0, h1]

theorem constraint157 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 53 → False := by
  intro e10 e53
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  have h0 : F (x 1) (x 2) (x 3) < F (x 2) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 3) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e10, e53, h0, h1]

theorem constraint158 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 55 → False := by
  intro e10 e55
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 3) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 5)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 1) (hx 6) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 3))))
  linarith only [e10, e55, h0, h1]

theorem constraint159 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 10 → Collides x 56 → False := by
  intro e10 e56
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 1) (x 2) (x 3) < F (x 2) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 3) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e10, e56, h0, h1]

theorem constraint162 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 14 → False := by
  intro e11 e14
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e11, e14, h0, h1]

theorem constraint163 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 17 → False := by
  intro e11 e17
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e11, e17, h0, h1]

theorem constraint164 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 23 → False := by
  intro e11 e23
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at e23
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e11, e23, h0, h1]

theorem constraint165 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 26 → False := by
  intro e11 e26
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e11, e26, h0, h1]

theorem constraint166 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 28 → False := by
  intro e11 e28
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at e28
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 2) (x 5) := coordinate (hx 1) (hx 2) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 4))))
  linarith only [e11, e28, h0, h1]

theorem constraint167 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 29 → False := by
  intro e11 e29
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e11, e29, h0, h1]

theorem constraint168 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 11 → Collides x 32 → False := by
  intro e11 e32
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  have h1 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e11, e32, h0, h1]

end RectangularCircumradii
