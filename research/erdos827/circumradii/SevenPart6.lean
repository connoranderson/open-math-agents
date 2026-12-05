import SevenDefs

namespace RectangularCircumradii

set_option linter.unusedSimpArgs false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint497 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 85 → Collides x 88 → False := by
  intro e85 e88
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := coordinate (hx 0) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e85, e88, h0]

theorem constraint498 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 48 → Collides x 57 → False := by
  intro e48 e57
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := coordinate (hx 2) (hx 4) (hx 5) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl le_rfl (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e48, e57, h0]

theorem constraint499 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 45 → Collides x 54 → False := by
  intro e45 e54
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  have h0 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := coordinate (hx 2) (hx 4) (hx 5) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl le_rfl (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e45, e54, h0]

theorem constraint501 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 46 → Collides x 67 → False := by
  intro e46 e67
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  have h0 : F (x 0) (x 2) (x 3) < F (x 1) (x 2) (x 5) := coordinate (hx 0) (hx 2) (hx 3) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e46, e67, h0]

theorem constraint502 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 47 → Collides x 77 → False := by
  intro e47 e77
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e77
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e47, e77, h0]

theorem constraint503 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 56 → Collides x 77 → False := by
  intro e56 e77
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e77
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e56, e77, h0]

theorem constraint504 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 26 → Collides x 29 → False := by
  intro e26 e29
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 3) (x 5) := coordinate (hx 1) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e26, e29, h0]

theorem constraint505 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 27 → Collides x 42 → False := by
  intro e27 e42
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 6) := coordinate (hx 1) (hx 4) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e27, e42, h0]

theorem constraint506 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 17 → Collides x 32 → False := by
  intro e17 e32
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := coordinate (hx 1) (hx 3) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e17, e32, h0]

theorem constraint507 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 25 → Collides x 91 → False := by
  intro e1 e25 e91
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 2) (x 5) = F (x 0) (x 3) (x 4) at e91
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := coordinate (hx 0) (hx 2) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e1, e25, e91, h0]

theorem constraint508 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 36 → Collides x 48 → Collides x 105 → False := by
  intro e36 e48 e105
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inr (Or.inl (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e36, e48, e105, h0]

theorem constraint509 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 24 → Collides x 42 → False := by
  intro e24 e42
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 6) at e24
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  have h0 : F (x 1) (x 4) (x 6) < F (x 2) (x 4) (x 6) := coordinate (hx 1) (hx 4) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e24, e42, h0]

theorem constraint510 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 40 → Collides x 43 → False := by
  intro e40 e43
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 4) at e40
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := coordinate (hx 0) (hx 1) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e40, e43, h0]

theorem constraint511 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 85 → Collides x 97 → False := by
  intro e85 e97
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at e97
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := coordinate (hx 0) (hx 1) (hx 6) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))
  linarith only [e85, e97, h0]

theorem constraint512 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 31 → Collides x 34 → False := by
  intro e31 e34
  change F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) at e31
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 3) at e34
  have h0 : F (x 0) (x 1) (x 4) < F (x 0) (x 1) (x 5) := coordinate (hx 0) (hx 1) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e31, e34, h0]

theorem constraint514 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 95 → Collides x 101 → False := by
  intro e95 e101
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 4) (x 5) := coordinate (hx 1) (hx 3) (hx 4) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e95, e101, h0]

theorem constraint515 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 66 → Collides x 81 → False := by
  intro e66 e81
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e81
  have h0 : F (x 2) (x 3) (x 6) < F (x 3) (x 4) (x 6) := coordinate (hx 2) (hx 3) (hx 6) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e66, e81, h0]

theorem constraint516 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 48 → Collides x 63 → Collides x 105 → False := by
  intro e48 e63 e105
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e63
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e48, e63, e105, h0]

theorem constraint517 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 98 → Collides x 101 → False := by
  intro e98 e101
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at e98
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := coordinate (hx 1) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e98, e101, h0]

theorem constraint518 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 48 → Collides x 66 → Collides x 105 → False := by
  intro e48 e66 e105
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e48, e66, e105, h0]

theorem constraint519 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 18 → Collides x 51 → False := by
  intro e18 e51
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  have h0 : F (x 1) (x 3) (x 6) < F (x 3) (x 4) (x 6) := coordinate (hx 1) (hx 3) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 3)))
  linarith only [e18, e51, h0]

theorem constraint520 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 97 → Collides x 100 → False := by
  intro e97 e100
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at e97
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at e100
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := coordinate (hx 0) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e97, e100, h0]

theorem constraint521 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 27 → Collides x 54 → False := by
  intro e27 e54
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  have h0 : F (x 1) (x 4) (x 5) < F (x 3) (x 4) (x 5) := coordinate (hx 1) (hx 4) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 3)))
  linarith only [e27, e54, h0]

theorem constraint522 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 38 → Collides x 57 → False := by
  intro e38 e57
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 2) (x 3) (x 4) < F (x 3) (x 4) (x 5) := coordinate (hx 2) (hx 3) (hx 4) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e38, e57, h0]

theorem constraint523 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 5 → Collides x 38 → Collides x 80 → False := by
  intro e5 e38 e80
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at e5
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e5, e38, e80, h0]

theorem constraint524 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 72 → Collides x 81 → False := by
  intro e72 e81
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e72
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e81
  have h0 : F (x 2) (x 4) (x 6) < F (x 3) (x 4) (x 6) := coordinate (hx 2) (hx 4) (hx 6) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl le_rfl (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e72, e81, h0]

theorem constraint525 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 36 → Collides x 54 → Collides x 105 → False := by
  intro e36 e54 e105
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := coordinate (hx 2) (hx 4) (hx 5) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl le_rfl (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e36, e54, e105, h0]

theorem constraint526 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 44 → Collides x 68 → False := by
  intro e44 e68
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e44, e68, h0]

theorem constraint527 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 39 → Collides x 54 → False := by
  intro e39 e54
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  have h0 : F (x 2) (x 3) (x 5) < F (x 3) (x 4) (x 5) := coordinate (hx 2) (hx 3) (hx 5) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (2 : Fin _) < 3)))
  linarith only [e39, e54, h0]

theorem constraint528 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 63 → Collides x 66 → False := by
  intro e63 e66
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e63
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  have h0 : F (x 1) (x 4) (x 6) < F (x 1) (x 5) (x 6) := coordinate (hx 1) (hx 4) (hx 6) le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inr (Or.inl (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e63, e66, h0]

theorem constraint529 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 44 → Collides x 47 → False := by
  intro e44 e47
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := coordinate (hx 2) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e44, e47, h0]

theorem constraint530 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 95 → Collides x 98 → False := by
  intro e95 e98
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at e98
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 3) (x 5) := coordinate (hx 1) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e95, e98, h0]

theorem constraint531 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 15 → Collides x 33 → False := by
  intro e15 e33
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at e15
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 3) (x 6) := coordinate (hx 1) (hx 3) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e15, e33, h0]

theorem constraint532 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 38 → Collides x 68 → False := by
  intro e38 e68
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e38, e68, h0]

theorem constraint533 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 89 → Collides x 95 → False := by
  intro e89 e95
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 4) (x 5) := coordinate (hx 1) (hx 3) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e89, e95, h0]

theorem constraint534 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 71 → Collides x 74 → False := by
  intro e71 e74
  change F (x 1) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e71
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 3) (x 6) := coordinate (hx 1) (hx 3) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e71, e74, h0]

theorem constraint535 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 87 → Collides x 96 → False := by
  intro e87 e96
  change F (x 1) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e87
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 1) (x 4) (x 6) < F (x 2) (x 5) (x 6) := coordinate (hx 1) (hx 4) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e87, e96, h0]

theorem constraint536 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 66 → Collides x 72 → False := by
  intro e66 e72
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e72
  have h0 : F (x 2) (x 3) (x 6) < F (x 2) (x 4) (x 6) := coordinate (hx 2) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e66, e72, h0]

theorem constraint537 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 94 → Collides x 97 → False := by
  intro e94 e97
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at e97
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 3) (x 5) := coordinate (hx 0) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e94, e97, h0]

theorem constraint538 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 48 → Collides x 75 → False := by
  intro e48 e75
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e48, e75, h0]

theorem constraint539 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 100 → Collides x 103 → False := by
  intro e100 e103
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at e100
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e100, e103, h0]

theorem constraint540 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 45 → Collides x 75 → False := by
  intro e45 e75
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := coordinate (hx 0) (hx 5) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e45, e75, h0]

theorem constraint541 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 60 → Collides x 99 → False := by
  intro e60 e99
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 2) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e99
  have h0 : F (x 0) (x 3) (x 6) < F (x 2) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 2)))
  linarith only [e60, e99, h0]

theorem constraint542 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 14 → Collides x 32 → False := by
  intro e14 e32
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 5) := coordinate (hx 1) (hx 3) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e14, e32, h0]

theorem constraint543 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 86 → Collides x 89 → False := by
  intro e86 e89
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e86
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  have h0 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := coordinate (hx 2) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e86, e89, h0]

theorem constraint544 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 29 → Collides x 38 → Collides x 71 → False := by
  intro e29 e38 e71
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 1) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e71
  have h0 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e29, e38, e71, h0]

theorem constraint545 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 101 → Collides x 103 → False := by
  intro e3 e101 e103
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := coordinate (hx 0) (hx 4) (hx 5) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e3, e101, e103, h0]

theorem constraint546 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 37 → Collides x 82 → False := by
  intro e1 e37 e82
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := coordinate (hx 1) (hx 2) (hx 3) le_rfl le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (Or.inr (Or.inr (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e1, e37, e82, h0]

theorem constraint548 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 27 → Collides x 45 → False := by
  intro e27 e45
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := coordinate (hx 1) (hx 4) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e27, e45, h0]

theorem constraint549 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 51 → Collides x 93 → False := by
  intro e51 e93
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e93
  have h0 : F (x 0) (x 5) (x 6) < F (x 2) (x 5) (x 6) := coordinate (hx 0) (hx 5) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 2)))
  linarith only [e51, e93, h0]

theorem constraint550 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 60 → Collides x 84 → False := by
  intro e60 e84
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e84
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 5) (x 6) := coordinate (hx 0) (hx 3) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (3 : Fin _) ≤ 5)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e60, e84, h0]

theorem constraint551 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 57 → Collides x 96 → False := by
  intro e57 e96
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 0) (x 4) (x 6) < F (x 2) (x 5) (x 6) := coordinate (hx 0) (hx 4) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 2)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 2)))
  linarith only [e57, e96, h0]

theorem constraint552 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 60 → Collides x 90 → False := by
  intro e60 e90
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e90
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e60, e90, h0]

theorem constraint554 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 89 → Collides x 98 → False := by
  intro e89 e98
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at e98
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 4) (x 5) := coordinate (hx 1) (hx 3) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e89, e98, h0]

theorem constraint555 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 30 → Collides x 57 → False := by
  intro e30 e57
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 1) (x 4) (x 5) < F (x 3) (x 4) (x 5) := coordinate (hx 1) (hx 4) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 3)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 3)))
  linarith only [e30, e57, h0]

theorem constraint556 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 90 → Collides x 99 → False := by
  intro e90 e99
  change F (x 1) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e90
  change F (x 2) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e99
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 4) (x 6) := coordinate (hx 1) (hx 3) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e90, e99, h0]

theorem constraint557 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 74 → Collides x 77 → False := by
  intro e74 e77
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e77
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := coordinate (hx 2) (hx 3) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e74, e77, h0]

theorem constraint558 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 17 → Collides x 26 → Collides x 100 → False := by
  intro e17 e26 e100
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at e100
  have h0 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e17, e26, e100, h0]

theorem constraint559 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 38 → Collides x 83 → False := by
  intro e3 e38 e83
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  have h0 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 3) (hx 6) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e3, e38, e83, h0]

theorem constraint560 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 17 → Collides x 95 → Collides x 100 → False := by
  intro e17 e95 e100
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at e100
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := coordinate (hx 0) (hx 2) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e17, e95, e100, h0]

theorem constraint561 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 8 → Collides x 32 → False := by
  intro e8 e32
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e8, e32, h0]

theorem constraint562 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 7 → Collides x 10 → False := by
  intro e7 e10
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 3) at e7
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e7, e10, h0]

theorem constraint563 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 35 → Collides x 38 → False := by
  intro e35 e38
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  have h0 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := coordinate (hx 0) (hx 4) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e35, e38, h0]

theorem constraint564 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 53 → Collides x 68 → False := by
  intro e53 e68
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 4) (x 6) := coordinate (hx 0) (hx 2) (hx 6) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) (hord.monotone (by decide : (2 : Fin _) ≤ 4)) le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e53, e68, h0]

theorem constraint565 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 87 → Collides x 99 → False := by
  intro e87 e99
  change F (x 1) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e87
  change F (x 2) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e99
  have h0 : F (x 1) (x 4) (x 6) < F (x 2) (x 4) (x 6) := coordinate (hx 1) (hx 4) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e87, e99, h0]

end RectangularCircumradii
