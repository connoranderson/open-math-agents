import SevenDefs

namespace RectangularCircumradii

set_option linter.unusedSimpArgs false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint566 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 8 → Collides x 35 → False := by
  intro e8 e35
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := coordinate (hx 1) (hx 2) (hx 4) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e8, e35, h0]

theorem constraint567 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 70 → Collides x 79 → False := by
  intro e70 e79
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 4) at e70
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 3) (x 4) := coordinate (hx 0) (hx 2) (hx 4) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e70, e79, h0]

theorem constraint569 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 5 → Collides x 103 → False := by
  intro e3 e5 e103
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at e5
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := coordinate (hx 1) (hx 2) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e3, e5, e103, h0]

theorem constraint570 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 90 → Collides x 96 → False := by
  intro e90 e96
  change F (x 1) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e90
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 5) (x 6) := coordinate (hx 1) (hx 3) (hx 6) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (3 : Fin _) ≤ 5)) le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e90, e96, h0]

theorem constraint571 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 101 → Collides x 104 → False := by
  intro e101 e104
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  change F (x 1) (x 3) (x 6) = F (x 1) (x 4) (x 5) at e104
  have h0 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := coordinate (hx 1) (hx 2) (hx 6) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e101, e104, h0]

theorem constraint572 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 44 → Collides x 65 → Collides x 103 → False := by
  intro e44 e65 e103
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e65
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := coordinate (hx 0) (hx 4) (hx 5) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e44, e65, e103, h0]

theorem constraint573 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 29 → Collides x 44 → Collides x 65 → False := by
  intro e29 e44 e65
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e65
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := coordinate (hx 1) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e29, e44, e65, h0]

theorem constraint574 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 44 → Collides x 80 → False := by
  intro e3 e44 e80
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := coordinate (hx 1) (hx 2) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e3, e44, e80, h0]

theorem constraint575 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 14 → Collides x 35 → Collides x 80 → False := by
  intro e14 e35 e80
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 5) := coordinate (hx 1) (hx 2) (hx 5) le_rfl (hord.monotone (by decide : (2 : Fin _) ≤ 3)) le_rfl (Or.inr (Or.inl (hord (by decide : (2 : Fin _) < 3))))
  linarith only [e14, e35, e80, h0]

theorem constraint576 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 13 → Collides x 37 → Collides x 76 → False := by
  intro e13 e37 e76
  change F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) at e13
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 2) (x 5) := coordinate (hx 0) (hx 2) (hx 4) le_rfl le_rfl (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inr (hord (by decide : (4 : Fin _) < 5))))
  linarith only [e13, e37, e76, h0]

theorem constraint577 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 83 → Collides x 89 → False := by
  intro e83 e89
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := coordinate (hx 2) (hx 3) (hx 4) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) (hord.monotone (by decide : (4 : Fin _) ≤ 5)) (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e83, e89, h0]

theorem constraint578 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 39 → Collides x 45 → False := by
  intro e39 e45
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  have h0 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := coordinate (hx 2) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e39, e45, h0]

theorem constraint579 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 30 → Collides x 48 → False := by
  intro e30 e48
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := coordinate (hx 1) (hx 4) (hx 5) (hord.monotone (by decide : (1 : Fin _) ≤ 2)) le_rfl le_rfl (Or.inl (hord (by decide : (1 : Fin _) < 2)))
  linarith only [e30, e48, h0]

theorem constraint580 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 35 → Collides x 83 → Collides x 101 → False := by
  intro e35 e83 e101
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := coordinate (hx 0) (hx 4) (hx 5) (hord.monotone (by decide : (0 : Fin _) ≤ 1)) le_rfl le_rfl (Or.inl (hord (by decide : (0 : Fin _) < 1)))
  linarith only [e35, e83, e101, h0]

theorem constraint581 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 1 → Collides x 25 → Collides x 79 → False := by
  intro e1 e25 e79
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := coordinate (hx 0) (hx 1) (hx 5) le_rfl (hord.monotone (by decide : (1 : Fin _) ≤ 2)) (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inl (hord (by decide : (1 : Fin _) < 2))))
  linarith only [e1, e25, e79, h0]

theorem constraint582 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 3 → Collides x 29 → Collides x 101 → False := by
  intro e3 e29 e101
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := coordinate (hx 1) (hx 3) (hx 5) le_rfl (hord.monotone (by decide : (3 : Fin _) ≤ 4)) le_rfl (Or.inr (Or.inl (hord (by decide : (3 : Fin _) < 4))))
  linarith only [e3, e29, e101, h0]

theorem constraint583 (x : Fin 7 → ℝ) (hx : ∀ i, 1 ≤ x i) (hord : StrictMono x) :
    Collides x 2 → Collides x 44 → Collides x 80 → False := by
  intro e2 e44 e80
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 5) at e2
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := coordinate (hx 0) (hx 3) (hx 5) le_rfl le_rfl (hord.monotone (by decide : (5 : Fin _) ≤ 6)) (Or.inr (Or.inr (hord (by decide : (5 : Fin _) < 6))))
  linarith only [e2, e44, e80, h0]

end RectangularCircumradii
