import HighFive

namespace RectangularCircumradii.High

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint566 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 8 → Collides x 35 → False := by
  intro e8 e35
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e8, e35, h0]

theorem constraint567 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 70 → Collides x 79 → False := by
  intro e70 e79
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 4) at e70
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e70, e79, h0]

theorem constraint569 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 3 → Collides x 5 → Collides x 103 → False := by
  intro e3 e5 e103
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at e5
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e3, e5, e103, h0]

theorem constraint570 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 90 → Collides x 96 → False := by
  intro e90 e96
  change F (x 1) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e90
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 5) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 6) (d := 2) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e90, e96, h0]

theorem constraint571 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 101 → Collides x 104 → False := by
  intro e101 e104
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  change F (x 1) (x 3) (x 6) = F (x 1) (x 4) (x 5) at e104
  have h0 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e101, e104, h0]

theorem constraint572 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 44 → Collides x 65 → Collides x 103 → False := by
  intro e44 e65 e103
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e65
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e44, e65, e103, h0]

theorem constraint573 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 29 → Collides x 44 → Collides x 65 → False := by
  intro e29 e44 e65
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e65
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e29, e44, e65, h0]

theorem constraint574 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 3 → Collides x 44 → Collides x 80 → False := by
  intro e3 e44 e80
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e3, e44, e80, h0]

theorem constraint575 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 14 → Collides x 35 → Collides x 80 → False := by
  intro e14 e35 e80
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e14, e35, e80, h0]

theorem constraint576 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 13 → Collides x 37 → Collides x 76 → False := by
  intro e13 e37 e76
  change F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) at e13
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e13, e37, e76, h0]

theorem constraint577 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 83 → Collides x 89 → False := by
  intro e83 e89
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e83, e89, h0]

theorem constraint578 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 39 → Collides x 45 → False := by
  intro e39 e45
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  have h0 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e39, e45, h0]

theorem constraint579 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 30 → Collides x 48 → False := by
  intro e30 e48
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e30, e48, h0]

theorem constraint580 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 35 → Collides x 83 → Collides x 101 → False := by
  intro e35 e83 e101
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e35, e83, e101, h0]

theorem constraint581 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 1 → Collides x 25 → Collides x 79 → False := by
  intro e1 e25 e79
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e1, e25, e79, h0]

theorem constraint582 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 3 → Collides x 29 → Collides x 101 → False := by
  intro e3 e29 e101
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e3, e29, e101, h0]

theorem constraint583 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 2 → Collides x 44 → Collides x 80 → False := by
  intro e2 e44 e80
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 5) at e2
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e2, e44, e80, h0]

end RectangularCircumradii.High
