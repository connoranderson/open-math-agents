import HighFive

namespace RectangularCircumradii.High

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint421 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 7 → Collides x 13 → False := by
  intro e7 e13
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 3) at e7
  change F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) at e13
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e7, e13, h0]

theorem constraint422 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 41 → False := by
  intro e38 e41
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e41, h0]

theorem constraint423 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 32 → Collides x 62 → False := by
  intro e32 e62
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  change F (x 1) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e62
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e32, e62, h0]

theorem constraint424 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 41 → Collides x 44 → False := by
  intro e41 e44
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e41, e44, h0]

theorem constraint425 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 40 → False := by
  intro e25 e40
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 4) at e40
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e40, h0]

theorem constraint426 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 53 → Collides x 83 → False := by
  intro e53 e83
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e53, e83, h0]

theorem constraint428 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 57 → Collides x 99 → False := by
  intro e57 e99
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 2) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e99
  have h0 : F (x 0) (x 4) (x 6) < F (x 2) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 2) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e57, e99, h0]

theorem constraint429 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 52 → Collides x 73 → False := by
  intro e52 e73
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at e73
  have h0 : F (x 0) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e52, e73, h0]

theorem constraint431 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 48 → Collides x 78 → False := by
  intro e48 e78
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 1) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e78
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e48, e78, h0]

theorem constraint432 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 3 → Collides x 9 → False := by
  intro e3 e9
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 6) at e9
  have h0 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e3, e9, h0]

theorem constraint433 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 10 → Collides x 34 → False := by
  intro e10 e34
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 3) at e10
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 3) at e34
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e10, e34, h0]

theorem constraint434 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 81 → False := by
  intro e51 e81
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e81
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e81, h0]

theorem constraint437 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 67 → Collides x 88 → False := by
  intro e67 e88
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e67, e88, h0]

theorem constraint438 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 44 → Collides x 74 → False := by
  intro e44 e74
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e44, e74, h0]

theorem constraint439 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 80 → Collides x 83 → False := by
  intro e80 e83
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e80, e83, h0]

theorem constraint440 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 44 → False := by
  intro e26 e44
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e44, h0]

theorem constraint442 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 82 → Collides x 88 → False := by
  intro e82 e88
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e82, e88, h0]

theorem constraint443 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 25 → False := by
  intro e19 e25
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e25, h0]

theorem constraint444 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 28 → False := by
  intro e25 e28
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at e28
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e28, h0]

theorem constraint445 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 73 → Collides x 82 → False := by
  intro e73 e82
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at e73
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e73, e82, h0]

theorem constraint446 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 5 → Collides x 14 → False := by
  intro e5 e14
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at e5
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e5, e14, h0]

theorem constraint447 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 6 → Collides x 9 → False := by
  intro e6 e9
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 6) at e6
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 6) at e9
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e6, e9, h0]

theorem constraint448 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 5 → Collides x 32 → False := by
  intro e5 e32
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at e5
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  have h0 : F (x 1) (x 2) (x 5) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e5, e32, h0]

theorem constraint449 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 9 → Collides x 18 → False := by
  intro e9 e18
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 6) at e9
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  have h0 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e9, e18, h0]

theorem constraint450 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 9 → Collides x 24 → False := by
  intro e9 e24
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 6) at e9
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 6) at e24
  have h0 : F (x 1) (x 2) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e9, e24, h0]

theorem constraint451 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 67 → Collides x 82 → False := by
  intro e67 e82
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e67, e82, h0]

theorem constraint452 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 55 → Collides x 82 → False := by
  intro e55 e82
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  have h0 : F (x 0) (x 3) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e55, e82, h0]

theorem constraint453 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 8 → Collides x 14 → False := by
  intro e8 e14
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e8, e14, h0]

theorem constraint454 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 3 → Collides x 6 → False := by
  intro e3 e6
  change F (x 0) (x 3) (x 6) = F (x 1) (x 2) (x 6) at e3
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 6) at e6
  have h0 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e3, e6, h0]

theorem constraint455 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 23 → False := by
  intro e20 e23
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at e23
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e23, h0]

theorem constraint456 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 23 → Collides x 26 → False := by
  intro e23 e26
  change F (x 0) (x 3) (x 5) = F (x 1) (x 3) (x 4) at e23
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e23, e26, h0]

theorem constraint457 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 18 → Collides x 36 → False := by
  intro e18 e36
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 6) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e18, e36, h0]

theorem constraint458 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 24 → False := by
  intro e21 e24
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 6) at e24
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e24, h0]

theorem constraint459 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 82 → Collides x 94 → False := by
  intro e82 e94
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e82, e94, h0]

theorem constraint460 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 79 → Collides x 94 → False := by
  intro e79 e94
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e79, e94, h0]

theorem constraint461 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 91 → Collides x 94 → False := by
  intro e91 e94
  change F (x 0) (x 2) (x 5) = F (x 0) (x 3) (x 4) at e91
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e91, e94, h0]

theorem constraint462 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 37 → Collides x 46 → False := by
  intro e37 e46
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e37, e46, h0]

theorem constraint463 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 35 → Collides x 68 → False := by
  intro e35 e68
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e35, e68, h0]

theorem constraint464 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 74 → Collides x 80 → False := by
  intro e74 e80
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e74, e80, h0]

theorem constraint465 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 17 → Collides x 35 → False := by
  intro e17 e35
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e17, e35, h0]

theorem constraint467 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 6 → Collides x 15 → False := by
  intro e6 e15
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 6) at e6
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at e15
  have h0 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e6, e15, h0]

theorem constraint468 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 47 → False := by
  intro e26 e47
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e47, h0]

theorem constraint469 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 8 → Collides x 17 → False := by
  intro e8 e17
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e8, e17, h0]

theorem constraint470 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 28 → False := by
  intro e19 e28
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at e28
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e28, h0]

theorem constraint472 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 73 → Collides x 85 → False := by
  intro e73 e85
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at e73
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e73, e85, h0]

theorem constraint473 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 82 → Collides x 85 → False := by
  intro e82 e85
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e82, e85, h0]

theorem constraint474 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 48 → False := by
  intro e38 e48
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e48, h0]

theorem constraint475 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 43 → Collides x 46 → False := by
  intro e43 e46
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e43, e46, h0]

theorem constraint476 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 14 → Collides x 21 → False := by
  intro e14 e21
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  have h0 : F (x 0) (x 4) (x 5) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e14, e21, h0]

theorem constraint477 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 86 → Collides x 95 → False := by
  intro e86 e95
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e86
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e86, e95, h0]

theorem constraint478 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 27 → False := by
  intro e21 e27
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e27, h0]

theorem constraint479 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 18 → Collides x 24 → False := by
  intro e18 e24
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 6) at e24
  have h0 : F (x 1) (x 3) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e18, e24, h0]

theorem constraint480 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 67 → Collides x 85 → False := by
  intro e67 e85
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e67, e85, h0]

theorem constraint481 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 36 → False := by
  intro e21 e36
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e36, h0]

theorem constraint482 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 76 → Collides x 88 → False := by
  intro e76 e88
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e76, e88, h0]

theorem constraint483 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 18 → Collides x 42 → False := by
  intro e18 e42
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 4) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 6) (d := 2) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e18, e42, h0]

theorem constraint484 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 29 → Collides x 47 → False := by
  intro e29 e47
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e29, e47, h0]

theorem constraint485 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 83 → Collides x 86 → False := by
  intro e83 e86
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e86
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e83, e86, h0]

theorem constraint488 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 76 → Collides x 85 → False := by
  intro e76 e85
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e76, e85, h0]

theorem constraint489 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 37 → Collides x 43 → False := by
  intro e37 e43
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e37, e43, h0]

theorem constraint490 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 43 → Collides x 52 → False := by
  intro e43 e52
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e43, e52, h0]

theorem constraint493 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 37 → Collides x 52 → False := by
  intro e37 e52
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e37, e52, h0]

theorem constraint494 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 64 → Collides x 70 → False := by
  intro e64 e70
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 3) at e64
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 4) at e70
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 2) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e64, e70, h0]

theorem constraint495 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 53 → False := by
  intro e25 e53
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e53, h0]

theorem constraint496 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 89 → Collides x 105 → False := by
  intro e89 e105
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 1) (x 2) (x 6) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e89, e105, h0]

end RectangularCircumradii.High
