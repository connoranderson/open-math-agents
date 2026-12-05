import HighFive

namespace RectangularCircumradii.High

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint331 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 58 → Collides x 97 → False := by
  intro e58 e97
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at e97
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e58, e97, h0, h1]

theorem constraint332 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 58 → Collides x 98 → False := by
  intro e58 e98
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at e98
  have h0 : F (x 0) (x 1) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e58, e98, h0, h1]

theorem constraint333 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 58 → Collides x 100 → False := by
  intro e58 e100
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  change F (x 0) (x 2) (x 6) = F (x 0) (x 4) (x 5) at e100
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e58, e100, h0, h1]

theorem constraint334 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 58 → Collides x 103 → False := by
  intro e58 e103
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e58, e103, h0, h1]

theorem constraint335 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 68 → False := by
  intro e59 e68
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e68, h0, h1]

theorem constraint337 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 74 → False := by
  intro e59 e74
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e74, h0, h1]

theorem constraint338 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 77 → False := by
  intro e59 e77
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e77
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e77, h0, h1]

theorem constraint339 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 83 → False := by
  intro e59 e83
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e83, h0, h1]

theorem constraint342 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 98 → False := by
  intro e59 e98
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at e98
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e98, h0, h1]

theorem constraint343 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 101 → False := by
  intro e59 e101
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 1) (x 2) (x 6) = F (x 1) (x 4) (x 5) at e101
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e101, h0, h1]

theorem constraint344 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 59 → Collides x 103 → False := by
  intro e59 e103
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  change F (x 0) (x 3) (x 6) = F (x 0) (x 4) (x 5) at e103
  have h0 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e59, e103, h0, h1]

theorem constraint346 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 68 → False := by
  intro e60 e68
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e68, h0, h1]

theorem constraint348 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 74 → False := by
  intro e60 e74
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e74, h0, h1]

theorem constraint349 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 75 → False := by
  intro e60 e75
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e75, h0, h1]

theorem constraint350 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 77 → False := by
  intro e60 e77
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e77
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e77, h0, h1]

theorem constraint351 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 78 → False := by
  intro e60 e78
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e78
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e78, h0, h1]

theorem constraint352 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 104 → False := by
  intro e60 e104
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 1) (x 3) (x 6) = F (x 1) (x 4) (x 5) at e104
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e104, h0, h1]

theorem constraint353 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 60 → Collides x 105 → False := by
  intro e60 e105
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 0) (x 3) (x 6) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e60, e105, h0, h1]

theorem constraint355 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 63 → Collides x 69 → False := by
  intro e63 e69
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e63
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 1) (x 4) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e63, e69, h0, h1]

theorem constraint356 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 67 → Collides x 70 → False := by
  intro e67 e70
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 4) at e70
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 2) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e67, e70, h0, h1]

theorem constraint359 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 68 → Collides x 86 → False := by
  intro e68 e86
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e86
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 2) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e68, e86, h0, h1]

theorem constraint360 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 68 → Collides x 89 → False := by
  intro e68 e89
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 2) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e68, e89, h0, h1]

theorem constraint367 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 74 → Collides x 86 → False := by
  intro e74 e86
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e86
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e74, e86, h0, h1]

theorem constraint368 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 74 → Collides x 89 → False := by
  intro e74 e89
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e74, e89, h0, h1]

theorem constraint371 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 77 → Collides x 89 → False := by
  intro e77 e89
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e77
  change F (x 1) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e89
  have h0 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e77, e89, h0, h1]

theorem constraint373 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 80 → Collides x 95 → False := by
  intro e80 e95
  change F (x 1) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e80
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e80, e95, h0, h1]

theorem constraint374 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 81 → Collides x 96 → False := by
  intro e81 e96
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e81
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 1) (x 5) (x 6) < F (x 2) (x 5) (x 6) := high_coordinate hx qh hord (a := 1) (b := 5) (c := 6) (d := 2) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 3) (x 4) (x 5) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 3) (b := 4) (c := 5) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e81, e96, h0, h1]

theorem constraint375 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 85 → Collides x 94 → False := by
  intro e85 e94
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 5) at e85
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e85, e94, h0, h1]

theorem constraint376 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 88 → Collides x 94 → False := by
  intro e88 e94
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e88, e94, h0, h1]

theorem constraint377 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 88 → Collides x 97 → False := by
  intro e88 e97
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at e97
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e88, e97, h0, h1]

theorem constraint379 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 90 → Collides x 105 → False := by
  intro e90 e105
  change F (x 1) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e90
  change F (x 2) (x 3) (x 6) = F (x 2) (x 4) (x 5) at e105
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 6) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e90, e105, h0, h1]

theorem constraint381 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 46 → Collides x 73 → False := by
  intro e46 e73
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at e73
  have h0 : F (x 0) (x 2) (x 4) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e46, e73, h0]

theorem constraint382 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 36 → Collides x 66 → False := by
  intro e36 e66
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e36, e66, h0]

theorem constraint384 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 73 → Collides x 76 → False := by
  intro e73 e76
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at e73
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e73, e76, h0]

theorem constraint385 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 55 → Collides x 76 → False := by
  intro e55 e76
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  have h0 : F (x 0) (x 2) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e55, e76, h0]

theorem constraint386 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 16 → Collides x 19 → False := by
  intro e16 e19
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 3) at e16
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e16, e19, h0]

theorem constraint387 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 34 → Collides x 37 → False := by
  intro e34 e37
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 3) at e34
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e34, e37, h0]

theorem constraint388 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 1 → Collides x 8 → False := by
  intro e1 e8
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) at e1
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 4) at e8
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e1, e8, h0]

theorem constraint389 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 31 → Collides x 37 → False := by
  intro e31 e37
  change F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) at e31
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  have h0 : F (x 0) (x 1) (x 4) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e31, e37, h0]

theorem constraint391 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 79 → Collides x 82 → False := by
  intro e79 e82
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e79, e82, h0]

theorem constraint392 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 79 → Collides x 91 → False := by
  intro e79 e91
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  change F (x 0) (x 2) (x 5) = F (x 0) (x 3) (x 4) at e91
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e79, e91, h0]

theorem constraint393 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 4 → Collides x 7 → False := by
  intro e4 e7
  change F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 3) at e4
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 3) at e7
  have h0 : F (x 0) (x 3) (x 4) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e4, e7, h0]

theorem constraint394 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 33 → Collides x 63 → False := by
  intro e33 e63
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e63
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e33, e63, h0]

theorem constraint395 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 33 → Collides x 66 → False := by
  intro e33 e66
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e33, e66, h0]

theorem constraint396 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 34 → False := by
  intro e19 e34
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 3) at e34
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e34, h0]

theorem constraint398 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 57 → Collides x 84 → False := by
  intro e57 e84
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e84
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e57, e84, h0]

theorem constraint399 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 7 → Collides x 31 → False := by
  intro e7 e31
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 3) at e7
  change F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) at e31
  have h0 : F (x 0) (x 1) (x 4) < F (x 0) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e7, e31, h0]

theorem constraint400 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 31 → False := by
  intro e19 e31
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) at e31
  have h0 : F (x 0) (x 1) (x 4) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e31, h0]

theorem constraint401 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 42 → Collides x 72 → False := by
  intro e42 e72
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e72
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e42, e72, h0]

theorem constraint402 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 54 → Collides x 84 → False := by
  intro e54 e84
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e84
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e54, e84, h0]

theorem constraint403 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 64 → Collides x 79 → False := by
  intro e64 e79
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 3) at e64
  change F (x 0) (x 1) (x 5) = F (x 0) (x 3) (x 4) at e79
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e64, e79, h0]

theorem constraint404 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 53 → Collides x 74 → False := by
  intro e53 e74
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e53, e74, h0]

theorem constraint407 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 50 → Collides x 53 → False := by
  intro e50 e53
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e50, e53, h0]

theorem constraint408 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 13 → Collides x 19 → False := by
  intro e13 e19
  change F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) at e13
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e13, e19, h0]

theorem constraint409 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 2 → Collides x 5 → False := by
  intro e2 e5
  change F (x 0) (x 3) (x 5) = F (x 1) (x 2) (x 5) at e2
  change F (x 0) (x 4) (x 5) = F (x 1) (x 2) (x 5) at e5
  have h0 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e2, e5, h0]

theorem constraint410 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 22 → Collides x 25 → False := by
  intro e22 e25
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 4) at e22
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e22, e25, h0]

theorem constraint411 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 57 → Collides x 87 → False := by
  intro e57 e87
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 1) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e87
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e57, e87, h0]

theorem constraint412 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 33 → Collides x 36 → False := by
  intro e33 e36
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e33, e36, h0]

theorem constraint413 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 73 → Collides x 88 → False := by
  intro e73 e88
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 4) at e73
  change F (x 0) (x 1) (x 6) = F (x 0) (x 4) (x 5) at e88
  have h0 : F (x 0) (x 2) (x 4) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e73, e88, h0]

theorem constraint414 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 15 → Collides x 18 → False := by
  intro e15 e18
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at e15
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e15, e18, h0]

theorem constraint415 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 54 → Collides x 96 → False := by
  intro e54 e96
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 0) (x 5) (x 6) < F (x 2) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 2) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e54, e96, h0]

theorem constraint417 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 67 → Collides x 76 → False := by
  intro e67 e76
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 5) at e76
  have h0 : F (x 0) (x 2) (x 3) < F (x 0) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e67, e76, h0]

theorem constraint418 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 16 → Collides x 31 → False := by
  intro e16 e31
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 3) at e16
  change F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) at e31
  have h0 : F (x 0) (x 1) (x 4) < F (x 0) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e16, e31, h0]

theorem constraint419 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 50 → False := by
  intro e38 e50
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e50, h0]

theorem constraint420 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 44 → Collides x 50 → False := by
  intro e44 e50
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e44, e50, h0]

end RectangularCircumradii.High
