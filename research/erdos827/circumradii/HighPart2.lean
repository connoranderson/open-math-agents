import HighFive

namespace RectangularCircumradii.High

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint169 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 35 → False := by
  intro e11 e35
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 4) at e35
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e35, h0, h1]

theorem constraint170 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 41 → False := by
  intro e11 e41
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e41, h0, h1]

theorem constraint171 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 44 → False := by
  intro e11 e44
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e44, h0, h1]

theorem constraint172 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 46 → False := by
  intro e11 e46
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e46, h0, h1]

theorem constraint174 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 49 → False := by
  intro e11 e49
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e49, h0, h1]

theorem constraint175 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 50 → False := by
  intro e11 e50
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e50, h0, h1]

theorem constraint176 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 52 → False := by
  intro e11 e52
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e52, h0, h1]

theorem constraint177 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 53 → False := by
  intro e11 e53
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e53, h0, h1]

theorem constraint178 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 55 → False := by
  intro e11 e55
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e55, h0, h1]

theorem constraint179 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 56 → False := by
  intro e11 e56
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e56, h0, h1]

theorem constraint180 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 11 → Collides x 58 → False := by
  intro e11 e58
  change F (x 0) (x 4) (x 6) = F (x 1) (x 2) (x 4) at e11
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e11, e58, h0, h1]

theorem constraint184 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 15 → False := by
  intro e12 e15
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at e15
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e15, h0, h1]

theorem constraint185 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 29 → False := by
  intro e12 e29
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e29, h0, h1]

theorem constraint186 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 30 → False := by
  intro e12 e30
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e30, h0, h1]

theorem constraint188 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 33 → False := by
  intro e12 e33
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  have h0 : F (x 1) (x 2) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e33, h0, h1]

theorem constraint190 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 48 → False := by
  intro e12 e48
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 1) (x 2) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e48, h0, h1]

theorem constraint191 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 55 → False := by
  intro e12 e55
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e55, h0, h1]

theorem constraint193 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 57 → False := by
  intro e12 e57
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 1) (x 2) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e57, h0, h1]

theorem constraint194 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 12 → Collides x 58 → False := by
  intro e12 e58
  change F (x 0) (x 5) (x 6) = F (x 1) (x 2) (x 5) at e12
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e12, e58, h0, h1]

theorem constraint197 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 14 → Collides x 20 → False := by
  intro e14 e20
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 5) at e14
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  have h0 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e14, e20, h0, h1]

theorem constraint198 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 15 → Collides x 21 → False := by
  intro e15 e21
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 6) at e15
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 5) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e15, e21, h0, h1]

theorem constraint201 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 17 → Collides x 41 → False := by
  intro e17 e41
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e17, e41, h0, h1]

theorem constraint202 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 17 → Collides x 50 → False := by
  intro e17 e50
  change F (x 0) (x 4) (x 5) = F (x 1) (x 3) (x 4) at e17
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e17, e50, h0, h1]

theorem constraint203 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 18 → Collides x 33 → False := by
  intro e18 e33
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 6) at e18
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  have h0 : F (x 1) (x 3) (x 6) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 6) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e18, e33, h0, h1]

theorem constraint204 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 22 → False := by
  intro e19 e22
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 2) (x 5) = F (x 1) (x 2) (x 4) at e22
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e22, h0, h1]

theorem constraint205 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 40 → False := by
  intro e19 e40
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 4) at e40
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e40, h0, h1]

theorem constraint206 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 43 → False := by
  intro e19 e43
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e43, h0, h1]

theorem constraint207 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 46 → False := by
  intro e19 e46
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e46, h0, h1]

theorem constraint208 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 49 → False := by
  intro e19 e49
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e49, h0, h1]

theorem constraint210 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 52 → False := by
  intro e19 e52
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e52, h0, h1]

theorem constraint211 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 19 → Collides x 55 → False := by
  intro e19 e55
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 3) at e19
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e19, e55, h0, h1]

theorem constraint213 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 29 → False := by
  intro e20 e29
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e29, h0, h1]

theorem constraint214 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 32 → False := by
  intro e20 e32
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e32, h0, h1]

theorem constraint216 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 41 → False := by
  intro e20 e41
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e41, h0, h1]

theorem constraint217 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 44 → False := by
  intro e20 e44
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e44, h0, h1]

theorem constraint218 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 47 → False := by
  intro e20 e47
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e47, h0, h1]

theorem constraint219 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 50 → False := by
  intro e20 e50
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e50, h0, h1]

theorem constraint220 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 53 → False := by
  intro e20 e53
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e53, h0, h1]

theorem constraint221 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 55 → False := by
  intro e20 e55
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e55, h0, h1]

theorem constraint222 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 56 → False := by
  intro e20 e56
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e56, h0, h1]

theorem constraint223 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 58 → False := by
  intro e20 e58
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e58, h0, h1]

theorem constraint224 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 20 → Collides x 59 → False := by
  intro e20 e59
  change F (x 0) (x 4) (x 6) = F (x 1) (x 3) (x 4) at e20
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e20, e59, h0, h1]

theorem constraint226 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 30 → False := by
  intro e21 e30
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e30, h0, h1]

theorem constraint228 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 33 → False := by
  intro e21 e33
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e33, h0, h1]

theorem constraint229 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 47 → False := by
  intro e21 e47
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e47, h0, h1]

theorem constraint230 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 48 → False := by
  intro e21 e48
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e48, h0, h1]

theorem constraint231 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 56 → False := by
  intro e21 e56
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e56, h0, h1]

theorem constraint232 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 57 → False := by
  intro e21 e57
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 1) (x 3) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e57, h0, h1]

theorem constraint233 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 21 → Collides x 58 → False := by
  intro e21 e58
  change F (x 0) (x 5) (x 6) = F (x 1) (x 3) (x 5) at e21
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e21, e58, h0, h1]

theorem constraint238 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 46 → False := by
  intro e25 e46
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 5) at e46
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 2) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e46, h0, h1]

theorem constraint239 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 49 → False := by
  intro e25 e49
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e49, h0, h1]

theorem constraint240 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 50 → False := by
  intro e25 e50
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 2) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e50, h0, h1]

theorem constraint241 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 52 → False := by
  intro e25 e52
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e52, h0, h1]

theorem constraint242 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 25 → Collides x 55 → False := by
  intro e25 e55
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 4) at e25
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e25, e55, h0, h1]

theorem constraint244 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 41 → False := by
  intro e26 e41
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 3) (x 5) = F (x 2) (x 3) (x 4) at e41
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e41, h0, h1]

theorem constraint245 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 50 → False := by
  intro e26 e50
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 5) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e50, h0, h1]

theorem constraint246 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 53 → False := by
  intro e26 e53
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e53, h0, h1]

theorem constraint247 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 55 → False := by
  intro e26 e55
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e55, h0, h1]

theorem constraint248 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 56 → False := by
  intro e26 e56
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e56, h0, h1]

theorem constraint249 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 58 → False := by
  intro e26 e58
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 3) (x 4) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e58, h0, h1]

theorem constraint250 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 26 → Collides x 59 → False := by
  intro e26 e59
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 4) at e26
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 1) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e26, e59, h0, h1]

theorem constraint251 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 27 → Collides x 48 → False := by
  intro e27 e48
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e27, e48, h0, h1]

theorem constraint252 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 27 → Collides x 57 → False := by
  intro e27 e57
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 1) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e27, e57, h0, h1]

theorem constraint253 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 27 → Collides x 59 → False := by
  intro e27 e59
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e27, e59, h0, h1]

theorem constraint254 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 27 → Collides x 60 → False := by
  intro e27 e60
  change F (x 0) (x 5) (x 6) = F (x 1) (x 4) (x 5) at e27
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  have h0 : F (x 1) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e27, e60, h0, h1]

end RectangularCircumradii.High
