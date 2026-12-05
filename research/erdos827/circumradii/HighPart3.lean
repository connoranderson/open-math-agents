import HighFive

namespace RectangularCircumradii.High

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constraint255 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 28 → Collides x 55 → False := by
  intro e28 e55
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at e28
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e28, e55, h0, h1]

theorem constraint256 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 28 → Collides x 58 → False := by
  intro e28 e58
  change F (x 0) (x 2) (x 6) = F (x 1) (x 2) (x 5) at e28
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 2) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e28, e58, h0, h1]

theorem constraint257 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 29 → Collides x 56 → False := by
  intro e29 e56
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e29, e56, h0, h1]

theorem constraint258 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 29 → Collides x 58 → False := by
  intro e29 e58
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  have h0 : F (x 1) (x 3) (x 5) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e29, e58, h0, h1]

theorem constraint259 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 29 → Collides x 59 → False := by
  intro e29 e59
  change F (x 0) (x 3) (x 6) = F (x 1) (x 3) (x 5) at e29
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 1) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e29, e59, h0, h1]

theorem constraint260 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 30 → Collides x 59 → False := by
  intro e30 e59
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 1) (x 4) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e30, e59, h0, h1]

theorem constraint261 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 30 → Collides x 60 → False := by
  intro e30 e60
  change F (x 0) (x 4) (x 6) = F (x 1) (x 4) (x 5) at e30
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  have h0 : F (x 1) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e30, e60, h0, h1]

theorem constraint262 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 31 → Collides x 64 → False := by
  intro e31 e64
  change F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) at e31
  change F (x 0) (x 1) (x 5) = F (x 0) (x 2) (x 3) at e64
  have h0 : F (x 0) (x 1) (x 4) < F (x 0) (x 1) (x 5) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 1) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 3) < F (x 1) (x 2) (x 3) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 1) (e := 2) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e31, e64, h0, h1]

theorem constraint264 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 32 → Collides x 38 → False := by
  intro e32 e38
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  have h0 : F (x 0) (x 4) (x 5) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e32, e38, h0, h1]

theorem constraint266 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 32 → Collides x 68 → False := by
  intro e32 e68
  change F (x 0) (x 4) (x 5) = F (x 2) (x 3) (x 5) at e32
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 4) (x 5) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 5) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e32, e68, h0, h1]

theorem constraint267 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 33 → Collides x 39 → False := by
  intro e33 e39
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  have h0 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e33, e39, h0, h1]

theorem constraint268 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 33 → Collides x 68 → False := by
  intro e33 e68
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e33, e68, h0, h1]

theorem constraint269 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 33 → Collides x 69 → False := by
  intro e33 e69
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 6) at e33
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e33, e69, h0, h1]

theorem constraint271 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 36 → Collides x 69 → False := by
  intro e36 e69
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e36
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 3) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e36, e69, h0, h1]

theorem constraint272 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 37 → Collides x 40 → False := by
  intro e37 e40
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 4) at e40
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e37, e40, h0, h1]

theorem constraint273 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 37 → Collides x 49 → False := by
  intro e37 e49
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 3) at e37
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  have h0 : F (x 1) (x 2) (x 3) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e37, e49, h0, h1]

theorem constraint274 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 47 → False := by
  intro e38 e47
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e47, h0, h1]

theorem constraint275 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 56 → False := by
  intro e38 e56
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e56, h0, h1]

theorem constraint276 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 59 → False := by
  intro e38 e59
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e59, h0, h1]

theorem constraint277 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 38 → Collides x 60 → False := by
  intro e38 e60
  change F (x 0) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e38
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  have h0 : F (x 2) (x 3) (x 4) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e38, e60, h0, h1]

theorem constraint278 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 39 → Collides x 48 → False := by
  intro e39 e48
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  have h0 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e39, e48, h0, h1]

theorem constraint279 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 39 → Collides x 57 → False := by
  intro e39 e57
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 2) (x 3) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e39, e57, h0, h1]

theorem constraint280 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 39 → Collides x 59 → False := by
  intro e39 e59
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e39, e59, h0, h1]

theorem constraint281 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 39 → Collides x 60 → False := by
  intro e39 e60
  change F (x 0) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e39
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  have h0 : F (x 2) (x 3) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e39, e60, h0, h1]

theorem constraint282 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 40 → Collides x 67 → False := by
  intro e40 e67
  change F (x 0) (x 1) (x 5) = F (x 1) (x 2) (x 4) at e40
  change F (x 0) (x 1) (x 6) = F (x 0) (x 2) (x 3) at e67
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 3) < F (x 1) (x 2) (x 4) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e40, e67, h0, h1]

theorem constraint284 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 42 → Collides x 66 → False := by
  intro e42 e66
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 6) < F (x 2) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 6) (d := 2) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e42, e66, h0, h1]

theorem constraint285 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 42 → Collides x 69 → False := by
  intro e42 e69
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e42, e69, h0, h1]

theorem constraint286 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 42 → Collides x 75 → False := by
  intro e42 e75
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e42
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 2) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 2) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e42, e75, h0, h1]

theorem constraint287 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 43 → Collides x 49 → False := by
  intro e43 e49
  change F (x 0) (x 1) (x 6) = F (x 1) (x 2) (x 4) at e43
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  have h0 : F (x 1) (x 2) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e43, e49, h0, h1]

theorem constraint288 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 44 → Collides x 56 → False := by
  intro e44 e56
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e44, e56, h0, h1]

theorem constraint289 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 44 → Collides x 59 → False := by
  intro e44 e59
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e44
  change F (x 0) (x 2) (x 6) = F (x 2) (x 4) (x 5) at e59
  have h0 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 2) (x 6) < F (x 0) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 0) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e44, e59, h0, h1]

theorem constraint290 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 45 → Collides x 57 → False := by
  intro e45 e57
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  have h0 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 4) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e45, e57, h0, h1]

theorem constraint291 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 45 → Collides x 60 → False := by
  intro e45 e60
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  have h0 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e45, e60, h0, h1]

theorem constraint292 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 45 → Collides x 69 → False := by
  intro e45 e69
  change F (x 0) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e45
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e45, e69, h0, h1]

theorem constraint294 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 47 → Collides x 68 → False := by
  intro e47 e68
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e47, e68, h0, h1]

theorem constraint295 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 47 → Collides x 74 → False := by
  intro e47 e74
  change F (x 0) (x 3) (x 6) = F (x 2) (x 3) (x 5) at e47
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 0) (x 3) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e47, e74, h0, h1]

theorem constraint296 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 48 → Collides x 60 → False := by
  intro e48 e60
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 0) (x 3) (x 6) = F (x 3) (x 4) (x 5) at e60
  have h0 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 6) < F (x 0) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 6) (d := 0) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e48, e60, h0, h1]

theorem constraint297 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 48 → Collides x 68 → False := by
  intro e48 e68
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e48, e68, h0, h1]

theorem constraint298 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 48 → Collides x 69 → False := by
  intro e48 e69
  change F (x 0) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e48
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 2) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 2) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e48, e69, h0, h1]

theorem constraint301 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 49 → Collides x 82 → False := by
  intro e49 e82
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  change F (x 0) (x 1) (x 6) = F (x 0) (x 3) (x 4) at e82
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 1) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 1) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e49, e82, h0, h1]

theorem constraint302 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 49 → Collides x 91 → False := by
  intro e49 e91
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  change F (x 0) (x 2) (x 5) = F (x 0) (x 3) (x 4) at e91
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 5) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e49, e91, h0, h1]

theorem constraint303 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 49 → Collides x 94 → False := by
  intro e49 e94
  change F (x 0) (x 1) (x 5) = F (x 1) (x 3) (x 4) at e49
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e49, e94, h0, h1]

theorem constraint305 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 50 → Collides x 94 → False := by
  intro e50 e94
  change F (x 0) (x 2) (x 5) = F (x 2) (x 3) (x 4) at e50
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 2) (x 5) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 5) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e50, e94, h0, h1]

theorem constraint307 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 66 → False := by
  intro e51 e66
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 6) at e66
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 6) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 6) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e66, h0, h1]

theorem constraint308 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 69 → False := by
  intro e51 e69
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e69, h0, h1]

theorem constraint309 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 72 → False := by
  intro e51 e72
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 6) at e72
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 6) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 6) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e72, h0, h1]

theorem constraint310 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 75 → False := by
  intro e51 e75
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e75, h0, h1]

theorem constraint311 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 84 → False := by
  intro e51 e84
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 1) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e84
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 3) (x 4) (x 5) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 3) (b := 4) (c := 5) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e84, h0, h1]

theorem constraint312 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 51 → Collides x 96 → False := by
  intro e51 e96
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 6) at e51
  change F (x 2) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e96
  have h0 : F (x 0) (x 5) (x 6) < F (x 2) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 2) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 3) (x 4) (x 5) < F (x 3) (x 4) (x 6) := high_coordinate hx qh hord (a := 3) (b := 4) (c := 5) (d := 3) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e51, e96, h0, h1]

theorem constraint313 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 52 → Collides x 94 → False := by
  intro e52 e94
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 4) at e52
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 1) (x 3) (x 4) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e52, e94, h0, h1]

theorem constraint314 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 53 → Collides x 95 → False := by
  intro e53 e95
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e53
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 4) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e53, e95, h0, h1]

theorem constraint315 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 54 → Collides x 69 → False := by
  intro e54 e69
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  change F (x 1) (x 5) (x 6) = F (x 2) (x 3) (x 5) at e69
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e54, e69, h0, h1]

theorem constraint316 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 54 → Collides x 75 → False := by
  intro e54 e75
  change F (x 0) (x 5) (x 6) = F (x 3) (x 4) (x 5) at e54
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 5) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 5) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e54, e75, h0, h1]

theorem constraint317 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 55 → Collides x 94 → False := by
  intro e55 e94
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e55, e94, h0, h1]

theorem constraint319 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 55 → Collides x 97 → False := by
  intro e55 e97
  change F (x 0) (x 1) (x 6) = F (x 1) (x 3) (x 5) at e55
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 5) at e97
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 5) < F (x 1) (x 3) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 5) (d := 1) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e55, e97, h0, h1]

theorem constraint320 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 56 → Collides x 68 → False := by
  intro e56 e68
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e56, e68, h0, h1]

theorem constraint321 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 56 → Collides x 74 → False := by
  intro e56 e74
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  change F (x 1) (x 3) (x 6) = F (x 2) (x 3) (x 4) at e74
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 3) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 3) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e56, e74, h0, h1]

theorem constraint322 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 56 → Collides x 83 → False := by
  intro e56 e83
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  change F (x 1) (x 2) (x 6) = F (x 2) (x 3) (x 4) at e83
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e56, e83, h0, h1]

theorem constraint323 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 56 → Collides x 95 → False := by
  intro e56 e95
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 4) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e56, e95, h0, h1]

theorem constraint324 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 56 → Collides x 98 → False := by
  intro e56 e98
  change F (x 0) (x 2) (x 6) = F (x 2) (x 3) (x 5) at e56
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 5) at e98
  have h0 : F (x 0) (x 2) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 2) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 5) < F (x 2) (x 3) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 5) (d := 2) (e := 3) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e56, e98, h0, h1]

theorem constraint325 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 57 → Collides x 68 → False := by
  intro e57 e68
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 1) (x 4) (x 6) = F (x 2) (x 3) (x 4) at e68
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 3) (x 4) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 3) (c := 4) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e57, e68, h0, h1]

theorem constraint327 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 57 → Collides x 75 → False := by
  intro e57 e75
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 1) (x 5) (x 6) = F (x 2) (x 4) (x 5) at e75
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 5) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 5) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e57, e75, h0, h1]

theorem constraint328 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 57 → Collides x 78 → False := by
  intro e57 e78
  change F (x 0) (x 4) (x 6) = F (x 3) (x 4) (x 5) at e57
  change F (x 1) (x 4) (x 6) = F (x 2) (x 4) (x 5) at e78
  have h0 : F (x 0) (x 4) (x 6) < F (x 1) (x 4) (x 6) := high_coordinate hx qh hord (a := 0) (b := 4) (c := 6) (d := 1) (e := 4) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 2) (x 4) (x 5) < F (x 3) (x 4) (x 5) := high_coordinate hx qh hord (a := 2) (b := 4) (c := 5) (d := 3) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e57, e78, h0, h1]

theorem constraint329 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 58 → Collides x 94 → False := by
  intro e58 e94
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  change F (x 0) (x 2) (x 6) = F (x 0) (x 3) (x 4) at e94
  have h0 : F (x 0) (x 1) (x 6) < F (x 0) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 0) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 0) (x 3) (x 4) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e58, e94, h0, h1]

theorem constraint330 (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) :
    Collides x 58 → Collides x 95 → False := by
  intro e58 e95
  change F (x 0) (x 1) (x 6) = F (x 1) (x 4) (x 5) at e58
  change F (x 1) (x 2) (x 6) = F (x 1) (x 3) (x 4) at e95
  have h0 : F (x 0) (x 1) (x 6) < F (x 1) (x 2) (x 6) := high_coordinate hx qh hord (a := 0) (b := 1) (c := 6) (d := 1) (e := 2) (f := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : F (x 1) (x 3) (x 4) < F (x 1) (x 4) (x 5) := high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 1) (e := 4) (f := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith only [e58, e95, h0, h1]

end RectangularCircumradii.High
