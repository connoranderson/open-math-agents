import GPEightBase

/-! The signed product excludes the three reciprocal-pair obstructions. -/
namespace RectangularCircumradii.Signed.GPEight

theorem not_exceptional (x t : Fin 8 → ℝ)
    (parity : ∀ a b c d, a<b → b<c → c<d → x a*x b*x c*x d=1 → t a*t b*t c*t d = -1) :
    ¬ Exceptional x := by
  have q01 (hi : mirror x 0=1) (hj : mirror x 1=1) :
      (t 0*t 7)*(t 1*t 6) = -1 := by
    have xu : x 0 * x 1 * x 6 * x 7 = 1 := by
      calc
        _ = mirror x 0 * mirror x 1 := by
          change _ = (x 0 * x 7) * (x 1 * x 6)
          ac_rfl
        _ = 1 := by rw [hi,hj,one_mul]
    have u := parity 0 1 6 7 (by decide) (by decide) (by decide) xu
    simpa only [mul_comm,mul_assoc,mul_left_comm] using u
  have q02 (hi : mirror x 0=1) (hj : mirror x 2=1) :
      (t 0*t 7)*(t 2*t 5) = -1 := by
    have xu : x 0 * x 2 * x 5 * x 7 = 1 := by
      calc
        _ = mirror x 0 * mirror x 2 := by
          change _ = (x 0 * x 7) * (x 2 * x 5)
          ac_rfl
        _ = 1 := by rw [hi,hj,one_mul]
    have u := parity 0 2 5 7 (by decide) (by decide) (by decide) xu
    simpa only [mul_comm,mul_assoc,mul_left_comm] using u
  have q03 (hi : mirror x 0=1) (hj : mirror x 3=1) :
      (t 0*t 7)*(t 3*t 4) = -1 := by
    have xu : x 0 * x 3 * x 4 * x 7 = 1 := by
      calc
        _ = mirror x 0 * mirror x 3 := by
          change _ = (x 0 * x 7) * (x 3 * x 4)
          ac_rfl
        _ = 1 := by rw [hi,hj,one_mul]
    have u := parity 0 3 4 7 (by decide) (by decide) (by decide) xu
    simpa only [mul_comm,mul_assoc,mul_left_comm] using u
  have q12 (hi : mirror x 1=1) (hj : mirror x 2=1) :
      (t 1*t 6)*(t 2*t 5) = -1 := by
    have xu : x 1 * x 2 * x 5 * x 6 = 1 := by
      calc
        _ = mirror x 1 * mirror x 2 := by
          change _ = (x 1 * x 6) * (x 2 * x 5)
          ac_rfl
        _ = 1 := by rw [hi,hj,one_mul]
    have u := parity 1 2 5 6 (by decide) (by decide) (by decide) xu
    simpa only [mul_comm,mul_assoc,mul_left_comm] using u
  have q13 (hi : mirror x 1=1) (hj : mirror x 3=1) :
      (t 1*t 6)*(t 3*t 4) = -1 := by
    have xu : x 1 * x 3 * x 4 * x 6 = 1 := by
      calc
        _ = mirror x 1 * mirror x 3 := by
          change _ = (x 1 * x 6) * (x 3 * x 4)
          ac_rfl
        _ = 1 := by rw [hi,hj,one_mul]
    have u := parity 1 3 4 6 (by decide) (by decide) (by decide) xu
    simpa only [mul_comm,mul_assoc,mul_left_comm] using u
  have q23 (hi : mirror x 2=1) (hj : mirror x 3=1) :
      (t 2*t 5)*(t 3*t 4) = -1 := by
    have xu : x 2 * x 3 * x 4 * x 5 = 1 := by
      calc
        _ = mirror x 2 * mirror x 3 := by
          change _ = (x 2 * x 5) * (x 3 * x 4)
          ac_rfl
        _ = 1 := by rw [hi,hj,one_mul]
    have u := parity 2 3 4 5 (by decide) (by decide) (by decide) xu
    simpa only [mul_comm,mul_assoc,mul_left_comm] using u
  rintro (⟨h0,h1,h3⟩ | ⟨h0,h2,h3⟩ | ⟨h1,h2,h3⟩)
  · exact circuit (q01 h0 h1) (q03 h0 h3) (q13 h1 h3)
  · exact circuit (q02 h0 h2) (q03 h0 h3) (q23 h2 h3)
  · exact circuit (q12 h1 h2) (q13 h1 h3) (q23 h2 h3)

end RectangularCircumradii.Signed.GPEight
