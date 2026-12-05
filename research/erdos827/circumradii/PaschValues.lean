import PaschTags

/-! Verification of the six-label Pasch pattern. -/
namespace RectangularCircumradii.Pasch12

set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def classValue (x : Fin 6 → ℝ) (k : Nat) : ℝ :=
  if k=0 then F (x 0) (x 1) (x 4) else F (x (Fin.ofNat 6 ((k-1)/36))) (x (Fin.ofNat 6 ((k-1)/6))) (x (Fin.ofNat 6 (k-1)))

variable (x : Fin 6 → ℝ)

theorem color_sound
    (e1 : F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 5))
    (e2 : F (x 0) (x 1) (x 4) = F (x 1) (x 3) (x 5))
    (e3 : F (x 0) (x 1) (x 4) = F (x 2) (x 3) (x 4))
    (a b c : Fin 6) : F (x a) (x b) (x c)=classValue x (color a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · change F (x 0) (x 0) (x 0) = F (x 0) (x 0) (x 0)
    rfl
  · change F (x 0) (x 0) (x 1) = F (x 0) (x 0) (x 1)
    rfl
  · change F (x 0) (x 0) (x 2) = F (x 0) (x 0) (x 2)
    rfl
  · change F (x 0) (x 0) (x 3) = F (x 0) (x 0) (x 3)
    rfl
  · change F (x 0) (x 0) (x 4) = F (x 0) (x 0) (x 4)
    rfl
  · change F (x 0) (x 0) (x 5) = F (x 0) (x 0) (x 5)
    rfl
  · change F (x 0) (x 1) (x 0) = F (x 0) (x 0) (x 1)
    unfold F; ac_rfl
  · change F (x 0) (x 1) (x 1) = F (x 0) (x 1) (x 1)
    rfl
  · change F (x 0) (x 1) (x 2) = F (x 0) (x 1) (x 2)
    rfl
  · change F (x 0) (x 1) (x 3) = F (x 0) (x 1) (x 3)
    rfl
  · change F (x 0) (x 1) (x 4) = F (x 0) (x 1) (x 4)
    rfl
  · change F (x 0) (x 1) (x 5) = F (x 0) (x 1) (x 5)
    rfl
  · change F (x 0) (x 2) (x 0) = F (x 0) (x 0) (x 2)
    unfold F; ac_rfl
  · change F (x 0) (x 2) (x 1) = F (x 0) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 0) (x 2) (x 2) = F (x 0) (x 2) (x 2)
    rfl
  · change F (x 0) (x 2) (x 3) = F (x 0) (x 2) (x 3)
    rfl
  · change F (x 0) (x 2) (x 4) = F (x 0) (x 2) (x 4)
    rfl
  · change F (x 0) (x 2) (x 5) = F (x 0) (x 1) (x 4)
    rw [e1]
  · change F (x 0) (x 3) (x 0) = F (x 0) (x 0) (x 3)
    unfold F; ac_rfl
  · change F (x 0) (x 3) (x 1) = F (x 0) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 0) (x 3) (x 2) = F (x 0) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 0) (x 3) (x 3) = F (x 0) (x 3) (x 3)
    rfl
  · change F (x 0) (x 3) (x 4) = F (x 0) (x 3) (x 4)
    rfl
  · change F (x 0) (x 3) (x 5) = F (x 0) (x 3) (x 5)
    rfl
  · change F (x 0) (x 4) (x 0) = F (x 0) (x 0) (x 4)
    unfold F; ac_rfl
  · change F (x 0) (x 4) (x 1) = F (x 0) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 0) (x 4) (x 2) = F (x 0) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 0) (x 4) (x 3) = F (x 0) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 0) (x 4) (x 4) = F (x 0) (x 4) (x 4)
    rfl
  · change F (x 0) (x 4) (x 5) = F (x 0) (x 4) (x 5)
    rfl
  · change F (x 0) (x 5) (x 0) = F (x 0) (x 0) (x 5)
    unfold F; ac_rfl
  · change F (x 0) (x 5) (x 1) = F (x 0) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 0) (x 5) (x 2) = F (x 0) (x 1) (x 4)
    rw [e1]
    unfold F; ac_rfl
  · change F (x 0) (x 5) (x 3) = F (x 0) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 0) (x 5) (x 4) = F (x 0) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 0) (x 5) (x 5) = F (x 0) (x 5) (x 5)
    rfl
  · change F (x 1) (x 0) (x 0) = F (x 0) (x 0) (x 1)
    unfold F; ac_rfl
  · change F (x 1) (x 0) (x 1) = F (x 0) (x 1) (x 1)
    unfold F; ac_rfl
  · change F (x 1) (x 0) (x 2) = F (x 0) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 1) (x 0) (x 3) = F (x 0) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 1) (x 0) (x 4) = F (x 0) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 1) (x 0) (x 5) = F (x 0) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 1) (x 1) (x 0) = F (x 0) (x 1) (x 1)
    unfold F; ac_rfl
  · change F (x 1) (x 1) (x 1) = F (x 1) (x 1) (x 1)
    rfl
  · change F (x 1) (x 1) (x 2) = F (x 1) (x 1) (x 2)
    rfl
  · change F (x 1) (x 1) (x 3) = F (x 1) (x 1) (x 3)
    rfl
  · change F (x 1) (x 1) (x 4) = F (x 1) (x 1) (x 4)
    rfl
  · change F (x 1) (x 1) (x 5) = F (x 1) (x 1) (x 5)
    rfl
  · change F (x 1) (x 2) (x 0) = F (x 0) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 1) (x 2) (x 1) = F (x 1) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 1) (x 2) (x 2) = F (x 1) (x 2) (x 2)
    rfl
  · change F (x 1) (x 2) (x 3) = F (x 1) (x 2) (x 3)
    rfl
  · change F (x 1) (x 2) (x 4) = F (x 1) (x 2) (x 4)
    rfl
  · change F (x 1) (x 2) (x 5) = F (x 1) (x 2) (x 5)
    rfl
  · change F (x 1) (x 3) (x 0) = F (x 0) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 1) (x 3) (x 1) = F (x 1) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 1) (x 3) (x 2) = F (x 1) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 1) (x 3) (x 3) = F (x 1) (x 3) (x 3)
    rfl
  · change F (x 1) (x 3) (x 4) = F (x 1) (x 3) (x 4)
    rfl
  · change F (x 1) (x 3) (x 5) = F (x 0) (x 1) (x 4)
    rw [e2]
  · change F (x 1) (x 4) (x 0) = F (x 0) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 1) (x 4) (x 1) = F (x 1) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 1) (x 4) (x 2) = F (x 1) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 1) (x 4) (x 3) = F (x 1) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 1) (x 4) (x 4) = F (x 1) (x 4) (x 4)
    rfl
  · change F (x 1) (x 4) (x 5) = F (x 1) (x 4) (x 5)
    rfl
  · change F (x 1) (x 5) (x 0) = F (x 0) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 1) (x 5) (x 1) = F (x 1) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 1) (x 5) (x 2) = F (x 1) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 1) (x 5) (x 3) = F (x 0) (x 1) (x 4)
    rw [e2]
    unfold F; ac_rfl
  · change F (x 1) (x 5) (x 4) = F (x 1) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 1) (x 5) (x 5) = F (x 1) (x 5) (x 5)
    rfl
  · change F (x 2) (x 0) (x 0) = F (x 0) (x 0) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 0) (x 1) = F (x 0) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 0) (x 2) = F (x 0) (x 2) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 0) (x 3) = F (x 0) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 2) (x 0) (x 4) = F (x 0) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 2) (x 0) (x 5) = F (x 0) (x 1) (x 4)
    rw [e1]
    unfold F; ac_rfl
  · change F (x 2) (x 1) (x 0) = F (x 0) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 1) (x 1) = F (x 1) (x 1) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 1) (x 2) = F (x 1) (x 2) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 1) (x 3) = F (x 1) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 2) (x 1) (x 4) = F (x 1) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 2) (x 1) (x 5) = F (x 1) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 2) (x 2) (x 0) = F (x 0) (x 2) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 2) (x 1) = F (x 1) (x 2) (x 2)
    unfold F; ac_rfl
  · change F (x 2) (x 2) (x 2) = F (x 2) (x 2) (x 2)
    rfl
  · change F (x 2) (x 2) (x 3) = F (x 2) (x 2) (x 3)
    rfl
  · change F (x 2) (x 2) (x 4) = F (x 2) (x 2) (x 4)
    rfl
  · change F (x 2) (x 2) (x 5) = F (x 2) (x 2) (x 5)
    rfl
  · change F (x 2) (x 3) (x 0) = F (x 0) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 2) (x 3) (x 1) = F (x 1) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 2) (x 3) (x 2) = F (x 2) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 2) (x 3) (x 3) = F (x 2) (x 3) (x 3)
    rfl
  · change F (x 2) (x 3) (x 4) = F (x 0) (x 1) (x 4)
    rw [e3]
  · change F (x 2) (x 3) (x 5) = F (x 2) (x 3) (x 5)
    rfl
  · change F (x 2) (x 4) (x 0) = F (x 0) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 2) (x 4) (x 1) = F (x 1) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 2) (x 4) (x 2) = F (x 2) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 2) (x 4) (x 3) = F (x 0) (x 1) (x 4)
    rw [e3]
    unfold F; ac_rfl
  · change F (x 2) (x 4) (x 4) = F (x 2) (x 4) (x 4)
    rfl
  · change F (x 2) (x 4) (x 5) = F (x 2) (x 4) (x 5)
    rfl
  · change F (x 2) (x 5) (x 0) = F (x 0) (x 1) (x 4)
    rw [e1]
    unfold F; ac_rfl
  · change F (x 2) (x 5) (x 1) = F (x 1) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 2) (x 5) (x 2) = F (x 2) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 2) (x 5) (x 3) = F (x 2) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 2) (x 5) (x 4) = F (x 2) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 2) (x 5) (x 5) = F (x 2) (x 5) (x 5)
    rfl
  · change F (x 3) (x 0) (x 0) = F (x 0) (x 0) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 0) (x 1) = F (x 0) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 0) (x 2) = F (x 0) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 0) (x 3) = F (x 0) (x 3) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 0) (x 4) = F (x 0) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 3) (x 0) (x 5) = F (x 0) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 3) (x 1) (x 0) = F (x 0) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 1) (x 1) = F (x 1) (x 1) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 1) (x 2) = F (x 1) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 1) (x 3) = F (x 1) (x 3) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 1) (x 4) = F (x 1) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 3) (x 1) (x 5) = F (x 0) (x 1) (x 4)
    rw [e2]
    unfold F; ac_rfl
  · change F (x 3) (x 2) (x 0) = F (x 0) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 2) (x 1) = F (x 1) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 2) (x 2) = F (x 2) (x 2) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 2) (x 3) = F (x 2) (x 3) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 2) (x 4) = F (x 0) (x 1) (x 4)
    rw [e3]
    unfold F; ac_rfl
  · change F (x 3) (x 2) (x 5) = F (x 2) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 3) (x 3) (x 0) = F (x 0) (x 3) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 3) (x 1) = F (x 1) (x 3) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 3) (x 2) = F (x 2) (x 3) (x 3)
    unfold F; ac_rfl
  · change F (x 3) (x 3) (x 3) = F (x 3) (x 3) (x 3)
    rfl
  · change F (x 3) (x 3) (x 4) = F (x 3) (x 3) (x 4)
    rfl
  · change F (x 3) (x 3) (x 5) = F (x 3) (x 3) (x 5)
    rfl
  · change F (x 3) (x 4) (x 0) = F (x 0) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 3) (x 4) (x 1) = F (x 1) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 3) (x 4) (x 2) = F (x 0) (x 1) (x 4)
    rw [e3]
    unfold F; ac_rfl
  · change F (x 3) (x 4) (x 3) = F (x 3) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 3) (x 4) (x 4) = F (x 3) (x 4) (x 4)
    rfl
  · change F (x 3) (x 4) (x 5) = F (x 3) (x 4) (x 5)
    rfl
  · change F (x 3) (x 5) (x 0) = F (x 0) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 3) (x 5) (x 1) = F (x 0) (x 1) (x 4)
    rw [e2]
    unfold F; ac_rfl
  · change F (x 3) (x 5) (x 2) = F (x 2) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 3) (x 5) (x 3) = F (x 3) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 3) (x 5) (x 4) = F (x 3) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 3) (x 5) (x 5) = F (x 3) (x 5) (x 5)
    rfl
  · change F (x 4) (x 0) (x 0) = F (x 0) (x 0) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 0) (x 1) = F (x 0) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 0) (x 2) = F (x 0) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 0) (x 3) = F (x 0) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 0) (x 4) = F (x 0) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 0) (x 5) = F (x 0) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 1) (x 0) = F (x 0) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 1) (x 1) = F (x 1) (x 1) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 1) (x 2) = F (x 1) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 1) (x 3) = F (x 1) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 1) (x 4) = F (x 1) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 1) (x 5) = F (x 1) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 2) (x 0) = F (x 0) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 2) (x 1) = F (x 1) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 2) (x 2) = F (x 2) (x 2) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 2) (x 3) = F (x 0) (x 1) (x 4)
    rw [e3]
    unfold F; ac_rfl
  · change F (x 4) (x 2) (x 4) = F (x 2) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 2) (x 5) = F (x 2) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 3) (x 0) = F (x 0) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 3) (x 1) = F (x 1) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 3) (x 2) = F (x 0) (x 1) (x 4)
    rw [e3]
    unfold F; ac_rfl
  · change F (x 4) (x 3) (x 3) = F (x 3) (x 3) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 3) (x 4) = F (x 3) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 3) (x 5) = F (x 3) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 4) (x 0) = F (x 0) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 4) (x 1) = F (x 1) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 4) (x 2) = F (x 2) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 4) (x 3) = F (x 3) (x 4) (x 4)
    unfold F; ac_rfl
  · change F (x 4) (x 4) (x 4) = F (x 4) (x 4) (x 4)
    rfl
  · change F (x 4) (x 4) (x 5) = F (x 4) (x 4) (x 5)
    rfl
  · change F (x 4) (x 5) (x 0) = F (x 0) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 5) (x 1) = F (x 1) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 5) (x 2) = F (x 2) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 5) (x 3) = F (x 3) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 5) (x 4) = F (x 4) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 4) (x 5) (x 5) = F (x 4) (x 5) (x 5)
    rfl
  · change F (x 5) (x 0) (x 0) = F (x 0) (x 0) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 0) (x 1) = F (x 0) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 0) (x 2) = F (x 0) (x 1) (x 4)
    rw [e1]
    unfold F; ac_rfl
  · change F (x 5) (x 0) (x 3) = F (x 0) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 0) (x 4) = F (x 0) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 0) (x 5) = F (x 0) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 1) (x 0) = F (x 0) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 1) (x 1) = F (x 1) (x 1) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 1) (x 2) = F (x 1) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 1) (x 3) = F (x 0) (x 1) (x 4)
    rw [e2]
    unfold F; ac_rfl
  · change F (x 5) (x 1) (x 4) = F (x 1) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 1) (x 5) = F (x 1) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 2) (x 0) = F (x 0) (x 1) (x 4)
    rw [e1]
    unfold F; ac_rfl
  · change F (x 5) (x 2) (x 1) = F (x 1) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 2) (x 2) = F (x 2) (x 2) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 2) (x 3) = F (x 2) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 2) (x 4) = F (x 2) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 2) (x 5) = F (x 2) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 3) (x 0) = F (x 0) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 3) (x 1) = F (x 0) (x 1) (x 4)
    rw [e2]
    unfold F; ac_rfl
  · change F (x 5) (x 3) (x 2) = F (x 2) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 3) (x 3) = F (x 3) (x 3) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 3) (x 4) = F (x 3) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 3) (x 5) = F (x 3) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 4) (x 0) = F (x 0) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 4) (x 1) = F (x 1) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 4) (x 2) = F (x 2) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 4) (x 3) = F (x 3) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 4) (x 4) = F (x 4) (x 4) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 4) (x 5) = F (x 4) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 5) (x 0) = F (x 0) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 5) (x 1) = F (x 1) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 5) (x 2) = F (x 2) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 5) (x 3) = F (x 3) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 5) (x 4) = F (x 4) (x 5) (x 5)
    unfold F; ac_rfl
  · change F (x 5) (x 5) (x 5) = F (x 5) (x 5) (x 5)
    rfl

end RectangularCircumradii.Pasch12
