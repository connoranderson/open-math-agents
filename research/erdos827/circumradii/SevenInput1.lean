import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c29522 (m : Model) : ¬ 0 < v1476 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 1) (m.hp 4) (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (4:Fin 7) < 5))
  have denied := not_lt.mp h0
  simp only [v1476,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29523 (m : Model) : ¬ 0 < v1477 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 1) (m.hp 5) (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1477,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29524 (m : Model) : ¬ 0 < v1478 m → False := by
  intro h0
  have row := SevenLogWeights.u_lt (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3))
  have denied := not_lt.mp h0
  simp only [v1478,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29526 (m : Model) : ¬ 0 < v1480 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 0) (m.ord (by decide : (2:Fin 7) < 3))).1
  have denied := not_lt.mp h0
  simp only [v1480,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29528 (m : Model) : ¬ 0 < v1482 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 1) (m.ord (by decide : (2:Fin 7) < 3))).1
  have denied := not_lt.mp h0
  simp only [v1482,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29531 (m : Model) : ¬ 0 < v1485 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 3) (m.ord (by decide : (2:Fin 7) < 3))).2
  have denied := not_lt.mp h0
  simp only [v1485,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29532 (m : Model) : ¬ 0 < v1486 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 3) (m.ord (by decide : (2:Fin 7) < 3))).1
  have denied := not_lt.mp h0
  simp only [v1486,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29533 (m : Model) : ¬ 0 < v1487 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 4) (m.ord (by decide : (2:Fin 7) < 3))).2
  have denied := not_lt.mp h0
  simp only [v1487,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29537 (m : Model) : ¬ 0 < v1491 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 6) (m.ord (by decide : (2:Fin 7) < 3))).2
  have denied := not_lt.mp h0
  simp only [v1491,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29538 (m : Model) : ¬ 0 < v1492 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 2) (m.hp 6) (m.ord (by decide : (2:Fin 7) < 3))).1
  have denied := not_lt.mp h0
  simp only [v1492,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29539 (m : Model) : ¬ 0 < v1493 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 2) (m.hp 2) (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (2:Fin 7) < 3))
  have denied := not_lt.mp h0
  simp only [v1493,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29540 (m : Model) : ¬ 0 < v1494 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 2) (m.hp 3) (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (3:Fin 7) < 4))
  have denied := not_lt.mp h0
  simp only [v1494,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29541 (m : Model) : ¬ 0 < v1495 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 2) (m.hp 4) (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (4:Fin 7) < 5))
  have denied := not_lt.mp h0
  simp only [v1495,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29542 (m : Model) : ¬ 0 < v1496 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 2) (m.hp 5) (m.ord (by decide : (2:Fin 7) < 3)) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1496,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29543 (m : Model) : ¬ 0 < v1497 m → False := by
  intro h0
  have row := SevenLogWeights.u_lt (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))
  have denied := not_lt.mp h0
  simp only [v1497,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29544 (m : Model) : ¬ 0 < v1498 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 0) (m.ord (by decide : (3:Fin 7) < 4))).2
  have denied := not_lt.mp h0
  simp only [v1498,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29545 (m : Model) : ¬ 0 < v1499 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 0) (m.ord (by decide : (3:Fin 7) < 4))).1
  have denied := not_lt.mp h0
  simp only [v1499,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29549 (m : Model) : ¬ 0 < v1503 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 2) (m.ord (by decide : (3:Fin 7) < 4))).1
  have denied := not_lt.mp h0
  simp only [v1503,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29550 (m : Model) : ¬ 0 < v1504 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).2
  have denied := not_lt.mp h0
  simp only [v1504,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29551 (m : Model) : ¬ 0 < v1505 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4))).1
  have denied := not_lt.mp h0
  simp only [v1505,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29554 (m : Model) : ¬ 0 < v1508 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 5) (m.ord (by decide : (3:Fin 7) < 4))).2
  have denied := not_lt.mp h0
  simp only [v1508,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29556 (m : Model) : ¬ 0 < v1510 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 3) (m.hp 6) (m.ord (by decide : (3:Fin 7) < 4))).2
  have denied := not_lt.mp h0
  simp only [v1510,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29558 (m : Model) : ¬ 0 < v1512 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 3) (m.hp 3) (m.ord (by decide : (3:Fin 7) < 4)) (m.ord (by decide : (3:Fin 7) < 4))
  have denied := not_lt.mp h0
  simp only [v1512,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29559 (m : Model) : ¬ 0 < v1513 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 3) (m.hp 4) (m.ord (by decide : (3:Fin 7) < 4)) (m.ord (by decide : (4:Fin 7) < 5))
  have denied := not_lt.mp h0
  simp only [v1513,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29560 (m : Model) : ¬ 0 < v1514 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 3) (m.hp 5) (m.ord (by decide : (3:Fin 7) < 4)) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1514,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29561 (m : Model) : ¬ 0 < v1515 m → False := by
  intro h0
  have row := SevenLogWeights.u_lt (m.hp 4) (m.ord (by decide : (4:Fin 7) < 5))
  have denied := not_lt.mp h0
  simp only [v1515,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29562 (m : Model) : ¬ 0 < v1516 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 0) (m.ord (by decide : (4:Fin 7) < 5))).2
  have denied := not_lt.mp h0
  simp only [v1516,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29563 (m : Model) : ¬ 0 < v1517 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 0) (m.ord (by decide : (4:Fin 7) < 5))).1
  have denied := not_lt.mp h0
  simp only [v1517,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29565 (m : Model) : ¬ 0 < v1519 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 1) (m.ord (by decide : (4:Fin 7) < 5))).1
  have denied := not_lt.mp h0
  simp only [v1519,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29566 (m : Model) : ¬ 0 < v1520 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 4) (m.hp 2) (m.ord (by decide : (4:Fin 7) < 5))).2
  have denied := not_lt.mp h0
  simp only [v1520,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
