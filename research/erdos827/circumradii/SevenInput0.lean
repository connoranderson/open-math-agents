import SevenMixPerm
import SevenMixVectors
import SevenInputLemmas

/-! Guarded logarithmic constraints for the seven-magnitude certificate. -/
namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem c29483 (m : Model) : ¬ 0 < v1437 m → False := by
  intro h0
  have row := SevenLogWeights.u_lt (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))
  have denied := not_lt.mp h0
  simp only [v1437,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29484 (m : Model) : ¬ 0 < v1438 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).2
  have denied := not_lt.mp h0
  simp only [v1438,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29485 (m : Model) : ¬ 0 < v1439 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1))).1
  have denied := not_lt.mp h0
  simp only [v1439,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29486 (m : Model) : ¬ 0 < v1440 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 1) (m.ord (by decide : (0:Fin 7) < 1))).2
  have denied := not_lt.mp h0
  simp only [v1440,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29487 (m : Model) : ¬ 0 < v1441 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 1) (m.ord (by decide : (0:Fin 7) < 1))).1
  have denied := not_lt.mp h0
  simp only [v1441,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29488 (m : Model) : ¬ 0 < v1442 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 2) (m.ord (by decide : (0:Fin 7) < 1))).2
  have denied := not_lt.mp h0
  simp only [v1442,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29490 (m : Model) : ¬ 0 < v1444 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 3) (m.ord (by decide : (0:Fin 7) < 1))).2
  have denied := not_lt.mp h0
  simp only [v1444,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29491 (m : Model) : ¬ 0 < v1445 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 3) (m.ord (by decide : (0:Fin 7) < 1))).1
  have denied := not_lt.mp h0
  simp only [v1445,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29497 (m : Model) : ¬ 0 < v1451 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 0) (m.hp 6) (m.ord (by decide : (0:Fin 7) < 1))).1
  have denied := not_lt.mp h0
  simp only [v1451,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29498 (m : Model) : ¬ 0 < v1452 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 0) (m.hp 0) (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (0:Fin 7) < 1))
  have denied := not_lt.mp h0
  simp only [v1452,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29499 (m : Model) : ¬ 0 < v1453 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 0) (m.hp 1) (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (1:Fin 7) < 2))
  have denied := not_lt.mp h0
  simp only [v1453,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29500 (m : Model) : ¬ 0 < v1454 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 0) (m.hp 2) (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (2:Fin 7) < 3))
  have denied := not_lt.mp h0
  simp only [v1454,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29501 (m : Model) : ¬ 0 < v1455 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 0) (m.hp 3) (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (3:Fin 7) < 4))
  have denied := not_lt.mp h0
  simp only [v1455,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29502 (m : Model) : ¬ 0 < v1456 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 0) (m.hp 4) (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (4:Fin 7) < 5))
  have denied := not_lt.mp h0
  simp only [v1456,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29503 (m : Model) : ¬ 0 < v1457 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 0) (m.hp 5) (m.ord (by decide : (0:Fin 7) < 1)) (m.ord (by decide : (5:Fin 7) < 6))
  have denied := not_lt.mp h0
  simp only [v1457,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29504 (m : Model) : ¬ 0 < v1458 m → False := by
  intro h0
  have row := SevenLogWeights.u_lt (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))
  have denied := not_lt.mp h0
  simp only [v1458,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  linarith only [row,denied]

theorem c29505 (m : Model) : ¬ 0 < v1459 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 0) (m.ord (by decide : (1:Fin 7) < 2))).2
  have denied := not_lt.mp h0
  simp only [v1459,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29506 (m : Model) : ¬ 0 < v1460 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 0) (m.ord (by decide : (1:Fin 7) < 2))).1
  have denied := not_lt.mp h0
  simp only [v1460,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29507 (m : Model) : ¬ 0 < v1461 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).2
  have denied := not_lt.mp h0
  simp only [v1461,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29508 (m : Model) : ¬ 0 < v1462 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2))).1
  have denied := not_lt.mp h0
  simp only [v1462,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29509 (m : Model) : ¬ 0 < v1463 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 2) (m.ord (by decide : (1:Fin 7) < 2))).2
  have denied := not_lt.mp h0
  simp only [v1463,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29510 (m : Model) : ¬ 0 < v1464 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 2) (m.ord (by decide : (1:Fin 7) < 2))).1
  have denied := not_lt.mp h0
  simp only [v1464,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29512 (m : Model) : ¬ 0 < v1466 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 3) (m.ord (by decide : (1:Fin 7) < 2))).1
  have denied := not_lt.mp h0
  simp only [v1466,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29513 (m : Model) : ¬ 0 < v1467 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 4) (m.ord (by decide : (1:Fin 7) < 2))).2
  have denied := not_lt.mp h0
  simp only [v1467,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29514 (m : Model) : ¬ 0 < v1468 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 4) (m.ord (by decide : (1:Fin 7) < 2))).1
  have denied := not_lt.mp h0
  simp only [v1468,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29515 (m : Model) : ¬ 0 < v1469 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 5) (m.ord (by decide : (1:Fin 7) < 2))).2
  have denied := not_lt.mp h0
  simp only [v1469,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29518 (m : Model) : ¬ 0 < v1472 m → False := by
  intro h0
  have row := (SevenLogWeights.lipschitz (m.hp 1) (m.hp 6) (m.ord (by decide : (1:Fin 7) < 2))).1
  have denied := not_lt.mp h0
  simp only [v1472,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29519 (m : Model) : ¬ 0 < v1473 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 1) (m.hp 1) (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (1:Fin 7) < 2))
  have denied := not_lt.mp h0
  simp only [v1473,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29520 (m : Model) : ¬ 0 < v1474 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 1) (m.hp 2) (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (2:Fin 7) < 3))
  have denied := not_lt.mp h0
  simp only [v1474,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]

theorem c29521 (m : Model) : ¬ 0 < v1475 m → False := by
  intro h0
  have row := SevenLogWeights.monge (m.hp 1) (m.hp 3) (m.ord (by decide : (1:Fin 7) < 2)) (m.ord (by decide : (3:Fin 7) < 4))
  have denied := not_lt.mp h0
  simp only [v1475,Model.U,Model.W,SevenLogWeights.w_comm] at denied
  try simp only [SevenLogWeights.w_comm] at row
  linarith only [row,denied]


end RectangularCircumradii.Signed.SevenMix
