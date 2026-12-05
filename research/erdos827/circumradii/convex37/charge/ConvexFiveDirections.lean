import Mathlib
namespace ConvexFiveDirections
noncomputable section
set_option maxHeartbeats 1000000
structure Model where
  x : Fin 10 → ℝ
  p : ℝ
  nc0 : (x 2 + x 4 - x 1 - x 5) ≠ 0
  nc1 : (x 2 + x 4 - x 0 - x 7) ≠ 0
  nc2 : (x 1 + x 5 - x 0 - x 7) ≠ 0
  nc3 : (x 1 + x 5 - x 0 - x 7) ≠ 0
  nc4 : (x 2 + x 4 - x 0 - x 7) ≠ 0
  nc5 : (x 2 + x 4 - x 1 - x 5) ≠ 0
  nc6 : (x 3 + x 4 - x 1 - x 6) ≠ 0
  nc7 : (x 3 + x 4 - x 0 - x 8) ≠ 0
  nc8 : (x 1 + x 6 - x 0 - x 8) ≠ 0
  nc9 : (x 1 + x 6 - x 0 - x 8) ≠ 0
  nc10 : (x 3 + x 4 - x 0 - x 8) ≠ 0
  nc11 : (x 3 + x 4 - x 1 - x 6) ≠ 0
  nc12 : (x 3 + x 5 - x 2 - x 6) ≠ 0
  nc13 : (x 3 + x 5 - x 0 - x 9) ≠ 0
  nc14 : (x 2 + x 6 - x 0 - x 9) ≠ 0
  nc15 : (x 2 + x 6 - x 0 - x 9) ≠ 0
  nc16 : (x 3 + x 5 - x 0 - x 9) ≠ 0
  nc17 : (x 3 + x 5 - x 2 - x 6) ≠ 0
  nc18 : (x 3 + x 7 - x 2 - x 8) ≠ 0
  nc19 : (x 3 + x 7 - x 1 - x 9) ≠ 0
  nc20 : (x 2 + x 8 - x 1 - x 9) ≠ 0
  nc21 : (x 2 + x 8 - x 1 - x 9) ≠ 0
  nc22 : (x 3 + x 7 - x 1 - x 9) ≠ 0
  nc23 : (x 3 + x 7 - x 2 - x 8) ≠ 0
  nc24 : (x 6 + x 7 - x 5 - x 8) ≠ 0
  nc25 : (x 6 + x 7 - x 4 - x 9) ≠ 0
  nc26 : (x 5 + x 8 - x 4 - x 9) ≠ 0
  nc27 : (x 5 + x 8 - x 4 - x 9) ≠ 0
  nc28 : (x 6 + x 7 - x 4 - x 9) ≠ 0
  nc29 : (x 6 + x 7 - x 5 - x 8) ≠ 0
  gap0 : 0 < (x 1 - x 0)
  gap1 : 0 < (x 4 - x 1)
  gap2 : 0 < (x 0 + p - x 4)
  gap3 : 0 < (x 2 - x 0)
  gap4 : 0 < (x 5 - x 2)
  gap5 : 0 < (x 0 + p - x 5)
  gap6 : 0 < (x 3 - x 0)
  gap7 : 0 < (x 6 - x 3)
  gap8 : 0 < (x 0 + p - x 6)
  gap9 : 0 < (x 2 - x 1)
  gap10 : 0 < (x 7 - x 2)
  gap11 : 0 < (x 1 + p - x 7)
  gap12 : 0 < (x 3 - x 1)
  gap13 : 0 < (x 8 - x 3)
  gap14 : 0 < (x 1 + p - x 8)
  gap15 : 0 < (x 3 - x 2)
  gap16 : 0 < (x 9 - x 3)
  gap17 : 0 < (x 2 + p - x 9)
  gap18 : 0 < (x 5 - x 4)
  gap19 : 0 < (x 7 - x 5)
  gap20 : 0 < (x 4 + p - x 7)
  gap21 : 0 < (x 6 - x 4)
  gap22 : 0 < (x 8 - x 6)
  gap23 : 0 < (x 4 + p - x 8)
  gap24 : 0 < (x 6 - x 5)
  gap25 : 0 < (x 9 - x 6)
  gap26 : 0 < (x 5 + p - x 9)
  gap27 : 0 < (x 8 - x 7)
  gap28 : 0 < (x 9 - x 8)
  gap29 : 0 < (x 7 + p - x 9)
variable (m : Model)
local notation "x" => m.x
local notation "p" => m.p
def witness0 : Prop :=
  (x 4 + x 5 - x 1 - x 2 - p) = 0 ∨ (x 4 + x 7 - x 0 - x 2 - p) = 0 ∨ (x 5 + x 7 - x 0 - x 1 - p) = 0 ∨ (x 1 + x 7 - x 0 - x 5 - p) = 0 ∨ (x 2 + x 7 - x 0 - x 4 - p) = 0 ∨ (x 2 + x 5 - x 1 - x 4 - p) = 0
def witness1 : Prop :=
  (x 4 + x 6 - x 1 - x 3 - p) = 0 ∨ (x 4 + x 8 - x 0 - x 3 - p) = 0 ∨ (x 6 + x 8 - x 0 - x 1 - p) = 0 ∨ (x 1 + x 8 - x 0 - x 6 - p) = 0 ∨ (x 3 + x 8 - x 0 - x 4 - p) = 0 ∨ (x 3 + x 6 - x 1 - x 4 - p) = 0
def witness2 : Prop :=
  (x 5 + x 6 - x 2 - x 3 - p) = 0 ∨ (x 5 + x 9 - x 0 - x 3 - p) = 0 ∨ (x 6 + x 9 - x 0 - x 2 - p) = 0 ∨ (x 2 + x 9 - x 0 - x 6 - p) = 0 ∨ (x 3 + x 9 - x 0 - x 5 - p) = 0 ∨ (x 3 + x 6 - x 2 - x 5 - p) = 0
def witness3 : Prop :=
  (x 7 + x 8 - x 2 - x 3 - p) = 0 ∨ (x 7 + x 9 - x 1 - x 3 - p) = 0 ∨ (x 8 + x 9 - x 1 - x 2 - p) = 0 ∨ (x 2 + x 9 - x 1 - x 8 - p) = 0 ∨ (x 3 + x 9 - x 1 - x 7 - p) = 0 ∨ (x 3 + x 8 - x 2 - x 7 - p) = 0
def witness4 : Prop :=
  (x 7 + x 8 - x 5 - x 6 - p) = 0 ∨ (x 7 + x 9 - x 4 - x 6 - p) = 0 ∨ (x 8 + x 9 - x 4 - x 5 - p) = 0 ∨ (x 5 + x 9 - x 4 - x 8 - p) = 0 ∨ (x 6 + x 9 - x 4 - x 7 - p) = 0 ∨ (x 6 + x 8 - x 5 - x 7 - p) = 0
private theorem node00 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e0, _e1]
private theorem node010 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e0, _e2]
private theorem node011 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap18, m.gap28]
private theorem node012 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap15, m.gap18, m.gap24, m.gap28]
private theorem node0130 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node0131 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap2, m.gap7, m.gap19]
private theorem node0132 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap5, m.gap15, m.gap21]
private theorem node0133 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e0, _e1, _e2, _e3]
private theorem node0134 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap24, m.gap27]
private theorem node0135 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap2, m.gap7, m.gap14, m.gap17, m.gap19]
private theorem node0140 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node01410 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap9, m.gap11, m.gap14, m.gap21]
private theorem node01411 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap7, m.gap11, m.gap17]
private theorem node01412 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node01413 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap2, m.gap5, m.gap17, m.gap29]
private theorem node01414 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap8, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node01415 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap8, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node0142 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2]
private theorem node0143 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap19, m.gap27]
private theorem node0144 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc18
  linarith only [_e0, _e1, _e2, _e3]
private theorem node0145 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap17, m.gap18, m.gap19, m.gap28]
private theorem node015 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap8, m.gap9, m.gap14, m.gap18]
private theorem node02 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 6 + x 8 - x 0 - x 1 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap3, m.gap21, m.gap22, m.gap24]
private theorem node03 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap2, m.gap9, m.gap14, m.gap24]
private theorem node040 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e0, _e2]
private theorem node04100 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap11, m.gap14, m.gap17, m.gap21]
private theorem node04101 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap11, m.gap17, m.gap24]
private theorem node04102 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node04103 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, _e4, m.gap3, m.gap20]
private theorem node04104 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap14, m.gap17, m.gap19, m.gap22]
private theorem node04105 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap8, m.gap9, m.gap14]
private theorem node0411 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e2, _e3]
private theorem node0412 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5]
private theorem node0413 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap13, m.gap14]
private theorem node04140 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap2, m.gap5, m.gap7, m.gap11, m.gap14, m.gap17]
private theorem node04141 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap11, m.gap17, m.gap24]
private theorem node04142 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node04143 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap0, m.gap5, m.gap17, m.gap22, m.gap24]
private theorem node04144 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e3, _e4]
private theorem node04145 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap8, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node0415 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e1, _e2, _e3]
private theorem node042 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap14, m.gap16, m.gap24]
private theorem node04300 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap2, m.gap5, m.gap7, m.gap11, m.gap14, m.gap17]
private theorem node04301 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node04302 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node04303 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap5, m.gap11, m.gap14, m.gap17, m.gap24]
private theorem node04304 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap5, m.gap14, m.gap17]
private theorem node04305 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e4, m.gap2, m.gap14, m.gap29]
private theorem node0431 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap2, m.gap7, m.gap19]
private theorem node0432 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap5, m.gap7, m.gap13, m.gap14]
private theorem node0433 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap22]
private theorem node04340 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap2, m.gap5, m.gap7, m.gap11, m.gap14, m.gap17]
private theorem node04341 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node04342 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node04343 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap5, m.gap11, m.gap17, m.gap24]
private theorem node04344 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e3, _e4]
private theorem node04345 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e4, m.gap2, m.gap14, m.gap29]
private theorem node0435 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap2, m.gap7, m.gap14, m.gap17, m.gap19]
private theorem node044 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  apply m.nc26
  linarith only [_e1, _e2]
private theorem node045 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap0, m.gap9, m.gap18, m.gap22]
private theorem node050 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e0, _e2]
private theorem node05100 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap5, m.gap11, m.gap14, m.gap17]
private theorem node05101 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap11, m.gap17, m.gap24]
private theorem node05102 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e1, _e3, _e4]
private theorem node05103 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, _e4, m.gap3, m.gap20]
private theorem node05104 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node05105 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap14, m.gap17, m.gap25]
private theorem node0511 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e2, _e3]
private theorem node0512 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap5, m.gap22]
private theorem node0513 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap8, m.gap13, m.gap14]
private theorem node0514 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node05150 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap11]
private theorem node05151 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap14, m.gap17, m.gap24]
private theorem node05152 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e0, _e2, _e3, _e4]
private theorem node05153 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap14, m.gap17, m.gap19]
private theorem node05154 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node05155 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e3, _e4]
private theorem node052 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap0, m.gap11, m.gap16, m.gap19]
private theorem node0530 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap11, m.gap14, m.gap17]
private theorem node0531 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8, m.gap13, m.gap14, m.gap19]
private theorem node0532 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap8, m.gap11, m.gap13, m.gap14, m.gap19]
private theorem node0533 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap22]
private theorem node0534 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node0535 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8, m.gap14, m.gap17, m.gap19, m.gap29]
private theorem node05400 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e4, m.gap11, m.gap14, m.gap16, m.gap17]
private theorem node05401 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap11, m.gap17, m.gap24]
private theorem node05402 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node05403 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap11, m.gap17]
private theorem node05404 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node05405 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap14, m.gap17, m.gap25]
private theorem node05410 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap11, m.gap14, m.gap17]
private theorem node05411 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap7, m.gap11, m.gap17]
private theorem node05412 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node05413 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap5, m.gap13, m.gap17, m.gap19, m.gap24, m.gap29]
private theorem node05414 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node05415 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap14, m.gap17, m.gap22]
private theorem node0542 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap2, m.gap13]
private theorem node0543 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap5, m.gap22]
private theorem node0544 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node0545 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap9, m.gap19, m.gap28]
private theorem node055 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap18]
private theorem node100 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc0
  linarith only [_e1, _e2]
private theorem node101 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap0, m.gap18, m.gap25]
private theorem node102 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap0, m.gap15, m.gap18, m.gap19, m.gap25]
private theorem node1030 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1031 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2]
private theorem node1032 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap15, m.gap27]
private theorem node1033 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  apply m.nc18
  linarith only [_e0, _e1, _e2, _e3]
private theorem node1034 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap15]
private theorem node1035 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap14, m.gap17]
private theorem node1040 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1041 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap8, m.gap14, m.gap18, m.gap19, m.gap22]
private theorem node1042 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap8, m.gap18, m.gap27]
private theorem node1043 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap15, m.gap22, m.gap24]
private theorem node1044 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e0, _e1, _e2, _e3]
private theorem node1045 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap0, m.gap8, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node105 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap0, m.gap8, m.gap17, m.gap18, m.gap25]
private theorem node11 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) : False := by
  apply m.nc18
  linarith only [_e0, _e1]
private theorem node12 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 6 + x 8 - x 0 - x 1 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap9, m.gap18, m.gap24, m.gap27]
private theorem node130 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap5, m.gap9, m.gap12, m.gap14]
private theorem node131 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap1, m.gap7, m.gap18, m.gap28]
private theorem node132 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap7, m.gap9, m.gap15, m.gap28]
private theorem node133 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap28]
private theorem node134 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap15, m.gap24, m.gap28]
private theorem node135 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap7, m.gap8, m.gap9, m.gap18, m.gap23]
private theorem node1400 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1401 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap9, m.gap19, m.gap25]
private theorem node1402 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap9, m.gap27, m.gap28]
private theorem node1403 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap11, m.gap17]
private theorem node1404 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap8, m.gap17, m.gap19]
private theorem node1405 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap3, m.gap8, m.gap17, m.gap19, m.gap28]
private theorem node1410 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1411 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e2, _e3]
private theorem node14120 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap1, m.gap18, m.gap24, m.gap27, m.gap28]
private theorem node14121 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap12, m.gap21, m.gap27]
private theorem node14122 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node14123 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap5, m.gap17, m.gap27]
private theorem node14124 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap17]
private theorem node14125 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap2, m.gap8, m.gap12]
private theorem node1413 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap11, m.gap13, m.gap18]
private theorem node14140 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap7, m.gap14, m.gap26]
private theorem node14141 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap0, m.gap7, m.gap17, m.gap18, m.gap27]
private theorem node14142 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node14143 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap5, m.gap17, m.gap27]
private theorem node14144 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e3, _e4]
private theorem node14145 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap8, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node1415 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap9, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node142 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap4, m.gap7, m.gap24, m.gap27, m.gap28]
private theorem node1430 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node14310 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap4, m.gap7, m.gap12, m.gap18, m.gap28]
private theorem node14311 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node14312 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node14313 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap5, m.gap17, m.gap27]
private theorem node14314 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap17]
private theorem node14315 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap8, m.gap12, m.gap14, m.gap17, m.gap18]
private theorem node14320 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap12, m.gap15, m.gap18, m.gap24, m.gap27]
private theorem node14321 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node14322 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node14323 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap5, m.gap17, m.gap27]
private theorem node14324 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap17]
private theorem node14325 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap2, m.gap4, m.gap12, m.gap26]
private theorem node1433 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap22]
private theorem node14340 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap7, m.gap14, m.gap26]
private theorem node14341 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node14342 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node14343 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap5, m.gap17, m.gap27]
private theorem node14344 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e3, _e4]
private theorem node14345 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap2, m.gap8, m.gap14, m.gap17, m.gap18]
private theorem node1435 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap17, m.gap21]
private theorem node144 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  apply m.nc26
  linarith only [_e1, _e2]
private theorem node145 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap3, m.gap18, m.gap22]
private theorem node1500 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1501 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap9, m.gap19, m.gap22, m.gap28]
private theorem node1502 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap9, m.gap11, m.gap22, m.gap25]
private theorem node1503 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap5, m.gap8, m.gap11, m.gap17, m.gap22]
private theorem node1504 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node1505 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap17, m.gap19, m.gap25, m.gap28]
private theorem node1510 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1511 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e2, _e3]
private theorem node1512 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap27]
private theorem node1513 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap11, m.gap13, m.gap18]
private theorem node1514 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node15150 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap7, m.gap8, m.gap14, m.gap17, m.gap23]
private theorem node15151 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap7, m.gap17, m.gap23]
private theorem node15152 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap19]
private theorem node15153 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap5, m.gap17]
private theorem node15154 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node15155 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e3, _e4]
private theorem node152 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap11, m.gap16]
private theorem node1530 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node1531 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8]
private theorem node1532 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8, m.gap11, m.gap27]
private theorem node1533 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap22]
private theorem node1534 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node1535 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8, m.gap14, m.gap17]
private theorem node1540 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e0, _e3]
private theorem node15410 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap9, m.gap11, m.gap28]
private theorem node15411 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap9, m.gap24, m.gap27, m.gap28]
private theorem node15412 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node15413 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap5, m.gap17, m.gap27]
private theorem node15414 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node15415 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap9, m.gap14, m.gap18]
private theorem node1542 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, m.gap8, m.gap16, m.gap27]
private theorem node1543 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap11, m.gap19, m.gap22]
private theorem node1544 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node1545 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap9, m.gap19, m.gap28]
private theorem node155 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap18]
private theorem node200 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc0
  linarith only [_e1, _e2]
private theorem node201 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e2]
private theorem node202 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap0, m.gap15, m.gap21, m.gap22, m.gap28]
private theorem node203 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap15, m.gap18, m.gap29]
private theorem node20400 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap8, m.gap14, m.gap18, m.gap26]
private theorem node20401 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap26]
private theorem node20402 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node20403 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap8, m.gap17, m.gap26]
private theorem node20404 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap18]
private theorem node20405 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc26
  linarith only [_e0, _e1, _e2, _e4]
private theorem node2041 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2042 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap0, m.gap2, m.gap8, m.gap15, m.gap18, m.gap22]
private theorem node2043 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, m.gap0, m.gap8, m.gap15, m.gap17, m.gap18, m.gap19, m.gap22]
private theorem node2044 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap19]
private theorem node2045 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap0, m.gap8, m.gap14, m.gap17, m.gap18, m.gap19]
private theorem node205 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap0, m.gap3, m.gap8, m.gap18]
private theorem node2100 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node2101 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2102 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap12, m.gap19, m.gap21, m.gap22, m.gap28]
private theorem node2103 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap2, m.gap8, m.gap15, m.gap17, m.gap19, m.gap22]
private theorem node2104 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap14, m.gap17, m.gap19, m.gap22]
private theorem node2105 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap8, m.gap17, m.gap18, m.gap19, m.gap28]
private theorem node211 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e2]
private theorem node212 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap15, m.gap18, m.gap24, m.gap28]
private theorem node2130 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node2131 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node21320 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap27, m.gap28]
private theorem node21321 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node21322 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e2, _e3, _e4]
private theorem node21323 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e1, _e4, m.gap5, m.gap15, m.gap17]
private theorem node21324 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap5, m.gap8, m.gap15]
private theorem node21325 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2133 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, m.gap15, m.gap18, m.gap29]
private theorem node21340 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap7, m.gap14, m.gap26]
private theorem node21341 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node21342 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap18, m.gap19]
private theorem node21343 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap29]
private theorem node21344 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e3, _e4]
private theorem node21345 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e1, _e3, _e4]
private theorem node21350 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap7, m.gap8, m.gap14, m.gap17, m.gap23]
private theorem node21351 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node21352 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap7, m.gap8, m.gap14, m.gap17, m.gap19]
private theorem node21353 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap5, m.gap14, m.gap17]
private theorem node21354 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap7]
private theorem node21355 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e3, _e4]
private theorem node2140 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node2141 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node21420 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap1, m.gap15, m.gap18, m.gap24, m.gap28]
private theorem node21421 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap4, m.gap9, m.gap15, m.gap24]
private theorem node21422 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node21423 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e1, _e4, m.gap5, m.gap15, m.gap17]
private theorem node21424 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap5, m.gap8, m.gap15]
private theorem node21425 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2143 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, m.gap15, m.gap18, m.gap29]
private theorem node2144 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap19]
private theorem node2145 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap9, m.gap14, m.gap18, m.gap19, m.gap28]
private theorem node215 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap8, m.gap9, m.gap14, m.gap18]
private theorem node22 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 6 + x 8 - x 0 - x 1 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap24, m.gap27]
private theorem node230 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap5, m.gap9, m.gap12, m.gap14]
private theorem node231 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e2]
private theorem node232 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap4, m.gap9, m.gap24, m.gap28]
private theorem node233 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap28]
private theorem node234 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap15, m.gap24, m.gap28]
private theorem node235 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap7, m.gap8, m.gap9, m.gap26, m.gap28]
private theorem node2400 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap19, m.gap22]
private theorem node2401 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2402 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap1, m.gap5, m.gap25]
private theorem node2403 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap8, m.gap17, m.gap19, m.gap22, m.gap23]
private theorem node2404 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap14, m.gap17, m.gap19, m.gap22]
private theorem node2405 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e0, _e1, _e2, _e3]
private theorem node241 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e2]
private theorem node24200 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc26
  linarith only [_e1, _e2, _e3, _e4]
private theorem node24201 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap28]
private theorem node24202 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node24203 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap20, m.gap23, m.gap24]
private theorem node24204 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap23]
private theorem node24205 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2421 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2422 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e2, _e3]
private theorem node2423 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap7, m.gap13, m.gap15]
private theorem node2424 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap4, m.gap7, m.gap19]
private theorem node2425 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap7, m.gap14, m.gap16, m.gap17, m.gap19, m.gap28]
private theorem node24300 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e2, _e3, _e4]
private theorem node24301 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node24302 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node24303 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap1, m.gap17, m.gap23]
private theorem node24304 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap15, m.gap17]
private theorem node24305 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2431 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node24320 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap27, m.gap28]
private theorem node24321 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node24322 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node24323 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap1, m.gap4, m.gap13, m.gap19]
private theorem node24324 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap1, m.gap10, m.gap22]
private theorem node24325 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2433 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap22]
private theorem node24340 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap7, m.gap14, m.gap26]
private theorem node24341 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node24342 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e1, _e4]
private theorem node24343 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap1]
private theorem node24344 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc6
  linarith only [_e3, _e4]
private theorem node24345 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2435 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap7, m.gap14, m.gap17, m.gap19]
private theorem node244 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  apply m.nc26
  linarith only [_e1, _e2]
private theorem node245 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap0, m.gap9, m.gap18, m.gap22]
private theorem node2500 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap19, m.gap22]
private theorem node2501 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2502 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap19, m.gap20, m.gap22, m.gap25]
private theorem node2503 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap5, m.gap15, m.gap17, m.gap22]
private theorem node2504 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node2505 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap9, m.gap14, m.gap17, m.gap19, m.gap25]
private theorem node251 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e0, _e2]
private theorem node2520 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap0, m.gap20, m.gap28]
private theorem node2521 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2522 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e2, _e3]
private theorem node2523 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap7, m.gap10, m.gap15, m.gap27]
private theorem node2524 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node2525 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap7, m.gap9, m.gap14, m.gap16, m.gap19]
private theorem node2530 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap23, m.gap26]
private theorem node2531 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node2532 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap1, m.gap4, m.gap7, m.gap10, m.gap22]
private theorem node2533 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap22]
private theorem node2534 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node25350 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap7, m.gap8, m.gap14, m.gap17, m.gap23]
private theorem node25351 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node25352 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap7, m.gap8, m.gap14, m.gap17, m.gap19]
private theorem node25353 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap5, m.gap7, m.gap14, m.gap17, m.gap19, m.gap23]
private theorem node25354 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node25355 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc12
  linarith only [_e3, _e4]
private theorem node25400 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, _e4, m.gap0, m.gap20, m.gap28]
private theorem node25401 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap0, m.gap1]
private theorem node25402 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node25403 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap1, m.gap15, m.gap17, m.gap20]
private theorem node25404 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node25405 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e0, _e1, _e3, _e4]
private theorem node2541 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc13
  linarith only [_e0, _e3]
private theorem node25420 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap4, m.gap7, m.gap11, m.gap20, m.gap28]
private theorem node25421 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap1, m.gap4, m.gap7, m.gap10, m.gap27]
private theorem node25422 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node25423 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap1, m.gap4, m.gap19, m.gap27]
private theorem node25424 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node25425 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap8, m.gap14]
private theorem node2543 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0, m.gap1, m.gap10, m.gap22]
private theorem node2544 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node2545 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap9, m.gap19, m.gap28]
private theorem node255 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap18]
private theorem node30 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap8, m.gap11, m.gap12, m.gap18]
private theorem node310 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e2, m.gap8, m.gap9, m.gap11, m.gap12]
private theorem node311 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap18, m.gap28]
private theorem node312 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap7, m.gap9, m.gap15, m.gap18, m.gap27, m.gap28]
private theorem node3130 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node31310 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e0, _e4]
private theorem node31311 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node31312 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap27]
private theorem node31313 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap5, m.gap12, m.gap26]
private theorem node31314 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap1, m.gap8, m.gap26]
private theorem node31315 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap4, m.gap8, m.gap23, m.gap26]
private theorem node31320 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e0, _e4]
private theorem node31321 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node31322 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc18
  linarith only [_e0, _e1, _e3, _e4]
private theorem node31323 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap5, m.gap8, m.gap12, m.gap17, m.gap20, m.gap27]
private theorem node31324 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap1, m.gap8, m.gap26]
private theorem node31325 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap1, m.gap8, m.gap18, m.gap23]
private theorem node3133 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap8, m.gap11, m.gap15, m.gap26, m.gap27]
private theorem node3134 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e3, m.gap7, m.gap8, m.gap26]
private theorem node3135 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e3, m.gap7, m.gap8, m.gap9, m.gap18, m.gap23]
private theorem node314 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap1, m.gap18, m.gap27, m.gap28]
private theorem node315 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap8, m.gap17, m.gap18, m.gap28]
private theorem node32 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 6 + x 8 - x 0 - x 1 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap1, m.gap18, m.gap21, m.gap27]
private theorem node33 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) : False := by
  apply m.nc24
  linarith only [_e0, _e1]
private theorem node34 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap12, m.gap18, m.gap27]
private theorem node350 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap3, m.gap8, m.gap20]
private theorem node35100 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e0, _e4]
private theorem node35101 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap8]
private theorem node35102 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap5, m.gap8, m.gap27]
private theorem node35103 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap8, m.gap17, m.gap20]
private theorem node35104 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node35105 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e4, m.gap8, m.gap23, m.gap26]
private theorem node3511 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e2, _e3]
private theorem node3512 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap1, m.gap4, m.gap7, m.gap8, m.gap20, m.gap27]
private theorem node3513 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, m.gap4, m.gap7, m.gap8, m.gap20, m.gap26, m.gap27]
private theorem node3514 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node3515 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8, m.gap17, m.gap23]
private theorem node352 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap4, m.gap16, m.gap20]
private theorem node35300 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e0, _e4]
private theorem node35301 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e2, _e4]
private theorem node35302 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap5, m.gap11]
private theorem node35303 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e3, _e4, m.gap8, m.gap17, m.gap20]
private theorem node35304 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node35305 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, _e4, m.gap8, m.gap14, m.gap23, m.gap26]
private theorem node3531 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap1, m.gap4, m.gap7, m.gap8]
private theorem node3532 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap1, m.gap4, m.gap7, m.gap8, m.gap20, m.gap27]
private theorem node3533 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap4, m.gap8, m.gap11, m.gap13, m.gap20, m.gap26, m.gap27]
private theorem node3534 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node3535 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap7, m.gap8, m.gap23, m.gap26]
private theorem node354 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap20, m.gap25]
private theorem node355 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap18]
private theorem node40 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap8, m.gap11, m.gap15]
private theorem node4100 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node4101 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap12, m.gap28]
private theorem node4102 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap12, m.gap15, m.gap27, m.gap28]
private theorem node4103 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap11, m.gap15, m.gap17]
private theorem node4104 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap8, m.gap14, m.gap15, m.gap17]
private theorem node4105 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap5, m.gap8, m.gap20, m.gap23]
private theorem node411 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap18, m.gap28]
private theorem node412 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, m.gap4, m.gap15, m.gap24, m.gap27, m.gap28]
private theorem node413 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e2]
private theorem node4140 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  apply m.nc1
  linarith only [_e1, _e3]
private theorem node41410 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap12, m.gap15, m.gap24, m.gap27, m.gap28]
private theorem node41411 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc14
  linarith only [_e0, _e4]
private theorem node41412 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node41413 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e1, _e3, _e4, m.gap5, m.gap12, m.gap29]
private theorem node41414 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap1, m.gap8, m.gap15, m.gap19, m.gap28]
private theorem node41415 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap4, m.gap8, m.gap23]
private theorem node41420 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap12, m.gap15, m.gap24, m.gap27, m.gap28]
private theorem node41421 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc14
  linarith only [_e0, _e4]
private theorem node41422 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node41423 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e1, _e4, m.gap5, m.gap15, m.gap17]
private theorem node41424 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap1, m.gap5, m.gap8, m.gap15, m.gap23]
private theorem node41425 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap4, m.gap8, m.gap23]
private theorem node4143 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap11, m.gap15]
private theorem node4144 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap5, m.gap14, m.gap15]
private theorem node4145 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap2, m.gap5, m.gap23, m.gap28]
private theorem node415 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap8, m.gap9, m.gap14, m.gap18]
private theorem node42 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 6 + x 8 - x 0 - x 1 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap1, m.gap7, m.gap15, m.gap27]
private theorem node430 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap5, m.gap9, m.gap12, m.gap14]
private theorem node431 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap4, m.gap7, m.gap9, m.gap28]
private theorem node432 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap7, m.gap9, m.gap15, m.gap28]
private theorem node433 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e2]
private theorem node434 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap15, m.gap24, m.gap28]
private theorem node435 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap7, m.gap8, m.gap9, m.gap18, m.gap23]
private theorem node44 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap15, m.gap27]
private theorem node4500 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap19, m.gap22]
private theorem node4501 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap1, m.gap5, m.gap25]
private theorem node4502 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap19, m.gap20, m.gap22, m.gap25]
private theorem node4503 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap5, m.gap15, m.gap17, m.gap22]
private theorem node4504 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node4505 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap5, m.gap8, m.gap20, m.gap23]
private theorem node45100 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e2, _e3, _e4]
private theorem node45101 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc14
  linarith only [_e0, _e4]
private theorem node45102 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap27, m.gap28]
private theorem node45103 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap20]
private theorem node45104 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node45105 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap4, m.gap8, m.gap23]
private theorem node4511 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  apply m.nc2
  linarith only [_e2, _e3]
private theorem node4512 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap19, m.gap22]
private theorem node4513 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap4, m.gap13]
private theorem node4514 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node4515 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e3, m.gap7, m.gap8, m.gap23]
private theorem node4520 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) : False := by
  linarith only [_e1, _e2, _e3, m.gap0, m.gap20, m.gap28]
private theorem node4521 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap0]
private theorem node4522 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) : False := by
  apply m.nc8
  linarith only [_e2, _e3]
private theorem node4523 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e2, _e3, m.gap0, m.gap7, m.gap13, m.gap15]
private theorem node4524 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node4525 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e3, m.gap7, m.gap8, m.gap23]
private theorem node453 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e0, _e2]
private theorem node45400 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, _e4, m.gap0, m.gap20, m.gap28]
private theorem node45401 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc14
  linarith only [_e0, _e4]
private theorem node45402 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node45403 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, _e4, m.gap17]
private theorem node45404 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node45405 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap4, m.gap8, m.gap23]
private theorem node45410 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e1, _e2, _e4, m.gap0, m.gap20, m.gap28]
private theorem node45411 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc14
  linarith only [_e0, _e4]
private theorem node45412 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node45413 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap1, m.gap15, m.gap19, m.gap24, m.gap27]
private theorem node45414 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node45415 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap4, m.gap8, m.gap23]
private theorem node45420 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 8 - x 5 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, _e4, m.gap4, m.gap7, m.gap11, m.gap20, m.gap28]
private theorem node45421 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 7 + x 9 - x 4 - x 6 - p) = 0) : False := by
  apply m.nc14
  linarith only [_e0, _e4]
private theorem node45422 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 8 + x 9 - x 4 - x 5 - p) = 0) : False := by
  apply m.nc7
  linarith only [_e2, _e4]
private theorem node45423 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 5 + x 9 - x 4 - x 8 - p) = 0) : False := by
  linarith only [_e3, _e4, m.gap1, m.gap10, m.gap22, m.gap24, m.gap27]
private theorem node45424 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 9 - x 4 - x 7 - p) = 0) : False := by
  apply m.nc19
  linarith only [_e1, _e4]
private theorem node45425 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_e4 : (x 6 + x 8 - x 5 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e4, m.gap4, m.gap8, m.gap23]
private theorem node4543 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 2 + x 9 - x 1 - x 8 - p) = 0) : False := by
  linarith only [_e0, _e1, _e2, _e3, m.gap15, m.gap24, m.gap27]
private theorem node4544 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) : False := by
  apply m.nc25
  linarith only [_e1, _e3]
private theorem node4545 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) : False := by
  linarith only [_e0, _e2, _e3, m.gap5, m.gap16, m.gap23]
private theorem node455 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 6 - x 2 - x 5 - p) = 0) : False := by
  linarith only [_e1, _e2, m.gap9, m.gap18]
private theorem node50 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap0, m.gap5, m.gap8, m.gap15]
private theorem node51 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap5, m.gap14, m.gap15]
private theorem node52 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_e1 : (x 6 + x 8 - x 0 - x 1 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap0, m.gap1, m.gap4, m.gap22, m.gap24]
private theorem node53 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap4, m.gap5, m.gap23, m.gap24]
private theorem node54 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap0, m.gap15, m.gap22, m.gap24]
private theorem node55 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) : False := by
  linarith only [_e0, _e1, m.gap15, m.gap24]
private theorem node4142 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node41420 m _e0 _e1 _e2 _e3 _e4
  · exact node41421 m _e0 _e1 _e2 _e3 _e4
  · exact node41422 m _e0 _e1 _e2 _e3 _e4
  · exact node41423 m _e0 _e1 _e2 _e3 _e4
  · exact node41424 m _e0 _e1 _e2 _e3 _e4
  · exact node41425 m _e0 _e1 _e2 _e3 _e4
private theorem node4542 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node45420 m _e0 _e1 _e2 _e3 _e4
  · exact node45421 m _e0 _e1 _e2 _e3 _e4
  · exact node45422 m _e0 _e1 _e2 _e3 _e4
  · exact node45423 m _e0 _e1 _e2 _e3 _e4
  · exact node45424 m _e0 _e1 _e2 _e3 _e4
  · exact node45425 m _e0 _e1 _e2 _e3 _e4
private theorem node2535 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node25350 m _e0 _e1 _e2 _e3 _e4
  · exact node25351 m _e0 _e1 _e2 _e3 _e4
  · exact node25352 m _e0 _e1 _e2 _e3 _e4
  · exact node25353 m _e0 _e1 _e2 _e3 _e4
  · exact node25354 m _e0 _e1 _e2 _e3 _e4
  · exact node25355 m _e0 _e1 _e2 _e3 _e4
private theorem node1432 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node14320 m _e0 _e1 _e2 _e3 _e4
  · exact node14321 m _e0 _e1 _e2 _e3 _e4
  · exact node14322 m _e0 _e1 _e2 _e3 _e4
  · exact node14323 m _e0 _e1 _e2 _e3 _e4
  · exact node14324 m _e0 _e1 _e2 _e3 _e4
  · exact node14325 m _e0 _e1 _e2 _e3 _e4
private theorem node1515 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node15150 m _e0 _e1 _e2 _e3 _e4
  · exact node15151 m _e0 _e1 _e2 _e3 _e4
  · exact node15152 m _e0 _e1 _e2 _e3 _e4
  · exact node15153 m _e0 _e1 _e2 _e3 _e4
  · exact node15154 m _e0 _e1 _e2 _e3 _e4
  · exact node15155 m _e0 _e1 _e2 _e3 _e4
private theorem node4540 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node45400 m _e0 _e1 _e2 _e3 _e4
  · exact node45401 m _e0 _e1 _e2 _e3 _e4
  · exact node45402 m _e0 _e1 _e2 _e3 _e4
  · exact node45403 m _e0 _e1 _e2 _e3 _e4
  · exact node45404 m _e0 _e1 _e2 _e3 _e4
  · exact node45405 m _e0 _e1 _e2 _e3 _e4
private theorem node0414 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node04140 m _e0 _e1 _e2 _e3 _e4
  · exact node04141 m _e0 _e1 _e2 _e3 _e4
  · exact node04142 m _e0 _e1 _e2 _e3 _e4
  · exact node04143 m _e0 _e1 _e2 _e3 _e4
  · exact node04144 m _e0 _e1 _e2 _e3 _e4
  · exact node04145 m _e0 _e1 _e2 _e3 _e4
private theorem node1431 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node14310 m _e0 _e1 _e2 _e3 _e4
  · exact node14311 m _e0 _e1 _e2 _e3 _e4
  · exact node14312 m _e0 _e1 _e2 _e3 _e4
  · exact node14313 m _e0 _e1 _e2 _e3 _e4
  · exact node14314 m _e0 _e1 _e2 _e3 _e4
  · exact node14315 m _e0 _e1 _e2 _e3 _e4
private theorem node0141 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node01410 m _e0 _e1 _e2 _e3 _e4
  · exact node01411 m _e0 _e1 _e2 _e3 _e4
  · exact node01412 m _e0 _e1 _e2 _e3 _e4
  · exact node01413 m _e0 _e1 _e2 _e3 _e4
  · exact node01414 m _e0 _e1 _e2 _e3 _e4
  · exact node01415 m _e0 _e1 _e2 _e3 _e4
private theorem node2434 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node24340 m _e0 _e1 _e2 _e3 _e4
  · exact node24341 m _e0 _e1 _e2 _e3 _e4
  · exact node24342 m _e0 _e1 _e2 _e3 _e4
  · exact node24343 m _e0 _e1 _e2 _e3 _e4
  · exact node24344 m _e0 _e1 _e2 _e3 _e4
  · exact node24345 m _e0 _e1 _e2 _e3 _e4
private theorem node0430 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node04300 m _e0 _e1 _e2 _e3 _e4
  · exact node04301 m _e0 _e1 _e2 _e3 _e4
  · exact node04302 m _e0 _e1 _e2 _e3 _e4
  · exact node04303 m _e0 _e1 _e2 _e3 _e4
  · exact node04304 m _e0 _e1 _e2 _e3 _e4
  · exact node04305 m _e0 _e1 _e2 _e3 _e4
private theorem node2132 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node21320 m _e0 _e1 _e2 _e3 _e4
  · exact node21321 m _e0 _e1 _e2 _e3 _e4
  · exact node21322 m _e0 _e1 _e2 _e3 _e4
  · exact node21323 m _e0 _e1 _e2 _e3 _e4
  · exact node21324 m _e0 _e1 _e2 _e3 _e4
  · exact node21325 m _e0 _e1 _e2 _e3 _e4
private theorem node1414 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node14140 m _e0 _e1 _e2 _e3 _e4
  · exact node14141 m _e0 _e1 _e2 _e3 _e4
  · exact node14142 m _e0 _e1 _e2 _e3 _e4
  · exact node14143 m _e0 _e1 _e2 _e3 _e4
  · exact node14144 m _e0 _e1 _e2 _e3 _e4
  · exact node14145 m _e0 _e1 _e2 _e3 _e4
private theorem node0410 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node04100 m _e0 _e1 _e2 _e3 _e4
  · exact node04101 m _e0 _e1 _e2 _e3 _e4
  · exact node04102 m _e0 _e1 _e2 _e3 _e4
  · exact node04103 m _e0 _e1 _e2 _e3 _e4
  · exact node04104 m _e0 _e1 _e2 _e3 _e4
  · exact node04105 m _e0 _e1 _e2 _e3 _e4
private theorem node2142 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node21420 m _e0 _e1 _e2 _e3 _e4
  · exact node21421 m _e0 _e1 _e2 _e3 _e4
  · exact node21422 m _e0 _e1 _e2 _e3 _e4
  · exact node21423 m _e0 _e1 _e2 _e3 _e4
  · exact node21424 m _e0 _e1 _e2 _e3 _e4
  · exact node21425 m _e0 _e1 _e2 _e3 _e4
private theorem node3132 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node31320 m _e0 _e1 _e2 _e3 _e4
  · exact node31321 m _e0 _e1 _e2 _e3 _e4
  · exact node31322 m _e0 _e1 _e2 _e3 _e4
  · exact node31323 m _e0 _e1 _e2 _e3 _e4
  · exact node31324 m _e0 _e1 _e2 _e3 _e4
  · exact node31325 m _e0 _e1 _e2 _e3 _e4
private theorem node2420 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node24200 m _e0 _e1 _e2 _e3 _e4
  · exact node24201 m _e0 _e1 _e2 _e3 _e4
  · exact node24202 m _e0 _e1 _e2 _e3 _e4
  · exact node24203 m _e0 _e1 _e2 _e3 _e4
  · exact node24204 m _e0 _e1 _e2 _e3 _e4
  · exact node24205 m _e0 _e1 _e2 _e3 _e4
private theorem node1434 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node14340 m _e0 _e1 _e2 _e3 _e4
  · exact node14341 m _e0 _e1 _e2 _e3 _e4
  · exact node14342 m _e0 _e1 _e2 _e3 _e4
  · exact node14343 m _e0 _e1 _e2 _e3 _e4
  · exact node14344 m _e0 _e1 _e2 _e3 _e4
  · exact node14345 m _e0 _e1 _e2 _e3 _e4
private theorem node2432 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node24320 m _e0 _e1 _e2 _e3 _e4
  · exact node24321 m _e0 _e1 _e2 _e3 _e4
  · exact node24322 m _e0 _e1 _e2 _e3 _e4
  · exact node24323 m _e0 _e1 _e2 _e3 _e4
  · exact node24324 m _e0 _e1 _e2 _e3 _e4
  · exact node24325 m _e0 _e1 _e2 _e3 _e4
private theorem node3131 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node31310 m _e0 _e1 _e2 _e3 _e4
  · exact node31311 m _e0 _e1 _e2 _e3 _e4
  · exact node31312 m _e0 _e1 _e2 _e3 _e4
  · exact node31313 m _e0 _e1 _e2 _e3 _e4
  · exact node31314 m _e0 _e1 _e2 _e3 _e4
  · exact node31315 m _e0 _e1 _e2 _e3 _e4
private theorem node1541 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node15410 m _e0 _e1 _e2 _e3 _e4
  · exact node15411 m _e0 _e1 _e2 _e3 _e4
  · exact node15412 m _e0 _e1 _e2 _e3 _e4
  · exact node15413 m _e0 _e1 _e2 _e3 _e4
  · exact node15414 m _e0 _e1 _e2 _e3 _e4
  · exact node15415 m _e0 _e1 _e2 _e3 _e4
private theorem node1412 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node14120 m _e0 _e1 _e2 _e3 _e4
  · exact node14121 m _e0 _e1 _e2 _e3 _e4
  · exact node14122 m _e0 _e1 _e2 _e3 _e4
  · exact node14123 m _e0 _e1 _e2 _e3 _e4
  · exact node14124 m _e0 _e1 _e2 _e3 _e4
  · exact node14125 m _e0 _e1 _e2 _e3 _e4
private theorem node0434 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node04340 m _e0 _e1 _e2 _e3 _e4
  · exact node04341 m _e0 _e1 _e2 _e3 _e4
  · exact node04342 m _e0 _e1 _e2 _e3 _e4
  · exact node04343 m _e0 _e1 _e2 _e3 _e4
  · exact node04344 m _e0 _e1 _e2 _e3 _e4
  · exact node04345 m _e0 _e1 _e2 _e3 _e4
private theorem node2040 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node20400 m _e0 _e1 _e2 _e3 _e4
  · exact node20401 m _e0 _e1 _e2 _e3 _e4
  · exact node20402 m _e0 _e1 _e2 _e3 _e4
  · exact node20403 m _e0 _e1 _e2 _e3 _e4
  · exact node20404 m _e0 _e1 _e2 _e3 _e4
  · exact node20405 m _e0 _e1 _e2 _e3 _e4
private theorem node0515 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node05150 m _e0 _e1 _e2 _e3 _e4
  · exact node05151 m _e0 _e1 _e2 _e3 _e4
  · exact node05152 m _e0 _e1 _e2 _e3 _e4
  · exact node05153 m _e0 _e1 _e2 _e3 _e4
  · exact node05154 m _e0 _e1 _e2 _e3 _e4
  · exact node05155 m _e0 _e1 _e2 _e3 _e4
private theorem node4510 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node45100 m _e0 _e1 _e2 _e3 _e4
  · exact node45101 m _e0 _e1 _e2 _e3 _e4
  · exact node45102 m _e0 _e1 _e2 _e3 _e4
  · exact node45103 m _e0 _e1 _e2 _e3 _e4
  · exact node45104 m _e0 _e1 _e2 _e3 _e4
  · exact node45105 m _e0 _e1 _e2 _e3 _e4
private theorem node0541 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node05410 m _e0 _e1 _e2 _e3 _e4
  · exact node05411 m _e0 _e1 _e2 _e3 _e4
  · exact node05412 m _e0 _e1 _e2 _e3 _e4
  · exact node05413 m _e0 _e1 _e2 _e3 _e4
  · exact node05414 m _e0 _e1 _e2 _e3 _e4
  · exact node05415 m _e0 _e1 _e2 _e3 _e4
private theorem node0540 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node05400 m _e0 _e1 _e2 _e3 _e4
  · exact node05401 m _e0 _e1 _e2 _e3 _e4
  · exact node05402 m _e0 _e1 _e2 _e3 _e4
  · exact node05403 m _e0 _e1 _e2 _e3 _e4
  · exact node05404 m _e0 _e1 _e2 _e3 _e4
  · exact node05405 m _e0 _e1 _e2 _e3 _e4
private theorem node2134 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 9 - x 1 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node21340 m _e0 _e1 _e2 _e3 _e4
  · exact node21341 m _e0 _e1 _e2 _e3 _e4
  · exact node21342 m _e0 _e1 _e2 _e3 _e4
  · exact node21343 m _e0 _e1 _e2 _e3 _e4
  · exact node21344 m _e0 _e1 _e2 _e3 _e4
  · exact node21345 m _e0 _e1 _e2 _e3 _e4
private theorem node3510 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node35100 m _e0 _e1 _e2 _e3 _e4
  · exact node35101 m _e0 _e1 _e2 _e3 _e4
  · exact node35102 m _e0 _e1 _e2 _e3 _e4
  · exact node35103 m _e0 _e1 _e2 _e3 _e4
  · exact node35104 m _e0 _e1 _e2 _e3 _e4
  · exact node35105 m _e0 _e1 _e2 _e3 _e4
private theorem node3530 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node35300 m _e0 _e1 _e2 _e3 _e4
  · exact node35301 m _e0 _e1 _e2 _e3 _e4
  · exact node35302 m _e0 _e1 _e2 _e3 _e4
  · exact node35303 m _e0 _e1 _e2 _e3 _e4
  · exact node35304 m _e0 _e1 _e2 _e3 _e4
  · exact node35305 m _e0 _e1 _e2 _e3 _e4
private theorem node4141 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node41410 m _e0 _e1 _e2 _e3 _e4
  · exact node41411 m _e0 _e1 _e2 _e3 _e4
  · exact node41412 m _e0 _e1 _e2 _e3 _e4
  · exact node41413 m _e0 _e1 _e2 _e3 _e4
  · exact node41414 m _e0 _e1 _e2 _e3 _e4
  · exact node41415 m _e0 _e1 _e2 _e3 _e4
private theorem node0510 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node05100 m _e0 _e1 _e2 _e3 _e4
  · exact node05101 m _e0 _e1 _e2 _e3 _e4
  · exact node05102 m _e0 _e1 _e2 _e3 _e4
  · exact node05103 m _e0 _e1 _e2 _e3 _e4
  · exact node05104 m _e0 _e1 _e2 _e3 _e4
  · exact node05105 m _e0 _e1 _e2 _e3 _e4
private theorem node2540 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node25400 m _e0 _e1 _e2 _e3 _e4
  · exact node25401 m _e0 _e1 _e2 _e3 _e4
  · exact node25402 m _e0 _e1 _e2 _e3 _e4
  · exact node25403 m _e0 _e1 _e2 _e3 _e4
  · exact node25404 m _e0 _e1 _e2 _e3 _e4
  · exact node25405 m _e0 _e1 _e2 _e3 _e4
private theorem node2135 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 3 + x 8 - x 2 - x 7 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node21350 m _e0 _e1 _e2 _e3 _e4
  · exact node21351 m _e0 _e1 _e2 _e3 _e4
  · exact node21352 m _e0 _e1 _e2 _e3 _e4
  · exact node21353 m _e0 _e1 _e2 _e3 _e4
  · exact node21354 m _e0 _e1 _e2 _e3 _e4
  · exact node21355 m _e0 _e1 _e2 _e3 _e4
private theorem node2542 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 8 + x 9 - x 1 - x 2 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node25420 m _e0 _e1 _e2 _e3 _e4
  · exact node25421 m _e0 _e1 _e2 _e3 _e4
  · exact node25422 m _e0 _e1 _e2 _e3 _e4
  · exact node25423 m _e0 _e1 _e2 _e3 _e4
  · exact node25424 m _e0 _e1 _e2 _e3 _e4
  · exact node25425 m _e0 _e1 _e2 _e3 _e4
private theorem node4541 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_e3 : (x 7 + x 9 - x 1 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node45410 m _e0 _e1 _e2 _e3 _e4
  · exact node45411 m _e0 _e1 _e2 _e3 _e4
  · exact node45412 m _e0 _e1 _e2 _e3 _e4
  · exact node45413 m _e0 _e1 _e2 _e3 _e4
  · exact node45414 m _e0 _e1 _e2 _e3 _e4
  · exact node45415 m _e0 _e1 _e2 _e3 _e4
private theorem node2430 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_e3 : (x 7 + x 8 - x 2 - x 3 - p) = 0) (_h4 : witness4 m) : False := by
  rcases _h4 with _e4 | _e4 | _e4 | _e4 | _e4 | _e4
  · exact node24300 m _e0 _e1 _e2 _e3 _e4
  · exact node24301 m _e0 _e1 _e2 _e3 _e4
  · exact node24302 m _e0 _e1 _e2 _e3 _e4
  · exact node24303 m _e0 _e1 _e2 _e3 _e4
  · exact node24304 m _e0 _e1 _e2 _e3 _e4
  · exact node24305 m _e0 _e1 _e2 _e3 _e4
private theorem node150 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1500 m _e0 _e1 _e2 _e3
  · exact node1501 m _e0 _e1 _e2 _e3
  · exact node1502 m _e0 _e1 _e2 _e3
  · exact node1503 m _e0 _e1 _e2 _e3
  · exact node1504 m _e0 _e1 _e2 _e3
  · exact node1505 m _e0 _e1 _e2 _e3
private theorem node254 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2540 m _e0 _e1 _e2 _e3 _h4
  · exact node2541 m _e0 _e1 _e2 _e3
  · exact node2542 m _e0 _e1 _e2 _e3 _h4
  · exact node2543 m _e0 _e1 _e2 _e3
  · exact node2544 m _e0 _e1 _e2 _e3
  · exact node2545 m _e0 _e1 _e2 _e3
private theorem node141 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1410 m _e0 _e1 _e2 _e3
  · exact node1411 m _e0 _e1 _e2 _e3
  · exact node1412 m _e0 _e1 _e2 _e3 _h4
  · exact node1413 m _e0 _e1 _e2 _e3
  · exact node1414 m _e0 _e1 _e2 _e3 _h4
  · exact node1415 m _e0 _e1 _e2 _e3
private theorem node214 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2140 m _e0 _e1 _e2 _e3
  · exact node2141 m _e0 _e1 _e2 _e3
  · exact node2142 m _e0 _e1 _e2 _e3 _h4
  · exact node2143 m _e0 _e1 _e2 _e3
  · exact node2144 m _e0 _e1 _e2 _e3
  · exact node2145 m _e0 _e1 _e2 _e3
private theorem node353 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node3530 m _e0 _e1 _e2 _e3 _h4
  · exact node3531 m _e0 _e1 _e2 _e3
  · exact node3532 m _e0 _e1 _e2 _e3
  · exact node3533 m _e0 _e1 _e2 _e3
  · exact node3534 m _e0 _e1 _e2 _e3
  · exact node3535 m _e0 _e1 _e2 _e3
private theorem node204 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2040 m _e0 _e1 _e2 _e3 _h4
  · exact node2041 m _e0 _e1 _e2 _e3
  · exact node2042 m _e0 _e1 _e2 _e3
  · exact node2043 m _e0 _e1 _e2 _e3
  · exact node2044 m _e0 _e1 _e2 _e3
  · exact node2045 m _e0 _e1 _e2 _e3
private theorem node043 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0430 m _e0 _e1 _e2 _e3 _h4
  · exact node0431 m _e0 _e1 _e2 _e3
  · exact node0432 m _e0 _e1 _e2 _e3
  · exact node0433 m _e0 _e1 _e2 _e3
  · exact node0434 m _e0 _e1 _e2 _e3 _h4
  · exact node0435 m _e0 _e1 _e2 _e3
private theorem node213 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2130 m _e0 _e1 _e2 _e3
  · exact node2131 m _e0 _e1 _e2 _e3
  · exact node2132 m _e0 _e1 _e2 _e3 _h4
  · exact node2133 m _e0 _e1 _e2 _e3
  · exact node2134 m _e0 _e1 _e2 _e3 _h4
  · exact node2135 m _e0 _e1 _e2 _e3 _h4
private theorem node103 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1030 m _e0 _e1 _e2 _e3
  · exact node1031 m _e0 _e1 _e2 _e3
  · exact node1032 m _e0 _e1 _e2 _e3
  · exact node1033 m _e0 _e1 _e2 _e3
  · exact node1034 m _e0 _e1 _e2 _e3
  · exact node1035 m _e0 _e1 _e2 _e3
private theorem node151 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1510 m _e0 _e1 _e2 _e3
  · exact node1511 m _e0 _e1 _e2 _e3
  · exact node1512 m _e0 _e1 _e2 _e3
  · exact node1513 m _e0 _e1 _e2 _e3
  · exact node1514 m _e0 _e1 _e2 _e3
  · exact node1515 m _e0 _e1 _e2 _e3 _h4
private theorem node414 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node4140 m _e0 _e1 _e2 _e3
  · exact node4141 m _e0 _e1 _e2 _e3 _h4
  · exact node4142 m _e0 _e1 _e2 _e3 _h4
  · exact node4143 m _e0 _e1 _e2 _e3
  · exact node4144 m _e0 _e1 _e2 _e3
  · exact node4145 m _e0 _e1 _e2 _e3
private theorem node053 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0530 m _e0 _e1 _e2 _e3
  · exact node0531 m _e0 _e1 _e2 _e3
  · exact node0532 m _e0 _e1 _e2 _e3
  · exact node0533 m _e0 _e1 _e2 _e3
  · exact node0534 m _e0 _e1 _e2 _e3
  · exact node0535 m _e0 _e1 _e2 _e3
private theorem node410 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node4100 m _e0 _e1 _e2 _e3
  · exact node4101 m _e0 _e1 _e2 _e3
  · exact node4102 m _e0 _e1 _e2 _e3
  · exact node4103 m _e0 _e1 _e2 _e3
  · exact node4104 m _e0 _e1 _e2 _e3
  · exact node4105 m _e0 _e1 _e2 _e3
private theorem node014 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0140 m _e0 _e1 _e2 _e3
  · exact node0141 m _e0 _e1 _e2 _e3 _h4
  · exact node0142 m _e0 _e1 _e2 _e3
  · exact node0143 m _e0 _e1 _e2 _e3
  · exact node0144 m _e0 _e1 _e2 _e3
  · exact node0145 m _e0 _e1 _e2 _e3
private theorem node313 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node3130 m _e0 _e1 _e2 _e3
  · exact node3131 m _e0 _e1 _e2 _e3 _h4
  · exact node3132 m _e0 _e1 _e2 _e3 _h4
  · exact node3133 m _e0 _e1 _e2 _e3
  · exact node3134 m _e0 _e1 _e2 _e3
  · exact node3135 m _e0 _e1 _e2 _e3
private theorem node243 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2430 m _e0 _e1 _e2 _e3 _h4
  · exact node2431 m _e0 _e1 _e2 _e3
  · exact node2432 m _e0 _e1 _e2 _e3 _h4
  · exact node2433 m _e0 _e1 _e2 _e3
  · exact node2434 m _e0 _e1 _e2 _e3 _h4
  · exact node2435 m _e0 _e1 _e2 _e3
private theorem node041 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0410 m _e0 _e1 _e2 _e3 _h4
  · exact node0411 m _e0 _e1 _e2 _e3
  · exact node0412 m _e0 _e1 _e2 _e3
  · exact node0413 m _e0 _e1 _e2 _e3
  · exact node0414 m _e0 _e1 _e2 _e3 _h4
  · exact node0415 m _e0 _e1 _e2 _e3
private theorem node154 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1540 m _e0 _e1 _e2 _e3
  · exact node1541 m _e0 _e1 _e2 _e3 _h4
  · exact node1542 m _e0 _e1 _e2 _e3
  · exact node1543 m _e0 _e1 _e2 _e3
  · exact node1544 m _e0 _e1 _e2 _e3
  · exact node1545 m _e0 _e1 _e2 _e3
private theorem node450 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node4500 m _e0 _e1 _e2 _e3
  · exact node4501 m _e0 _e1 _e2 _e3
  · exact node4502 m _e0 _e1 _e2 _e3
  · exact node4503 m _e0 _e1 _e2 _e3
  · exact node4504 m _e0 _e1 _e2 _e3
  · exact node4505 m _e0 _e1 _e2 _e3
private theorem node013 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0130 m _e0 _e1 _e2 _e3
  · exact node0131 m _e0 _e1 _e2 _e3
  · exact node0132 m _e0 _e1 _e2 _e3
  · exact node0133 m _e0 _e1 _e2 _e3
  · exact node0134 m _e0 _e1 _e2 _e3
  · exact node0135 m _e0 _e1 _e2 _e3
private theorem node104 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1040 m _e0 _e1 _e2 _e3
  · exact node1041 m _e0 _e1 _e2 _e3
  · exact node1042 m _e0 _e1 _e2 _e3
  · exact node1043 m _e0 _e1 _e2 _e3
  · exact node1044 m _e0 _e1 _e2 _e3
  · exact node1045 m _e0 _e1 _e2 _e3
private theorem node253 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2530 m _e0 _e1 _e2 _e3
  · exact node2531 m _e0 _e1 _e2 _e3
  · exact node2532 m _e0 _e1 _e2 _e3
  · exact node2533 m _e0 _e1 _e2 _e3
  · exact node2534 m _e0 _e1 _e2 _e3
  · exact node2535 m _e0 _e1 _e2 _e3 _h4
private theorem node351 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node3510 m _e0 _e1 _e2 _e3 _h4
  · exact node3511 m _e0 _e1 _e2 _e3
  · exact node3512 m _e0 _e1 _e2 _e3
  · exact node3513 m _e0 _e1 _e2 _e3
  · exact node3514 m _e0 _e1 _e2 _e3
  · exact node3515 m _e0 _e1 _e2 _e3
private theorem node051 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0510 m _e0 _e1 _e2 _e3 _h4
  · exact node0511 m _e0 _e1 _e2 _e3
  · exact node0512 m _e0 _e1 _e2 _e3
  · exact node0513 m _e0 _e1 _e2 _e3
  · exact node0514 m _e0 _e1 _e2 _e3
  · exact node0515 m _e0 _e1 _e2 _e3 _h4
private theorem node140 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1400 m _e0 _e1 _e2 _e3
  · exact node1401 m _e0 _e1 _e2 _e3
  · exact node1402 m _e0 _e1 _e2 _e3
  · exact node1403 m _e0 _e1 _e2 _e3
  · exact node1404 m _e0 _e1 _e2 _e3
  · exact node1405 m _e0 _e1 _e2 _e3
private theorem node143 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1430 m _e0 _e1 _e2 _e3
  · exact node1431 m _e0 _e1 _e2 _e3 _h4
  · exact node1432 m _e0 _e1 _e2 _e3 _h4
  · exact node1433 m _e0 _e1 _e2 _e3
  · exact node1434 m _e0 _e1 _e2 _e3 _h4
  · exact node1435 m _e0 _e1 _e2 _e3
private theorem node242 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2420 m _e0 _e1 _e2 _e3 _h4
  · exact node2421 m _e0 _e1 _e2 _e3
  · exact node2422 m _e0 _e1 _e2 _e3
  · exact node2423 m _e0 _e1 _e2 _e3
  · exact node2424 m _e0 _e1 _e2 _e3
  · exact node2425 m _e0 _e1 _e2 _e3
private theorem node250 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2500 m _e0 _e1 _e2 _e3
  · exact node2501 m _e0 _e1 _e2 _e3
  · exact node2502 m _e0 _e1 _e2 _e3
  · exact node2503 m _e0 _e1 _e2 _e3
  · exact node2504 m _e0 _e1 _e2 _e3
  · exact node2505 m _e0 _e1 _e2 _e3
private theorem node240 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2400 m _e0 _e1 _e2 _e3
  · exact node2401 m _e0 _e1 _e2 _e3
  · exact node2402 m _e0 _e1 _e2 _e3
  · exact node2403 m _e0 _e1 _e2 _e3
  · exact node2404 m _e0 _e1 _e2 _e3
  · exact node2405 m _e0 _e1 _e2 _e3
private theorem node054 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node0540 m _e0 _e1 _e2 _e3 _h4
  · exact node0541 m _e0 _e1 _e2 _e3 _h4
  · exact node0542 m _e0 _e1 _e2 _e3
  · exact node0543 m _e0 _e1 _e2 _e3
  · exact node0544 m _e0 _e1 _e2 _e3
  · exact node0545 m _e0 _e1 _e2 _e3
private theorem node452 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node4520 m _e0 _e1 _e2 _e3
  · exact node4521 m _e0 _e1 _e2 _e3
  · exact node4522 m _e0 _e1 _e2 _e3
  · exact node4523 m _e0 _e1 _e2 _e3
  · exact node4524 m _e0 _e1 _e2 _e3
  · exact node4525 m _e0 _e1 _e2 _e3
private theorem node153 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 2 + x 9 - x 0 - x 6 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node1530 m _e0 _e1 _e2 _e3
  · exact node1531 m _e0 _e1 _e2 _e3
  · exact node1532 m _e0 _e1 _e2 _e3
  · exact node1533 m _e0 _e1 _e2 _e3
  · exact node1534 m _e0 _e1 _e2 _e3
  · exact node1535 m _e0 _e1 _e2 _e3
private theorem node451 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 5 + x 9 - x 0 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node4510 m _e0 _e1 _e2 _e3 _h4
  · exact node4511 m _e0 _e1 _e2 _e3
  · exact node4512 m _e0 _e1 _e2 _e3
  · exact node4513 m _e0 _e1 _e2 _e3
  · exact node4514 m _e0 _e1 _e2 _e3
  · exact node4515 m _e0 _e1 _e2 _e3
private theorem node252 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 6 + x 9 - x 0 - x 2 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2520 m _e0 _e1 _e2 _e3
  · exact node2521 m _e0 _e1 _e2 _e3
  · exact node2522 m _e0 _e1 _e2 _e3
  · exact node2523 m _e0 _e1 _e2 _e3
  · exact node2524 m _e0 _e1 _e2 _e3
  · exact node2525 m _e0 _e1 _e2 _e3
private theorem node454 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_e2 : (x 3 + x 9 - x 0 - x 5 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node4540 m _e0 _e1 _e2 _e3 _h4
  · exact node4541 m _e0 _e1 _e2 _e3 _h4
  · exact node4542 m _e0 _e1 _e2 _e3 _h4
  · exact node4543 m _e0 _e1 _e2 _e3
  · exact node4544 m _e0 _e1 _e2 _e3
  · exact node4545 m _e0 _e1 _e2 _e3
private theorem node210 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_e2 : (x 5 + x 6 - x 2 - x 3 - p) = 0) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h3 with _e3 | _e3 | _e3 | _e3 | _e3 | _e3
  · exact node2100 m _e0 _e1 _e2 _e3
  · exact node2101 m _e0 _e1 _e2 _e3
  · exact node2102 m _e0 _e1 _e2 _e3
  · exact node2103 m _e0 _e1 _e2 _e3
  · exact node2104 m _e0 _e1 _e2 _e3
  · exact node2105 m _e0 _e1 _e2 _e3
private theorem node24 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node240 m _e0 _e1 _e2 _h3 _h4
  · exact node241 m _e0 _e1 _e2
  · exact node242 m _e0 _e1 _e2 _h3 _h4
  · exact node243 m _e0 _e1 _e2 _h3 _h4
  · exact node244 m _e0 _e1 _e2
  · exact node245 m _e0 _e1 _e2
private theorem node10 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node100 m _e0 _e1 _e2
  · exact node101 m _e0 _e1 _e2
  · exact node102 m _e0 _e1 _e2
  · exact node103 m _e0 _e1 _e2 _h3 _h4
  · exact node104 m _e0 _e1 _e2 _h3 _h4
  · exact node105 m _e0 _e1 _e2
private theorem node01 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node010 m _e0 _e1 _e2
  · exact node011 m _e0 _e1 _e2
  · exact node012 m _e0 _e1 _e2
  · exact node013 m _e0 _e1 _e2 _h3 _h4
  · exact node014 m _e0 _e1 _e2 _h3 _h4
  · exact node015 m _e0 _e1 _e2
private theorem node25 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node250 m _e0 _e1 _e2 _h3 _h4
  · exact node251 m _e0 _e1 _e2
  · exact node252 m _e0 _e1 _e2 _h3 _h4
  · exact node253 m _e0 _e1 _e2 _h3 _h4
  · exact node254 m _e0 _e1 _e2 _h3 _h4
  · exact node255 m _e0 _e1 _e2
private theorem node13 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node130 m _e0 _e1 _e2
  · exact node131 m _e0 _e1 _e2
  · exact node132 m _e0 _e1 _e2
  · exact node133 m _e0 _e1 _e2
  · exact node134 m _e0 _e1 _e2
  · exact node135 m _e0 _e1 _e2
private theorem node35 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node350 m _e0 _e1 _e2
  · exact node351 m _e0 _e1 _e2 _h3 _h4
  · exact node352 m _e0 _e1 _e2
  · exact node353 m _e0 _e1 _e2 _h3 _h4
  · exact node354 m _e0 _e1 _e2
  · exact node355 m _e0 _e1 _e2
private theorem node41 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node410 m _e0 _e1 _e2 _h3 _h4
  · exact node411 m _e0 _e1 _e2
  · exact node412 m _e0 _e1 _e2
  · exact node413 m _e0 _e1 _e2
  · exact node414 m _e0 _e1 _e2 _h3 _h4
  · exact node415 m _e0 _e1 _e2
private theorem node31 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node310 m _e0 _e1 _e2
  · exact node311 m _e0 _e1 _e2
  · exact node312 m _e0 _e1 _e2
  · exact node313 m _e0 _e1 _e2 _h3 _h4
  · exact node314 m _e0 _e1 _e2
  · exact node315 m _e0 _e1 _e2
private theorem node21 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 8 - x 0 - x 3 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node210 m _e0 _e1 _e2 _h3 _h4
  · exact node211 m _e0 _e1 _e2
  · exact node212 m _e0 _e1 _e2
  · exact node213 m _e0 _e1 _e2 _h3 _h4
  · exact node214 m _e0 _e1 _e2 _h3 _h4
  · exact node215 m _e0 _e1 _e2
private theorem node15 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node150 m _e0 _e1 _e2 _h3 _h4
  · exact node151 m _e0 _e1 _e2 _h3 _h4
  · exact node152 m _e0 _e1 _e2
  · exact node153 m _e0 _e1 _e2 _h3 _h4
  · exact node154 m _e0 _e1 _e2 _h3 _h4
  · exact node155 m _e0 _e1 _e2
private theorem node45 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node450 m _e0 _e1 _e2 _h3 _h4
  · exact node451 m _e0 _e1 _e2 _h3 _h4
  · exact node452 m _e0 _e1 _e2 _h3 _h4
  · exact node453 m _e0 _e1 _e2
  · exact node454 m _e0 _e1 _e2 _h3 _h4
  · exact node455 m _e0 _e1 _e2
private theorem node05 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 6 - x 1 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node050 m _e0 _e1 _e2
  · exact node051 m _e0 _e1 _e2 _h3 _h4
  · exact node052 m _e0 _e1 _e2
  · exact node053 m _e0 _e1 _e2 _h3 _h4
  · exact node054 m _e0 _e1 _e2 _h3 _h4
  · exact node055 m _e0 _e1 _e2
private theorem node04 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node040 m _e0 _e1 _e2
  · exact node041 m _e0 _e1 _e2 _h3 _h4
  · exact node042 m _e0 _e1 _e2
  · exact node043 m _e0 _e1 _e2 _h3 _h4
  · exact node044 m _e0 _e1 _e2
  · exact node045 m _e0 _e1 _e2
private theorem node14 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_e1 : (x 3 + x 8 - x 0 - x 4 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node140 m _e0 _e1 _e2 _h3 _h4
  · exact node141 m _e0 _e1 _e2 _h3 _h4
  · exact node142 m _e0 _e1 _e2
  · exact node143 m _e0 _e1 _e2 _h3 _h4
  · exact node144 m _e0 _e1 _e2
  · exact node145 m _e0 _e1 _e2
private theorem node23 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node230 m _e0 _e1 _e2
  · exact node231 m _e0 _e1 _e2
  · exact node232 m _e0 _e1 _e2
  · exact node233 m _e0 _e1 _e2
  · exact node234 m _e0 _e1 _e2
  · exact node235 m _e0 _e1 _e2
private theorem node20 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_e1 : (x 4 + x 6 - x 1 - x 3 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node200 m _e0 _e1 _e2
  · exact node201 m _e0 _e1 _e2
  · exact node202 m _e0 _e1 _e2
  · exact node203 m _e0 _e1 _e2
  · exact node204 m _e0 _e1 _e2 _h3 _h4
  · exact node205 m _e0 _e1 _e2
private theorem node43 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_e1 : (x 1 + x 8 - x 0 - x 6 - p) = 0) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h2 with _e2 | _e2 | _e2 | _e2 | _e2 | _e2
  · exact node430 m _e0 _e1 _e2
  · exact node431 m _e0 _e1 _e2
  · exact node432 m _e0 _e1 _e2
  · exact node433 m _e0 _e1 _e2
  · exact node434 m _e0 _e1 _e2
  · exact node435 m _e0 _e1 _e2
private theorem node4 (_e0 : (x 2 + x 7 - x 0 - x 4 - p) = 0) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h1 with _e1 | _e1 | _e1 | _e1 | _e1 | _e1
  · exact node40 m _e0 _e1
  · exact node41 m _e0 _e1 _h2 _h3 _h4
  · exact node42 m _e0 _e1
  · exact node43 m _e0 _e1 _h2 _h3 _h4
  · exact node44 m _e0 _e1
  · exact node45 m _e0 _e1 _h2 _h3 _h4
private theorem node3 (_e0 : (x 1 + x 7 - x 0 - x 5 - p) = 0) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h1 with _e1 | _e1 | _e1 | _e1 | _e1 | _e1
  · exact node30 m _e0 _e1
  · exact node31 m _e0 _e1 _h2 _h3 _h4
  · exact node32 m _e0 _e1
  · exact node33 m _e0 _e1
  · exact node34 m _e0 _e1
  · exact node35 m _e0 _e1 _h2 _h3 _h4
private theorem node5 (_e0 : (x 2 + x 5 - x 1 - x 4 - p) = 0) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h1 with _e1 | _e1 | _e1 | _e1 | _e1 | _e1
  · exact node50 m _e0 _e1
  · exact node51 m _e0 _e1
  · exact node52 m _e0 _e1
  · exact node53 m _e0 _e1
  · exact node54 m _e0 _e1
  · exact node55 m _e0 _e1
private theorem node1 (_e0 : (x 4 + x 7 - x 0 - x 2 - p) = 0) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h1 with _e1 | _e1 | _e1 | _e1 | _e1 | _e1
  · exact node10 m _e0 _e1 _h2 _h3 _h4
  · exact node11 m _e0 _e1
  · exact node12 m _e0 _e1
  · exact node13 m _e0 _e1 _h2 _h3 _h4
  · exact node14 m _e0 _e1 _h2 _h3 _h4
  · exact node15 m _e0 _e1 _h2 _h3 _h4
private theorem node2 (_e0 : (x 5 + x 7 - x 0 - x 1 - p) = 0) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h1 with _e1 | _e1 | _e1 | _e1 | _e1 | _e1
  · exact node20 m _e0 _e1 _h2 _h3 _h4
  · exact node21 m _e0 _e1 _h2 _h3 _h4
  · exact node22 m _e0 _e1
  · exact node23 m _e0 _e1 _h2 _h3 _h4
  · exact node24 m _e0 _e1 _h2 _h3 _h4
  · exact node25 m _e0 _e1 _h2 _h3 _h4
private theorem node0 (_e0 : (x 4 + x 5 - x 1 - x 2 - p) = 0) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h1 with _e1 | _e1 | _e1 | _e1 | _e1 | _e1
  · exact node00 m _e0 _e1
  · exact node01 m _e0 _e1 _h2 _h3 _h4
  · exact node02 m _e0 _e1
  · exact node03 m _e0 _e1
  · exact node04 m _e0 _e1 _h2 _h3 _h4
  · exact node05 m _e0 _e1 _h2 _h3 _h4
private theorem nodeRoot  (_h0 : witness0 m) (_h1 : witness1 m) (_h2 : witness2 m) (_h3 : witness3 m) (_h4 : witness4 m) : False := by
  rcases _h0 with _e0 | _e0 | _e0 | _e0 | _e0 | _e0
  · exact node0 m _e0 _h1 _h2 _h3 _h4
  · exact node1 m _e0 _h1 _h2 _h3 _h4
  · exact node2 m _e0 _h1 _h2 _h3 _h4
  · exact node3 m _e0 _h1 _h2 _h3 _h4
  · exact node4 m _e0 _h1 _h2 _h3 _h4
  · exact node5 m _e0 _h1 _h2 _h3 _h4
theorem good_quartet (m : Model) : ¬(witness0 m ∧ witness1 m ∧ witness2 m ∧ witness3 m ∧ witness4 m) :=
  fun ⟨h0,h1,h2,h3,h4⟩ => nodeRoot m h0 h1 h2 h3 h4
end
end ConvexFiveDirections
#print axioms ConvexFiveDirections.good_quartet
