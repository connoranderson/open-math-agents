import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c20094 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20095 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c20098 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c20102 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c20103 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c20104 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 82 ≤ m.v 132 → False := neg_trans

theorem c20105 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 82 ≤ m.v 139 → False := neg_trans

theorem c20106 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c20108 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 188 → ¬ m.v 82 ≤ m.v 188 → False := neg_trans

theorem c20120 (m : Model) : m.v 82 ≤ m.v 123 → m.v 123 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c20123 (m : Model) : m.v 82 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c20127 (m : Model) : m.v 82 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c20137 (m : Model) : m.v 82 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20146 (m : Model) : m.v 82 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c20149 (m : Model) : m.v 82 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c20161 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 11 → ¬ m.v 82 ≤ m.v 11 → False := neg_trans

theorem c20162 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20165 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 25 → ¬ m.v 82 ≤ m.v 25 → False := neg_trans

theorem c20166 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 26 → ¬ m.v 82 ≤ m.v 26 → False := neg_trans

theorem c20173 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 82 ≤ m.v 69 → False := neg_trans

theorem c20174 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c20175 (m : Model) : m.v 82 ≤ m.v 131 → m.v 131 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c20188 (m : Model) : m.v 82 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 82 ≤ m.v 13 → False := neg_trans

theorem c20191 (m : Model) : m.v 82 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 82 ≤ m.v 25 → False := neg_trans

theorem c20195 (m : Model) : m.v 82 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20199 (m : Model) : m.v 82 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c20208 (m : Model) : m.v 82 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 82 ≤ m.v 181 → False := neg_trans

theorem c20212 (m : Model) : m.v 82 ≤ m.v 139 → m.v 139 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20214 (m : Model) : m.v 82 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 82 ≤ m.v 18 → False := neg_trans

theorem c20215 (m : Model) : m.v 82 ≤ m.v 139 → m.v 139 ≤ m.v 19 → ¬ m.v 82 ≤ m.v 19 → False := neg_trans

theorem c20220 (m : Model) : m.v 82 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20232 (m : Model) : m.v 82 ≤ m.v 139 → m.v 139 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c20236 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 10 → ¬ m.v 82 ≤ m.v 10 → False := neg_trans

theorem c20237 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 82 ≤ m.v 11 → False := neg_trans

theorem c20238 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20245 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 82 ≤ m.v 41 → False := neg_trans

theorem c20251 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 82 ≤ m.v 76 → False := neg_trans

theorem c20259 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 82 ≤ m.v 181 → False := neg_trans

theorem c20260 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 82 ≤ m.v 188 → False := neg_trans

theorem c20261 (m : Model) : m.v 82 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 82 ≤ m.v 237 → False := neg_trans

theorem c20263 (m : Model) : m.v 82 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 82 ≤ m.v 11 → False := neg_trans

theorem c20269 (m : Model) : m.v 82 ≤ m.v 181 → m.v 181 ≤ m.v 34 → ¬ m.v 82 ≤ m.v 34 → False := neg_trans

theorem c20271 (m : Model) : m.v 82 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20286 (m : Model) : m.v 82 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 82 ≤ m.v 237 → False := neg_trans

theorem c20288 (m : Model) : m.v 82 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20296 (m : Model) : m.v 82 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20311 (m : Model) : m.v 82 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 82 ≤ m.v 237 → False := neg_trans

theorem c20361 (m : Model) : m.v 83 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20363 (m : Model) : m.v 83 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 83 ≤ m.v 9 → False := neg_trans

theorem c20366 (m : Model) : m.v 83 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20372 (m : Model) : m.v 83 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20373 (m : Model) : m.v 83 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c20386 (m : Model) : m.v 83 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20388 (m : Model) : m.v 83 ≤ m.v 11 → m.v 11 ≤ m.v 9 → ¬ m.v 83 ≤ m.v 9 → False := neg_trans

theorem c20410 (m : Model) : m.v 83 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20412 (m : Model) : m.v 83 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20416 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c20417 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20419 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20421 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20426 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20434 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_trans

theorem c20436 (m : Model) : m.v 83 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20439 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 9 → ¬ m.v 83 ≤ m.v 9 → False := neg_trans

theorem c20440 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 10 → ¬ m.v 83 ≤ m.v 10 → False := neg_trans

theorem c20442 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := neg_trans

theorem c20451 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20460 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20461 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 83 ≤ m.v 139 → False := neg_trans

theorem c20462 (m : Model) : m.v 83 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20472 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20473 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20474 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20476 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20481 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20483 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c20488 (m : Model) : m.v 83 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20493 (m : Model) : m.v 83 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := neg_trans

theorem c20494 (m : Model) : m.v 83 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20498 (m : Model) : m.v 83 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20499 (m : Model) : m.v 83 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20509 (m : Model) : m.v 83 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_trans

theorem c20512 (m : Model) : m.v 83 ≤ m.v 20 → m.v 20 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20522 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20523 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20524 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20526 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20527 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20528 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20529 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 75 → ¬ m.v 83 ≤ m.v 75 → False := neg_trans

theorem c20531 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20533 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c20534 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_trans

theorem c20535 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20539 (m : Model) : m.v 83 ≤ m.v 25 → m.v 25 ≤ m.v 237 → ¬ m.v 83 ≤ m.v 237 → False := neg_trans

theorem c20546 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20548 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20549 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20551 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20552 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20559 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20561 (m : Model) : m.v 83 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20572 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20573 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20574 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20576 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20577 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 83 ≤ m.v 68 → False := neg_trans

theorem c20578 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20579 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 83 ≤ m.v 75 → False := neg_trans

theorem c20584 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20586 (m : Model) : m.v 83 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20591 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 10 → ¬ m.v 83 ≤ m.v 10 → False := neg_trans

theorem c20595 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c20596 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20597 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20598 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20599 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20600 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c20601 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20602 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20603 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20604 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20605 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20607 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 83 ≤ m.v 123 → False := neg_trans

theorem c20608 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c20609 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_trans

theorem c20612 (m : Model) : m.v 83 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20618 (m : Model) : m.v 83 ≤ m.v 41 → m.v 41 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c20623 (m : Model) : m.v 83 ≤ m.v 41 → m.v 41 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20634 (m : Model) : m.v 83 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_trans

theorem c20635 (m : Model) : m.v 83 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20637 (m : Model) : m.v 83 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20643 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c20644 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := neg_trans

theorem c20645 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20646 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c20647 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20648 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20649 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20652 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20655 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20656 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20660 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 83 ≤ m.v 131 → False := neg_trans

theorem c20661 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20663 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20664 (m : Model) : m.v 83 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20671 (m : Model) : m.v 83 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c20673 (m : Model) : m.v 83 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20674 (m : Model) : m.v 83 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20676 (m : Model) : m.v 83 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20690 (m : Model) : m.v 83 ≤ m.v 67 → m.v 67 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20698 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20699 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20703 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20706 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20709 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 123 → ¬ m.v 83 ≤ m.v 123 → False := neg_trans

theorem c20710 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c20714 (m : Model) : m.v 83 ≤ m.v 68 → m.v 68 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20723 (m : Model) : m.v 83 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20724 (m : Model) : m.v 83 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20727 (m : Model) : m.v 83 ≤ m.v 69 → m.v 69 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20729 (m : Model) : m.v 83 ≤ m.v 69 → m.v 69 ≤ m.v 68 → ¬ m.v 83 ≤ m.v 68 → False := neg_trans

theorem c20730 (m : Model) : m.v 83 ≤ m.v 69 → m.v 69 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20740 (m : Model) : m.v 83 ≤ m.v 69 → m.v 69 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20764 (m : Model) : m.v 83 ≤ m.v 74 → m.v 74 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20774 (m : Model) : m.v 83 ≤ m.v 75 → m.v 75 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20775 (m : Model) : m.v 83 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20781 (m : Model) : m.v 83 ≤ m.v 75 → m.v 75 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20783 (m : Model) : m.v 83 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20791 (m : Model) : m.v 83 ≤ m.v 75 → m.v 75 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20809 (m : Model) : m.v 83 ≤ m.v 76 → m.v 76 ≤ m.v 75 → ¬ m.v 83 ≤ m.v 75 → False := neg_trans

theorem c20814 (m : Model) : m.v 83 ≤ m.v 76 → m.v 76 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20848 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c20851 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20852 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20853 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20854 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20855 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c20856 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20857 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20860 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20866 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20868 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20869 (m : Model) : m.v 83 ≤ m.v 90 → m.v 90 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20877 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20881 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20882 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20883 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 68 → ¬ m.v 83 ≤ m.v 68 → False := neg_trans

theorem c20884 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20885 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20886 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 75 → ¬ m.v 83 ≤ m.v 75 → False := neg_trans

theorem c20887 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20888 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20889 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c20891 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20892 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 139 → ¬ m.v 83 ≤ m.v 139 → False := neg_trans

theorem c20894 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c20896 (m : Model) : m.v 83 ≤ m.v 123 → m.v 123 ≤ m.v 237 → ¬ m.v 83 ≤ m.v 237 → False := neg_trans

theorem c20899 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20903 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20904 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20905 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c20907 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c20908 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 83 ≤ m.v 68 → False := neg_trans

theorem c20909 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 69 → ¬ m.v 83 ≤ m.v 69 → False := neg_trans

theorem c20911 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 83 ≤ m.v 75 → False := neg_trans

theorem c20912 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20916 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20917 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 83 ≤ m.v 139 → False := neg_trans

theorem c20918 (m : Model) : m.v 83 ≤ m.v 125 → m.v 125 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20926 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c20927 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20928 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20929 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20937 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20940 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c20941 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c20943 (m : Model) : m.v 83 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20948 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c20949 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20952 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c20954 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20956 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c20957 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20961 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c20962 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20963 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20968 (m : Model) : m.v 83 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 83 ≤ m.v 139 → False := neg_trans

theorem c20975 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c20976 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c20978 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c20979 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c20980 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c20981 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c20982 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c20987 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c20988 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c20994 (m : Model) : m.v 83 ≤ m.v 139 → m.v 139 ≤ m.v 180 → ¬ m.v 83 ≤ m.v 180 → False := neg_trans

theorem c20998 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 10 → ¬ m.v 83 ≤ m.v 10 → False := neg_trans

theorem c20999 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
