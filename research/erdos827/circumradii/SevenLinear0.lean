import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c32116 (m : Model) : 0 < v1946 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v2486 m → ¬ 0 < v2529 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h0
  have a1 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h1
  have a2 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : (-m.U 1 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h8
  have a9 : (m.U 1 - m.U 2 - m.U 4 + m.U 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + a7 + 2 * a8 + 2 * a9

theorem c32132 (m : Model) : 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1927 m → ¬ 0 < v2253 m → ¬ 0 < v2615 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : (-m.W 0 6 + m.W 1 5) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h5
  have a6 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h6
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6

theorem c32133 (m : Model) : 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1927 m → ¬ 0 < v2051 m → ¬ 0 < v2410 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h0
  have a1 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h1
  have a2 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h2
  have a3 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h3
  have a4 : (-m.W 0 6 + m.W 1 5) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h5
  have a6 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h6
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6

theorem c32136 (m : Model) : 0 < v2186 m → 0 < v1947 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → ¬ 0 < v2486 m → ¬ 0 < v2529 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h1
  have a2 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h2
  have a3 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : (-m.U 1 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h8
  have a9 : (m.U 1 - m.U 2 - m.U 4 + m.U 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + a7 + 2 * a8 + 2 * a9

theorem c32137 (m : Model) : 0 < v1936 m → 0 < v1897 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2086 m → ¬ 0 < v2489 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h0
  have a1 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h3
  have a4 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h6
  have a7 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h7
  have a8 : (-m.U 0 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h8
  have a9 : (m.U 1 - m.U 2 - m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9

theorem c32138 (m : Model) : 0 < v2577 m → 0 < v2549 m → 0 < v2188 m → 0 < v1937 m → 0 < v1477 m → 0 < v1476 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1460 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2246 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 1 5 + m.W 1 6 - m.W 2 5 - m.W 2 6) := h0
  have a1 : 0 < (-m.U 1 - m.U 2 - m.U 5 - m.U 6) := h1
  have a2 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h2
  have a3 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 1 4 - m.W 1 5 - m.W 2 4 + m.W 2 5) := h5
  have a6 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h14
  have a15 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h15
  have a16 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h16
  have a17 : (-m.U 0 + m.U 3 + m.U 4 - m.U 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 4 * a11 + 4 * a12 + 4 * a13 + 6 * a14 + 4 * a15 + 4 * a16 + 2 * a17

theorem c32140 (m : Model) : 0 < v2188 m → 0 < v2186 m → 0 < v1919 m → 0 < v1909 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2206 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 1 6) := h2
  have a3 : 0 < (-m.U 0 - m.U 1 - m.U 5 - m.U 6) := h3
  have a4 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h4
  have a5 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h14
  have a15 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h15
  have a16 : (-m.U 0 + m.U 3 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c32141 (m : Model) : 0 < v2429 m → 0 < v1918 m → 0 < v1908 m → 0 < v1897 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2449 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 1 6) := h1
  have a2 : 0 < (m.U 0 + m.U 1 + m.U 5 + m.U 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h4
  have a5 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h14
  have a15 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h15
  have a16 : (m.U 1 - m.U 2 - m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c32158 (m : Model) : 0 < v2429 m → 0 < v2068 m → 0 < v1936 m → 0 < v1897 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2926 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h0
  have a1 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h7
  have a8 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h8
  have a9 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h9
  have a10 : (-m.U 3 + m.U 4 + m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10

theorem c32159 (m : Model) : 0 < v2509 m → 0 < v2188 m → 0 < v2186 m → 0 < v1947 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → ¬ 0 < v1569 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h0
  have a1 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h4
  have a5 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : (m.U 0 - m.U 1 - m.U 2 + m.U 3) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + a9 + 2 * a10

theorem c32168 (m : Model) : 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1914 m → ¬ 0 < v2236 m → ¬ 0 < v2561 m → ¬ 0 < v2615 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h4
  have a5 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 4 * a1 + a2 + 3 * a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + 2 * a10 + a11 + 2 * a12

theorem c32169 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2034 m → ¬ 0 < v2410 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + 3 * a5 + 4 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12

theorem c32170 (m : Model) : 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1914 m → ¬ 0 < v2076 m → ¬ 0 < v2561 m → ¬ 0 < v2615 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h4
  have a5 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 4 * a1 + a2 + 3 * a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + 2 * a10 + a11 + a12

theorem c32171 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2410 m → ¬ 0 < v2514 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + 3 * a5 + 4 * a6 + 2 * a7 + a8 + 2 * a9 + a10 + a11 + a12

theorem c32174 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v1947 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1843 m → ¬ 0 < v2004 m → ¬ 0 < v2844 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11

theorem c32175 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1722 m → ¬ 0 < v2561 m → ¬ 0 < v2642 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11

theorem c32176 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1924 m → ¬ 0 < v2122 m → ¬ 0 < v2561 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 3 - m.W 0 4 + m.W 2 3 + m.W 2 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

theorem c32177 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1725 m → ¬ 0 < v1843 m → ¬ 0 < v1922 m → ¬ 0 < v2124 m → ¬ 0 < v2363 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 3 + m.W 0 4 - m.W 2 3 - m.W 2 6 + m.W 3 4 - m.W 3 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

theorem c32178 (m : Model) : 0 < v2842 m → 0 < v2543 m → 0 < v2537 m → 0 < v1947 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1843 m → ¬ 0 < v2004 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11

theorem c32180 (m : Model) : 0 < v2078 m → 0 < v1942 m → 0 < v1918 m → 0 < v1897 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1794 m → ¬ 0 < v2773 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have a0 : 0 < (-m.W 0 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 1 + m.W 0 5 - m.W 1 6 + m.W 5 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h5
  have a6 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h7
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7

theorem c32181 (m : Model) : 0 < v2519 m → 0 < v2186 m → 0 < v1943 m → 0 < v1919 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v2276 m → ¬ 0 < v2371 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have a0 : 0 < (m.W 1 4 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 0 1 - m.W 0 5 + m.W 1 6 - m.W 5 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h7
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7

theorem c32187 (m : Model) : 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1915 m → ¬ 0 < v2051 m → ¬ 0 < v2396 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + a4 + 2 * a5 + a6 + 2 * a7 + a8 + a9 + a10 + 2 * a11 + a12 + a13 + a14

theorem c32192 (m : Model) : 0 < v2543 m → 0 < v1514 m → 0 < v1457 m → 0 < v1455 m → ¬ 0 < v1694 m → ¬ 0 < v1924 m → ¬ 0 < v2528 m → ¬ 0 < v2563 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h3
  have a4 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + 2 * a6 + a7

theorem c32194 (m : Model) : 0 < v2463 m → 0 < v2457 m → 0 < v2439 m → 0 < v1897 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1913 m → ¬ 0 < v2253 m → ¬ 0 < v2334 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 3 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h12
  have a13 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 6 + m.W 2 4 + m.W 2 5 - m.W 2 6 + m.W 4 5) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c32195 (m : Model) : 0 < v2226 m → 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1694 m → ¬ 0 < v1915 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15

theorem c32198 (m : Model) : 0 < v2463 m → 0 < v2439 m → 0 < v1903 m → 0 < v1897 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1913 m → ¬ 0 < v2175 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 2 * a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12

theorem c32199 (m : Model) : 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v1514 m → 0 < v1496 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1890 m → ¬ 0 < v1915 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 3 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12

theorem c32208 (m : Model) : 0 < v2543 m → 0 < v1514 m → 0 < v1474 m → 0 < v1473 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1717 m → ¬ 0 < v2295 m → ¬ 0 < v2563 m → ¬ 0 < v2844 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11

theorem c32226 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1954 m → ¬ 0 < v2124 m → ¬ 0 < v2363 m → ¬ 0 < v2653 m → ¬ 0 < v2881 m → ¬ 0 < v2931 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 3 + m.W 0 4 - m.W 2 3 - m.W 2 6 + m.W 3 4 - m.W 3 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12

theorem c32227 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1573 m → ¬ 0 < v1603 m → ¬ 0 < v2011 m → ¬ 0 < v2122 m → ¬ 0 < v2761 m → ¬ 0 < v2796 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 3 - m.W 0 4 + m.W 2 3 + m.W 2 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 2 + m.W 1 3 - m.W 1 4 - m.W 1 6 + m.W 2 3 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12

theorem c32238 (m : Model) : 0 < v2882 m → 0 < v2543 m → 0 < v1514 m → 0 < v1496 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v2051 m → ¬ 0 < v2215 m → ¬ 0 < v2410 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 5 - m.W 0 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + 2 * a5 + a6 + a7 + a8 + a9 + a10

theorem c32239 (m : Model) : 0 < v2102 m → 0 < v1604 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v2011 m → ¬ 0 < v2253 m → ¬ 0 < v2450 m → ¬ 0 < v2615 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 2 5 - m.W 4 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 6 - m.W 1 6 + m.W 2 3) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + 2 * a5 + a6 + a7 + a8 + a9 + a10

theorem c32242 (m : Model) : 0 < v2543 m → 0 < v2519 m → 0 < v2226 m → 0 < v2182 m → 0 < v2176 m → 0 < v1454 m → ¬ 0 < v2154 m → ¬ 0 < v2516 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c32257 (m : Model) : 0 < v2106 m → 0 < v1918 m → 0 < v1897 m → 0 < v1595 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1495 m → ¬ 0 < v2274 m → ¬ 0 < v2370 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 2 4 + m.W 2 6 + m.W 4 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h7
  have a8 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9

theorem c32258 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2182 m → 0 < v2158 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v2154 m → ¬ 0 < v2516 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 2 * a4 + a5 + a6 + a7 + a8 + a9


end RectangularCircumradii.Signed.SevenMix
