import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c35072 (m : Model) : 0 < v2543 m → 0 < v2509 m → 0 < v2222 m → 0 < v2188 m → 0 < v1947 m → 0 < v1923 m → 0 < v1729 m → 0 < v1573 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3145 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h6
  have a7 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h7
  have a8 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h8
  have a9 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h9
  have a10 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h10
  have a11 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h13
  have a14 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h14
  have a15 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h15
  have a16 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h16
  have a17 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h17
  have a18 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h18
  have a19 : (-m.U 2 + m.U 4) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + 2 * a1 + 4 * a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 4 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 4 * a11 + 3 * a12 + 2 * a13 + 4 * a14 + 4 * a15 + 4 * a16 + 4 * a17 + 4 * a18 + 2 * a19

theorem c35116 (m : Model) : 0 < v3162 m → 0 < v2543 m → 0 < v2226 m → 0 < v2222 m → 0 < v1923 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v2047 m → ¬ 0 < v2451 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (m.W 0 4 - m.W 2 2 - m.W 2 6 + m.W 3 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (-m.W 0 6 + m.W 2 3) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 6 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h8
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c35133 (m : Model) : 0 < v2977 m → 0 < v2931 m → 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1596 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v2213 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have a0 : 0 < (m.W 2 2 + m.W 2 3 - 2 * m.W 2 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h8
  have a9 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h9
  have a10 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h20
  have a21 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h21
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + 2 * a5 + a6 + 4 * a7 + 5 * a8 + 4 * a9 + 2 * a10 + 3 * a11 + 4 * a12 + 2 * a13 + 3 * a14 + 2 * a15 + 2 * a16 + a17 + a18 + 4 * a19 + 3 * a20 + 2 * a21

theorem c35134 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v1573 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1574 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2363 m → ¬ 0 < v2451 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 6 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h20
  have a21 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h21
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + 4 * a5 + 4 * a6 + a7 + a8 + 3 * a9 + 5 * a10 + 4 * a11 + 2 * a12 + a13 + 2 * a14 + 4 * a15 + a16 + 2 * a17 + 2 * a18 + 3 * a19 + a20 + 3 * a21

theorem c35385 (m : Model) : 0 < v2882 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1843 m → ¬ 0 < v1851 m → ¬ 0 < v2276 m → ¬ 0 < v2514 m → ¬ 0 < v3235 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 4 - m.W 3 4) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + 2 * a10 + 3 * a11 + 2 * a12 + a13 + a14 + a15 + a16 + 2 * a17

theorem c35386 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1604 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1794 m → ¬ 0 < v2076 m → ¬ 0 < v2561 m → ¬ 0 < v2573 m → ¬ 0 < v3238 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 2 5 - m.W 4 5) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 2 3 + m.W 2 5) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + a6 + 2 * a7 + 3 * a8 + 2 * a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + 2 * a17

theorem c35610 (m : Model) : 0 < v2809 m → ¬ 0 < v2049 m → ¬ 0 < v3160 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 2 - m.U 3 - m.U 4 + m.U 6) := h0
  have a1 : (m.U 0 - m.U 2 - m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h1
  have a2 : (-m.U 0 + 3 * m.U 2 - m.U 3 - 2 * m.U 4 + m.U 6) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2

theorem c35618 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v2537 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1574 m → ¬ 0 < v1717 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1851 m → ¬ 0 < v2276 m → ¬ 0 < v2394 m → ¬ 0 < v2722 m → ¬ 0 < v2775 m → ¬ 0 < v2844 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h12
  have a13 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h20
  have a21 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h21
  have a22 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h22
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 2 * a4 + 2 * a5 + a6 + a7 + 2 * a8 + 3 * a9 + 3 * a10 + 3 * a11 + a12 + 2 * a13 + a14 + 2 * a15 + 2 * a16 + a17 + a18 + 2 * a19 + 2 * a20 + a21 + a22

theorem c35929 (m : Model) : 0 < v2749 m → 0 < v2188 m → 0 < v1460 m → 0 < v1459 m → 0 < v1437 m → False := by
  intro h0 h1 h2 h3 h4
  have a0 : 0 < (-m.U 2 - m.U 3 - m.U 4 - m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h2
  have a3 : 0 < (-m.U 1 + m.U 2 + m.W 0 1 - m.W 0 2) := h3
  have a4 : 0 < (-m.U 0 + m.U 1) := h4
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 2 * a4

theorem c35956 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2106 m → 0 < v2102 m → 0 < v2068 m → 0 < v1936 m → 0 < v1921 m → 0 < v1879 m → 0 < v1869 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1530 m → 0 < v1528 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3094 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h4
  have a5 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 1 6) := h7
  have a8 : 0 < (-m.U 0 - m.U 1 - m.U 4 - m.U 6) := h8
  have a9 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h9
  have a10 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h10
  have a11 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h11
  have a12 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h12
  have a13 : 0 < (-m.U 4 + m.U 5 + m.W 4 6 - m.W 5 6) := h13
  have a14 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h14
  have a15 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h15
  have a16 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h16
  have a17 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h17
  have a18 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h18
  have a19 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h19
  have a20 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h20
  have a21 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h21
  have a22 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h22
  have a23 : (-m.U 0 + m.U 2 - m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h23
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + 2 * a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + 2 * a19 + a20 + a21 + a22 + a23

theorem c35957 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2509 m → 0 < v2222 m → 0 < v2158 m → 0 < v2148 m → 0 < v1947 m → 0 < v1923 m → 0 < v1573 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1460 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3097 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 2 6) := h4
  have a5 : 0 < (m.U 0 + m.U 2 + m.U 5 + m.U 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h8
  have a9 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h9
  have a10 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h10
  have a11 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h11
  have a12 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h12
  have a13 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h13
  have a14 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h14
  have a15 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h15
  have a16 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h16
  have a17 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h17
  have a18 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h18
  have a19 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h19
  have a20 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h20
  have a21 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h21
  have a22 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h22
  have a23 : (-m.U 1 + m.U 2 - m.U 4 + m.U 6) ≤ 0 := le_of_not_gt h23
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + 2 * a20 + a21 + a22 + a23

theorem c36448 (m : Model) : 0 < v2956 m → 0 < v2359 m → 0 < v2264 m → 0 < v2228 m → 0 < v2096 m → 0 < v2029 m → 0 < v1910 m → 0 < v1901 m → 0 < v1777 m → 0 < v1547 m → 0 < v1545 m → 0 < v1530 m → 0 < v1526 m → 0 < v1521 m → 0 < v1520 m → 0 < v1514 m → 0 < v1513 m → 0 < v1510 m → 0 < v1469 m → 0 < v1451 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.U 0 - m.U 3 - m.U 4 - m.U 5 - 2 * m.U 6) := h0
  have a1 : 0 < (m.W 1 3 - m.W 2 4) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 6 - m.W 3 4 + m.W 4 6) := h2
  have a3 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 6) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 6) := h5
  have a6 : 0 < (-m.W 0 1 + m.W 5 6) := h6
  have a7 : 0 < (m.W 0 1 + m.W 0 4 - m.W 1 6 - m.W 4 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 5) := h8
  have a9 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h9
  have a10 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h10
  have a11 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h11
  have a12 : 0 < (-m.U 4 + m.U 5 + m.W 4 5 - m.W 5 5) := h12
  have a13 : 0 < (-m.U 4 + m.U 5 - m.W 2 4 + m.W 2 5) := h13
  have a14 : 0 < (-m.U 4 + m.U 5 + m.W 2 4 - m.W 2 5) := h14
  have a15 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h15
  have a16 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h16
  have a17 : 0 < (-m.U 3 + m.U 4 + m.W 3 6 - m.W 4 6) := h17
  have a18 : 0 < (-m.U 1 + m.U 2 + m.W 1 5 - m.W 2 5) := h18
  have a19 : 0 < (-m.U 0 + m.U 1 - m.W 0 6 + m.W 1 6) := h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + 2 * a1 + 2 * a2 + 8 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 4 * a12 + a13 + a14 + 2 * a15 + 2 * a16 + 2 * a17 + 2 * a18 + 2 * a19

theorem c36449 (m : Model) : 0 < v2960 m → 0 < v2758 m → 0 < v2706 m → 0 < v2547 m → 0 < v2228 m → 0 < v2180 m → 0 < v2059 m → 0 < v2029 m → 0 < v1911 m → 0 < v1533 m → 0 < v1519 m → 0 < v1480 m → 0 < v1474 m → 0 < v1473 m → 0 < v1468 m → 0 < v1467 m → 0 < v1462 m → 0 < v1454 m → 0 < v1452 m → 0 < v1439 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (2 * m.U 0 + m.U 1 + m.U 2 + m.U 3 + m.U 6) := h0
  have a1 : 0 < (-m.W 2 4 + m.W 3 5) := h1
  have a2 : 0 < (-m.W 1 5 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 6) := h4
  have a5 : 0 < (-m.W 0 2 - m.W 0 5 + m.W 2 6 + m.W 5 6) := h5
  have a6 : 0 < (m.W 0 2 + m.W 0 6 - m.W 2 3 - m.W 3 6) := h6
  have a7 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 6) := h7
  have a8 : 0 < (m.W 0 1 - m.W 5 6) := h8
  have a9 : 0 < (-m.U 5 + m.U 6 + m.W 0 5 - m.W 0 6) := h9
  have a10 : 0 < (-m.U 4 + m.U 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (-m.U 2 + m.U 3 - m.W 0 2 + m.W 0 3) := h11
  have a12 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h12
  have a13 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h13
  have a14 : 0 < (-m.U 1 + m.U 2 - m.W 1 4 + m.W 2 4) := h14
  have a15 : 0 < (-m.U 1 + m.U 2 + m.W 1 4 - m.W 2 4) := h15
  have a16 : 0 < (-m.U 1 + m.U 2 - m.W 1 1 + m.W 1 2) := h16
  have a17 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h17
  have a18 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h18
  have a19 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + 8 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12 + 2 * a13 + a14 + a15 + 4 * a16 + 2 * a17 + 2 * a18 + 2 * a19

theorem c36714 (m : Model) : 0 < v2769 m → ¬ 0 < v3223 m → ¬ 0 < v3237 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 2 - m.U 3 - m.U 4 + m.U 5) := h0
  have a1 : (-m.U 2 - 2 * m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h1
  have a2 : (2 * m.U 2 + m.U 3 + m.U 5) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c36715 (m : Model) : 0 < v2366 m → ¬ 0 < v3221 m → ¬ 0 < v3234 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (-m.U 1 + m.U 2 + m.U 3 - m.U 4) := h0
  have a1 : (m.U 2 + 2 * m.U 3 + m.U 4) ≤ 0 := le_of_not_gt h1
  have a2 : (-m.U 1 - m.U 3 - 2 * m.U 4) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c36805 (m : Model) : 0 < v2349 m → 0 < v2348 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 4) := h0
  have a1 : 0 < (m.U 1 + m.U 2 + m.U 3 + m.U 4) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c36982 (m : Model) : 0 < v2029 m → 0 < v1948 m → 0 < v1535 m → 0 < v1534 m → 0 < v1521 m → 0 < v1520 m → 0 < v1457 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 6) := h0
  have a1 : 0 < (m.U 0 + m.U 2 + m.U 3 + m.U 4) := h1
  have a2 : 0 < (-m.U 5 + m.U 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (-m.U 5 + m.U 6 - m.W 0 5 + m.W 0 6) := h3
  have a4 : 0 < (-m.U 4 + m.U 5 - m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.U 4 + m.U 5 + m.W 2 4 - m.W 2 5) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6

theorem c37707 (m : Model) : 0 < v2543 m → 0 < v2222 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1731 m → ¬ 0 < v1916 m → ¬ 0 < v2051 m → ¬ 0 < v2274 m → ¬ 0 < v2295 m → ¬ 0 < v2933 m → ¬ 0 < v3226 m → ¬ 0 < v3619 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h7
  have a8 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 2 3 - m.W 3 4) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 2 2 - m.W 3 5) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + 3 * a5 + 2 * a6 + 2 * a7 + a8 + a9 + a10 + a11 + 2 * a12 + a13 + 2 * a14 + 2 * a15

theorem c37708 (m : Model) : 0 < v2463 m → 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1571 m → ¬ 0 < v1796 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2253 m → ¬ 0 < v2853 m → ¬ 0 < v3225 m → ¬ 0 < v3621 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 2 3 + m.W 3 4) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 3 + m.W 4 4) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + 2 * a4 + 3 * a5 + a6 + a7 + a8 + a9 + 2 * a10 + a11 + a12 + a13 + 2 * a14 + 2 * a15

theorem c38020 (m : Model) : 0 < v2543 m → 0 < v2509 m → 0 < v2449 m → 0 < v2222 m → 0 < v1573 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3161 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h1
  have a2 : 0 < (m.U 1 - m.U 2 - m.U 3 + m.U 6) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h11
  have a12 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h12
  have a13 : (-m.U 0 - 3 * m.U 2 - m.U 3 - 2 * m.U 4 - m.U 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12 + 2 * a13

theorem c38041 (m : Model) : 0 < v2977 m → 0 < v2931 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1596 m → ¬ 0 < v1794 m → ¬ 0 < v2082 m → ¬ 0 < v2370 m → ¬ 0 < v2596 m → ¬ 0 < v2682 m → ¬ 0 < v2853 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 2 2 + m.W 2 3 - 2 * m.W 2 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 3 - m.W 0 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + 2 * a1 + 6 * a2 + 2 * a3 + a4 + 4 * a5 + 3 * a6 + 6 * a7 + 4 * a8 + a9 + 3 * a10 + 4 * a11 + 3 * a12 + 2 * a13 + a14 + 3 * a15 + 2 * a16 + a17 + 4 * a18

theorem c38042 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v2537 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1574 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v2276 m → ¬ 0 < v2394 m → ¬ 0 < v2524 m → ¬ 0 < v2775 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 3 + m.W 1 4 - m.W 2 3 - m.W 2 6 + m.W 3 4 - m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + 2 * a1 + 6 * a2 + a3 + 2 * a4 + 3 * a5 + 4 * a6 + a7 + 6 * a8 + 3 * a9 + 4 * a10 + 4 * a11 + a12 + 2 * a13 + 3 * a14 + 3 * a15 + 2 * a16 + a17 + 4 * a18

theorem c38332 (m : Model) : 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1796 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2253 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → ¬ 0 < v2853 m → ¬ 0 < v3225 m → ¬ 0 < v3621 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 2 3 + m.W 3 4) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 3 + m.W 4 4) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + 3 * a4 + 2 * a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + 2 * a18 + 2 * a19

theorem c38779 (m : Model) : 0 < v3968 m → 0 < v1496 m → 0 < v1477 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have a0 : 0 < (-m.W 2 2 + m.W 2 3 - m.W 2 5 + m.W 3 5) := h0
  have a1 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h7
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7

theorem c38780 (m : Model) : 0 < v3969 m → 0 < v1531 m → 0 < v1530 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have a0 : 0 < (m.W 1 3 - m.W 1 4 + m.W 3 4 - m.W 4 4) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h7
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7

theorem c38841 (m : Model) : 0 < v3925 m → 0 < v2931 m → 0 < v2463 m → 0 < v2429 m → 0 < v2102 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v3237 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.U 1 + 3 * m.U 2 + 2 * m.U 3 + 2 * m.U 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h5
  have a6 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h6
  have a7 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h9
  have a10 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : (2 * m.U 2 + m.U 3 + m.U 5) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12 + 2 * a13

theorem c38842 (m : Model) : 0 < v3928 m → 0 < v2543 m → 0 < v2222 m → 0 < v2188 m → 0 < v1573 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3234 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (-2 * m.U 1 - 2 * m.U 3 - 3 * m.U 4 - m.U 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h11
  have a12 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h12
  have a13 : (-m.U 1 - m.U 3 - 2 * m.U 4) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12 + 2 * a13

theorem c39847 (m : Model) : 0 < v4076 m → 0 < v2102 m → 0 < v1921 m → 0 < v1903 m → 0 < v1531 m → 0 < v1530 m → ¬ 0 < v2087 m → ¬ 0 < v2213 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.W 0 4 + m.W 2 3 + m.W 3 5 - m.W 4 4) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : (-m.W 0 5 + m.W 2 4) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

theorem c40797 (m : Model) : 0 < v2068 m → ¬ 0 < v2086 m → ¬ 0 < v3035 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h0
  have a1 : (-m.U 0 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h1
  have a2 : (m.U 0 + m.U 5) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2

theorem c42579 (m : Model) : 0 < v2931 m → 0 < v2102 m → 0 < v1921 m → 0 < v1897 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1477 m → 0 < v1474 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1596 m → ¬ 0 < v1810 m → ¬ 0 < v2204 m → ¬ 0 < v2370 m → ¬ 0 < v2682 m → ¬ 0 < v2832 m → ¬ 0 < v2855 m → ¬ 0 < v3784 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 4 - m.W 2 3 + m.W 2 4 - m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 2 2 + m.W 2 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 3 * a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + 2 * a8 + 4 * a9 + 3 * a10 + a11 + a12 + 2 * a13 + a14 + 3 * a15 + a16 + a17 + 2 * a18

theorem c42580 (m : Model) : 0 < v2543 m → 0 < v2186 m → 0 < v1923 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1453 m → ¬ 0 < v1717 m → ¬ 0 < v1730 m → ¬ 0 < v1764 m → ¬ 0 < v2295 m → ¬ 0 < v2442 m → ¬ 0 < v2775 m → ¬ 0 < v2874 m → ¬ 0 < v3787 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 3 - m.W 1 4 + m.W 2 4 + m.W 2 6 - m.W 3 4 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 4 - m.W 4 4) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + a1 + a2 + 3 * a3 + 3 * a4 + 2 * a5 + a6 + a7 + 4 * a8 + 2 * a9 + a10 + a11 + a12 + 3 * a13 + a14 + 2 * a15 + a16 + a17 + 2 * a18

theorem c42795 (m : Model) : 0 < v2948 m → 0 < v1497 m → 0 < v1492 m → 0 < v1491 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (m.U 2 - m.U 4) := h0
  have a1 : 0 < (-m.U 3 + m.U 4) := h1
  have a2 : 0 < (-m.U 2 + m.U 3 - m.W 2 6 + m.W 3 6) := h2
  have a3 : 0 < (-m.U 2 + m.U 3 + m.W 2 6 - m.W 3 6) := h3
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3

theorem c43011 (m : Model) : 0 < v3782 m → 0 < v2188 m → 0 < v1989 m → 0 < v1529 m → 0 < v1528 m → False := by
  intro h0 h1 h2 h3 h4
  have a0 : 0 < (m.U 2 - m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 5) := h2
  have a3 : 0 < (-m.U 4 + m.U 5 - m.W 4 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.U 4 + m.U 5 + m.W 4 6 - m.W 5 6) := h4
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + a4

theorem c43057 (m : Model) : 0 < v2609 m → 0 < v2068 m → ¬ 0 < v1566 m → ¬ 0 < v3035 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (m.U 1 - m.U 3 - m.U 4 + m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h1
  have a2 : (-m.U 0 + m.U 1 + m.U 2 - m.U 3) ≤ 0 := le_of_not_gt h2
  have a3 : (m.U 0 + m.U 5) ≤ 0 := le_of_not_gt h3
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3

theorem c43261 (m : Model) : 0 < v2609 m → 0 < v2086 m → ¬ 0 < v1566 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 1 - m.U 3 - m.U 4 + m.U 5) := h0
  have a1 : 0 < (-m.U 0 + m.U 2 + m.U 4 - m.U 5) := h1
  have a2 : (-m.U 0 + m.U 1 + m.U 2 - m.U 3) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2


end RectangularCircumradii.Signed.SevenMix
