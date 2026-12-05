import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c67445 (m : Model) : 0 < v5153 m → 0 < v2543 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v1694 m → ¬ 0 < v1730 m → ¬ 0 < v1764 m → ¬ 0 < v1925 m → ¬ 0 < v2051 m → ¬ 0 < v2295 m → ¬ 0 < v2562 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 2 2 + m.W 2 3 - m.W 2 6 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h4
  have a5 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 3 - m.W 1 5 + m.W 2 3 + m.W 2 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c67498 (m : Model) : 0 < v3559 m → 0 < v2748 m → 0 < v2029 m → 0 < v1532 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (m.U 0 - m.U 4) := h0
  have a1 : 0 < (m.U 2 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 6) := h2
  have a3 : 0 < (-m.U 5 + m.U 6) := h3
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3

theorem c67663 (m : Model) : 0 < v5085 m → 0 < v2664 m → 0 < v2469 m → 0 < v2429 m → 0 < v2266 m → 0 < v2262 m → 0 < v2226 m → 0 < v2188 m → 0 < v1907 m → 0 < v1787 m → 0 < v1577 m → 0 < v1542 m → 0 < v1541 m → 0 < v1522 m → 0 < v1519 m → 0 < v1508 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (4 * m.U 2 - 2 * m.U 3 - m.U 5 - m.U 6) := h0
  have a1 : 0 < (-m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 4 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 5) := h2
  have a3 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 6 - m.W 3 4 + m.W 3 6) := h4
  have a5 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 6 + m.W 4 6) := h5
  have a6 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 5 + m.W 1 3 - m.W 1 5) := h9
  have a10 : 0 < (m.W 0 2 + m.W 0 3 - m.W 1 2 - m.W 1 3) := h10
  have a11 : 0 < (-m.U 5 + m.U 6 - m.W 4 5 + m.W 4 6) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 + m.W 4 5 - m.W 4 6) := h12
  have a13 : 0 < (-m.U 4 + m.U 5 + m.W 3 4 - m.W 3 5) := h13
  have a14 : 0 < (-m.U 4 + m.U 5 - m.W 1 4 + m.W 1 5) := h14
  have a15 : 0 < (-m.U 3 + m.U 4 + m.W 3 5 - m.W 4 5) := h15
  have a16 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h16
  have a17 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h17
  have a18 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h18
  have a19 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 6 * a2 + 2 * a3 + a4 + a5 + a6 + 8 * a7 + a8 + a9 + 4 * a10 + a11 + 3 * a12 + 3 * a13 + a14 + 2 * a15 + 4 * a16 + 8 * a17 + 8 * a18 + 8 * a19

theorem c68556 (m : Model) : 0 < v4202 m → 0 < v2744 m → 0 < v2429 m → 0 < v2188 m → 0 < v2078 m → 0 < v1944 m → 0 < v1907 m → 0 < v1839 m → 0 < v1831 m → 0 < v1547 m → 0 < v1545 m → 0 < v1544 m → 0 < v1526 m → 0 < v1469 m → 0 < v1452 m → 0 < v1440 m → 0 < v1439 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (2 * m.U 0 - m.U 5 - m.U 6) := h0
  have a1 : 0 < (-m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 5 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h2
  have a3 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 1 + m.W 0 6 - m.W 1 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 1 5) := h7
  have a8 : 0 < (m.W 0 1 - m.W 4 5) := h8
  have a9 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h9
  have a10 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h10
  have a11 : 0 < (-m.U 5 + m.U 6 - m.W 5 5 + m.W 5 6) := h11
  have a12 : 0 < (-m.U 4 + m.U 5 + m.W 4 5 - m.W 5 5) := h12
  have a13 : 0 < (-m.U 1 + m.U 2 + m.W 1 5 - m.W 2 5) := h13
  have a14 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h14
  have a15 : 0 < (-m.U 0 + m.U 1 + m.W 0 1 - m.W 1 1) := h15
  have a16 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 4 * a2 + 4 * a3 + 4 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 5 * a9 + 5 * a10 + a11 + 4 * a12 + 4 * a13 + 4 * a14 + 4 * a15 + 4 * a16

theorem c68557 (m : Model) : 0 < v4204 m → 0 < v2558 m → 0 < v2550 m → 0 < v2519 m → 0 < v2429 m → 0 < v2188 m → 0 < v2176 m → 0 < v1939 m → 0 < v1659 m → 0 < v1547 m → 0 < v1545 m → 0 < v1544 m → 0 < v1519 m → 0 < v1462 m → 0 < v1452 m → 0 < v1440 m → 0 < v1439 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.U 0 + m.U 1 - 2 * m.U 6) := h0
  have a1 : 0 < (-m.W 1 5 + m.W 2 6) := h1
  have a2 : 0 < (-m.W 1 2 + m.W 5 6) := h2
  have a3 : 0 < (m.W 1 4 - m.W 2 6) := h3
  have a4 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h4
  have a5 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 1 + m.W 0 6 - m.W 1 5 - m.W 5 6) := h7
  have a8 : 0 < (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 2 5) := h8
  have a9 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h9
  have a10 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h10
  have a11 : 0 < (-m.U 5 + m.U 6 - m.W 5 5 + m.W 5 6) := h11
  have a12 : 0 < (-m.U 4 + m.U 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (-m.U 1 + m.U 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h14
  have a15 : 0 < (-m.U 0 + m.U 1 + m.W 0 1 - m.W 1 1) := h15
  have a16 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 4 * a3 + 4 * a4 + 4 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 4 * a9 + 4 * a10 + 4 * a11 + 4 * a12 + 4 * a13 + 5 * a14 + a15 + 5 * a16

theorem c68623 (m : Model) : 0 < v2846 m → 0 < v1929 m → ¬ 0 < v1569 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h0
  have a1 : 0 < (m.U 0 - m.U 1 - m.U 5 + m.U 6) := h1
  have a2 : (m.U 0 - m.U 1 - m.U 2 + m.U 3) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c68624 (m : Model) : 0 < v1926 m → 0 < v1729 m → ¬ 0 < v2926 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (-m.U 0 + m.U 1 + m.U 5 - m.U 6) := h0
  have a1 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h1
  have a2 : (-m.U 3 + m.U 4 + m.U 5 - m.U 6) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c69172 (m : Model) : 0 < v5086 m → 0 < v2769 m → 0 < v2186 m → 0 < v1947 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → ¬ 0 < v3223 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-4 * m.U 2 - 2 * m.U 3 - m.U 5 - m.U 6) := h0
  have a1 : 0 < (m.U 2 - m.U 3 - m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h4
  have a5 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : (-m.U 2 - 2 * m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 4 * a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + a9 + 4 * a10

theorem c72467 (m : Model) : 0 < v1514 m → 0 < v1513 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1574 m → ¬ 0 < v1692 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1954 m → ¬ 0 < v2276 m → ¬ 0 < v2363 m → ¬ 0 < v2408 m → ¬ 0 < v2768 m → ¬ 0 < v3787 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h2
  have a3 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h3
  have a4 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 2 5 - m.W 3 4) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 4 - m.W 4 4) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c72468 (m : Model) : 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1454 m → ¬ 0 < v1794 m → ¬ 0 < v2332 m → ¬ 0 < v2368 m → ¬ 0 < v2561 m → ¬ 0 < v2608 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → ¬ 0 < v2796 m → ¬ 0 < v2934 m → ¬ 0 < v3784 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h3
  have a4 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 2 + m.W 0 6 - m.W 2 4 - m.W 2 5 + m.W 2 6 - m.W 4 5) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 1 5 - m.W 3 4) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 2 + m.W 1 3 - m.W 1 4 - m.W 1 6 + m.W 2 3 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 2 2 + m.W 2 5) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c73625 (m : Model) : 0 < v1966 m → ¬ 0 < v1566 m → ¬ 0 < v2606 m → ¬ 0 < v4074 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (-m.U 0 + m.U 2 + m.U 3 - m.U 4) := h0
  have a1 : (-m.U 0 + m.U 1 + m.U 2 - m.U 3) ≤ 0 := le_of_not_gt h1
  have a2 : (-m.U 1 + m.U 3 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h2
  have a3 : (-m.U 0 + m.U 2 + 2 * m.U 3 - 3 * m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h3
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3

theorem c74952 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v2537 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1851 m → ¬ 0 < v2775 m → ¬ 0 < v2927 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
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
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + 3 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12 + 2 * a13 + 2 * a14 + 2 * a15

theorem c74953 (m : Model) : 0 < v2977 m → 0 < v2931 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1567 m → ¬ 0 < v2370 m → ¬ 0 < v2561 m → ¬ 0 < v2573 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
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
  have a11 : (-m.W 0 3 + m.W 1 2) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 3 * a9 + 2 * a10 + 2 * a11 + 2 * a12 + 2 * a13 + 2 * a14 + 2 * a15

theorem c78712 (m : Model) : 0 < v3095 m → 0 < v2188 m → 0 < v1549 m → 0 < v1452 m → 0 < v1440 m → 0 < v1439 m → False := by
  intro h0 h1 h2 h3 h4 h5
  have a0 : 0 < (m.U 0 + m.U 2 - m.U 4 - m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.U 0 - m.U 1 - m.U 2 - m.U 3) := h2
  have a3 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h3
  have a4 : 0 < (-m.U 0 + m.U 1 + m.W 0 1 - m.W 1 1) := h4
  have a5 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h5
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + a4 + a5

theorem c78777 (m : Model) : 0 < v2980 m → 0 < v2537 m → 0 < v2186 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1764 m → ¬ 0 < v2775 m → ¬ 0 < v2874 m → ¬ 0 < v2927 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + 3 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12

theorem c79121 (m : Model) : 0 < v3785 m → 0 < v2383 m → 0 < v1987 m → 0 < v1505 m → 0 < v1499 m → 0 < v1486 m → 0 < v1482 m → 0 < v1464 m → 0 < v1463 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (m.U 1 - m.U 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 4 - m.W 3 4) := h1
  have a2 : 0 < (m.W 0 3 - m.W 0 4 + m.W 2 3 - m.W 2 4) := h2
  have a3 : 0 < (-m.U 3 + m.U 4 - m.W 3 3 + m.W 3 4) := h3
  have a4 : 0 < (-m.U 3 + m.U 4 - m.W 0 3 + m.W 0 4) := h4
  have a5 : 0 < (-m.U 2 + m.U 3 - m.W 2 3 + m.W 3 3) := h5
  have a6 : 0 < (-m.U 2 + m.U 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : 0 < (-m.U 1 + m.U 2 - m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (-m.U 1 + m.U 2 + m.W 1 2 - m.W 2 2) := h8
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c79122 (m : Model) : 0 < v3782 m → 0 < v2816 m → 0 < v2782 m → 0 < v1525 m → 0 < v1524 m → 0 < v1508 m → 0 < v1504 m → 0 < v1491 m → 0 < v1485 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (m.U 2 - m.U 5) := h0
  have a1 : 0 < (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 6) := h1
  have a2 : 0 < (-m.W 2 3 + m.W 2 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.U 4 + m.U 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (-m.U 4 + m.U 5 + m.W 4 4 - m.W 4 5) := h4
  have a5 : 0 < (-m.U 3 + m.U 4 + m.W 3 5 - m.W 4 5) := h5
  have a6 : 0 < (-m.U 3 + m.U 4 + m.W 3 3 - m.W 3 4) := h6
  have a7 : 0 < (-m.U 2 + m.U 3 + m.W 2 6 - m.W 3 6) := h7
  have a8 : 0 < (-m.U 2 + m.U 3 + m.W 2 3 - m.W 3 3) := h8
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c79495 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v1947 m → 0 < v1573 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1574 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1851 m → ¬ 0 < v2276 m → ¬ 0 < v2363 m → ¬ 0 < v2394 m → ¬ 0 < v2564 m → ¬ 0 < v2653 m → ¬ 0 < v2775 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h20
  have a21 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h21
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + 2 * a5 + 5 * a6 + 4 * a7 + 4 * a8 + 5 * a9 + 4 * a10 + 2 * a11 + a12 + 4 * a13 + 3 * a14 + a15 + a16 + 3 * a17 + 2 * a18 + a19 + a20 + a21

theorem c79499 (m : Model) : 0 < v2978 m → 0 < v2788 m → 0 < v2509 m → 0 < v2429 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (2 * m.U 1 - m.U 3 - m.U 4) := h0
  have a1 : 0 < (m.U 2 + m.U 3 + m.U 4 + m.U 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h2
  have a3 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h3
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3

theorem c79500 (m : Model) : 0 < v2975 m → 0 < v2188 m → 0 < v2068 m → 0 < v1949 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (m.U 2 + m.U 3 - 2 * m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h2
  have a3 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 4) := h3
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3

theorem c80262 (m : Model) : 0 < v3926 m → 0 < v3096 m → 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1496 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v2213 m → ¬ 0 < v2561 m → ¬ 0 < v2573 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.W 1 3 + m.W 2 3 - 2 * m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 0 + m.W 2 2 - m.W 4 4 + m.W 5 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h12
  have a13 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + 2 * a6 + 2 * a7 + a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + 2 * a14 + 2 * a15 + a16 + a17 + 2 * a18 + 2 * a19 + a20

theorem c81349 (m : Model) : 0 < v3783 m → 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2102 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v3237 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (3 * m.U 2 + m.U 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h3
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
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12 + 2 * a13

theorem c81350 (m : Model) : 0 < v3786 m → 0 < v2543 m → 0 < v2222 m → 0 < v1729 m → 0 < v1573 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3234 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (-m.U 1 - 3 * m.U 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h3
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

theorem c81724 (m : Model) : 0 < v3929 m → 0 < v3099 m → 0 < v2543 m → 0 < v1923 m → 0 < v1573 m → 0 < v1547 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v2042 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2451 m → ¬ 0 < v2844 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 3 5) := h0
  have a1 : 0 < (m.W 1 1 - m.W 2 2 + m.W 4 4 - m.W 6 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h9
  have a10 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h13
  have a14 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h14
  have a15 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h15
  have a16 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 3 - m.W 0 4 + m.W 2 4 + m.W 2 6 - m.W 3 4 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h20
  have a21 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 6 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h21
  have a22 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h22
  have a23 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h23
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + a1 + 3 * a2 + a3 + 2 * a4 + a5 + 4 * a6 + 3 * a7 + 4 * a8 + 4 * a9 + a10 + 5 * a11 + 4 * a12 + 4 * a13 + 2 * a14 + 2 * a15 + 7 * a16 + a17 + 3 * a18 + 2 * a19 + 4 * a20 + 2 * a21 + 2 * a22 + 3 * a23

theorem c86213 (m : Model) : 0 < v2976 m → 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2102 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v3237 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (5 * m.U 2 + m.U 3 + 2 * m.U 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h3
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
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12 + 4 * a13

theorem c86214 (m : Model) : 0 < v2979 m → 0 < v2543 m → 0 < v2222 m → 0 < v1729 m → 0 < v1573 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3234 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (-2 * m.U 1 - m.U 3 - 5 * m.U 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h3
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
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12 + 4 * a13

theorem c87363 (m : Model) : 0 < v2977 m → 0 < v2931 m → 0 < v2106 m → 0 < v2102 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1596 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v2248 m → ¬ 0 < v2596 m → ¬ 0 < v2682 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 2 2 + m.W 2 3 - 2 * m.W 2 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 6 - m.W 3 4) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 3 * a2 + 3 * a3 + 2 * a4 + 2 * a5 + 3 * a6 + 2 * a7 + a8 + 2 * a9 + 2 * a10 + 2 * a11 + a12 + 2 * a13 + a14 + 2 * a15 + 2 * a16

theorem c87840 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v2537 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1574 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v2048 m → ¬ 0 < v2276 m → ¬ 0 < v2394 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 6 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 3 * a1 + 3 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + a6 + 3 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + a12 + 2 * a13 + 2 * a14 + 2 * a15 + a16

theorem c90791 (m : Model) : 0 < v3618 m → 0 < v2706 m → 0 < v2702 m → 0 < v2638 m → 0 < v2622 m → 0 < v2618 m → 0 < v2578 m → 0 < v2511 m → 0 < v2497 m → 0 < v2230 m → 0 < v2150 m → 0 < v2031 m → 0 < v1528 m → 0 < v1508 m → 0 < v1487 m → 0 < v1482 m → 0 < v1480 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (2 * m.U 2 - m.U 3 - m.U 5) := h0
  have a1 : 0 < (-m.W 1 5 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (-m.W 1 3 + m.W 1 5 - m.W 3 6 + m.W 5 6) := h2
  have a3 : 0 < (-m.W 1 4 + m.W 3 6) := h3
  have a4 : 0 < (-m.W 1 3 + m.W 1 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 1 3 - m.W 1 5 + m.W 3 4 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 1 2 - m.W 1 6 + m.W 2 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 4 6) := h7
  have a8 : 0 < (m.W 1 4 + m.W 1 5 - m.W 2 4 - m.W 2 5) := h8
  have a9 : 0 < (-m.W 0 3 + m.W 4 6) := h9
  have a10 : 0 < (-m.W 0 2 + m.W 5 6) := h10
  have a11 : 0 < (m.W 0 2 - m.W 3 6) := h11
  have a12 : 0 < (-m.U 4 + m.U 5 + m.W 4 6 - m.W 5 6) := h12
  have a13 : 0 < (-m.U 3 + m.U 4 + m.W 3 5 - m.W 4 5) := h13
  have a14 : 0 < (-m.U 2 + m.U 3 + m.W 2 4 - m.W 3 4) := h14
  have a15 : 0 < (-m.U 2 + m.U 3 - m.W 1 2 + m.W 1 3) := h15
  have a16 : 0 < (-m.U 2 + m.U 3 - m.W 0 2 + m.W 0 3) := h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + a1 + a2 + 4 * a3 + 3 * a4 + a5 + a6 + 6 * a7 + a8 + 2 * a9 + 2 * a10 + 4 * a11 + 4 * a12 + 4 * a13 + a14 + 5 * a15 + 2 * a16

theorem c90792 (m : Model) : 0 < v3620 m → 0 < v2506 m → 0 < v2425 m → 0 < v2423 m → 0 < v2230 m → 0 < v2070 m → 0 < v2031 m → 0 < v1999 m → 0 < v1871 m → 0 < v1865 m → 0 < v1783 m → 0 < v1777 m → 0 < v1510 m → 0 < v1508 m → 0 < v1503 m → 0 < v1482 m → 0 < v1460 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.U 1 + m.U 3 - 2 * m.U 4) := h0
  have a1 : 0 < (-m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 3 5) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 5 - m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 4 6) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 4 5) := h5
  have a6 : 0 < (m.W 0 2 - m.W 3 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 2 5) := h7
  have a8 : 0 < (m.W 0 1 - m.W 4 6) := h8
  have a9 : 0 < (m.W 0 1 - m.W 0 5 + m.W 1 4 - m.W 4 5) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 3 + m.W 1 5 - m.W 3 5) := h10
  have a11 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 5) := h11
  have a12 : 0 < (-m.U 3 + m.U 4 + m.W 3 6 - m.W 4 6) := h12
  have a13 : 0 < (-m.U 3 + m.U 4 + m.W 3 5 - m.W 4 5) := h13
  have a14 : 0 < (-m.U 3 + m.U 4 - m.W 2 3 + m.W 2 4) := h14
  have a15 : 0 < (-m.U 2 + m.U 3 - m.W 1 2 + m.W 1 3) := h15
  have a16 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + a1 + a2 + 3 * a3 + 4 * a4 + 6 * a5 + 2 * a6 + 4 * a7 + 2 * a8 + a9 + a10 + a11 + 2 * a12 + 5 * a13 + a14 + 4 * a15 + 4 * a16

theorem c91678 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1572 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → ¬ 0 < v1571 m → ¬ 0 < v1794 m → ¬ 0 < v2561 m → ¬ 0 < v3235 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 2 - m.W 1 5 - m.W 2 5 + m.W 3 5) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 4 - m.W 3 4) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + a6 + a7 + a8 + a9 + 2 * a10

theorem c91731 (m : Model) : 0 < v3155 m → 0 < v2548 m → 0 < v2389 m → 0 < v1909 m → 0 < v1494 m → 0 < v1487 m → 0 < v1486 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (m.U 0 + m.U 2 - m.U 3 - m.U 6) := h0
  have a1 : 0 < (m.U 1 + m.U 2 + m.U 5 + m.U 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 5) := h2
  have a3 : 0 < (-m.U 0 - m.U 1 - m.U 5 - m.U 6) := h3
  have a4 : 0 < (m.W 2 3 - m.W 2 4 - m.W 3 3 + m.W 3 4) := h4
  have a5 : 0 < (-m.U 2 + m.U 3 + m.W 2 4 - m.W 3 4) := h5
  have a6 : 0 < (-m.U 2 + m.U 3 - m.W 2 3 + m.W 3 3) := h6
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6

theorem c91995 (m : Model) : 0 < v3236 m → 0 < v2622 m → 0 < v2387 m → 0 < v1515 m → 0 < v1508 m → 0 < v1475 m → False := by
  intro h0 h1 h2 h3 h4 h5
  have a0 : 0 < (m.U 3 - m.U 5) := h0
  have a1 : 0 < (-m.W 1 3 + m.W 1 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 1 3 - m.W 1 4 + m.W 2 3 - m.W 2 4) := h2
  have a3 : 0 < (-m.U 4 + m.U 5) := h3
  have a4 : 0 < (-m.U 3 + m.U 4 + m.W 3 5 - m.W 4 5) := h4
  have a5 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h5
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + a5

theorem c91996 (m : Model) : 0 < v3233 m → 0 < v2776 m → 0 < v2423 m → 0 < v1495 m → 0 < v1482 m → 0 < v1458 m → False := by
  intro h0 h1 h2 h3 h4 h5
  have a0 : 0 < (m.U 1 - m.U 3) := h0
  have a1 : 0 < (-m.W 2 4 - m.W 2 5 + m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 5 - m.W 3 5) := h2
  have a3 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.U 2 + m.U 3 - m.W 1 2 + m.W 1 3) := h4
  have a5 : 0 < (-m.U 1 + m.U 2) := h5
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5

theorem c94601 (m : Model) : 0 < v1947 m → 0 < v1573 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1715 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2165 m → ¬ 0 < v2514 m → ¬ 0 < v3226 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h0
  have a1 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 4 + m.W 0 5 - m.W 2 4 - m.W 2 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 2 3 - m.W 3 4) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 3 * a5 + 3 * a6 + 2 * a7 + a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + 2 * a16


end RectangularCircumradii.Signed.SevenMix
