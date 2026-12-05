import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c33265 (m : Model) : 0 < v2841 m → 0 < v2457 m → 0 < v1946 m → 0 < v1573 m → 0 < v1477 m → 0 < v1476 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1453 m → ¬ 0 < v1568 m → ¬ 0 < v1913 m → ¬ 0 < v2481 m → ¬ 0 < v2642 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 0 2 - m.W 0 3 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 1 4 - m.W 1 5 - m.W 2 4 + m.W 2 5) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (m.W 0 3 - m.W 1 2) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 + m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 2 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + 4 * a4 + a5 + 2 * a6 + 2 * a7 + 2 * a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + a14 + a15

theorem c33267 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2439 m → 0 < v2102 m → 0 < v2078 m → 0 < v1897 m → 0 < v1573 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1794 m → ¬ 0 < v2213 m → ¬ 0 < v2273 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 2 5) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h5
  have a6 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12

theorem c33272 (m : Model) : 0 < v2543 m → 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v2182 m → 0 < v1923 m → 0 < v1613 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1915 m → ¬ 0 < v2036 m → ¬ 0 < v2051 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 4 + m.W 2 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + a1 + a2 + a3 + a4 + a5 + 2 * a6 + 2 * a7 + 2 * a8 + 3 * a9 + 2 * a10 + a11 + a12 + a13 + a14

theorem c33273 (m : Model) : 0 < v2891 m → 0 < v2463 m → 0 < v2457 m → 0 < v2102 m → 0 < v1921 m → 0 < v1903 m → 0 < v1897 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1571 m → ¬ 0 < v1913 m → ¬ 0 < v2234 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 2 4 + m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 3 * a3 + a4 + a5 + a6 + 2 * a7 + 3 * a8 + 2 * a9 + 2 * a10 + a11 + a12 + a13 + a14

theorem c33282 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1897 m → 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1913 m → ¬ 0 < v2602 m → ¬ 0 < v2832 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h10
  have a11 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h14
  have a15 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 5 + m.W 3 5) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + 2 * a13 + a14 + a15 + a16 + a17 + a18

theorem c33283 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v1573 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1717 m → ¬ 0 < v1731 m → ¬ 0 < v1915 m → ¬ 0 < v2404 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h9
  have a10 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h13
  have a14 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h14
  have a15 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 3 + m.W 1 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + 2 * a13 + a14 + a15 + a16 + a17 + a18

theorem c33285 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1574 m → ¬ 0 < v1692 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1954 m → ¬ 0 < v2116 m → ¬ 0 < v2404 m → ¬ 0 < v2527 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 3 + m.W 1 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 6 + m.W 2 4) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 3 * a4 + a5 + a6 + 2 * a7 + 2 * a8 + a9 + a10 + 2 * a11 + a12 + a13 + a14 + 2 * a15

theorem c33294 (m : Model) : 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2102 m → 0 < v1936 m → 0 < v1921 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2246 m → ¬ 0 < v2489 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h9
  have a10 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h10
  have a11 : (-m.U 0 + m.U 3 + m.U 4 - m.U 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.U 1 - m.U 2 - m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + 2 * a5 + a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + 2 * a12

theorem c33300 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2106 m → 0 < v2102 m → 0 < v1907 m → 0 < v1903 m → 0 < v1514 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1876 m → ¬ 0 < v2255 m → ¬ 0 < v2573 m → ¬ 0 < v2682 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 5 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 3 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13

theorem c33301 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2222 m → 0 < v2182 m → 0 < v2176 m → 0 < v1573 m → 0 < v1514 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1717 m → ¬ 0 < v1764 m → ¬ 0 < v1851 m → ¬ 0 < v2050 m → ¬ 0 < v2154 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 - m.W 0 6 + m.W 1 2 + m.W 1 3 - m.W 1 6 + m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + a1 + a2 + a3 + a4 + 2 * a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c33303 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1574 m → ¬ 0 < v1692 m → ¬ 0 < v1843 m → ¬ 0 < v1954 m → ¬ 0 < v2124 m → ¬ 0 < v2276 m → ¬ 0 < v2363 m → ¬ 0 < v2773 m → ¬ 0 < v2928 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 2 3 - m.W 2 6 + m.W 3 4 - m.W 3 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + 2 * a14

theorem c33311 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1851 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2676 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c33312 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2106 m → 0 < v2102 m → 0 < v2096 m → 0 < v1936 m → 0 < v1921 m → 0 < v1495 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1754 m → ¬ 0 < v1876 m → ¬ 0 < v2122 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 3 - m.W 0 4 + m.W 2 3 + m.W 2 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 3 * a3 + a4 + a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12 + a13

theorem c33324 (m : Model) : 0 < v2931 m → 0 < v2762 m → 0 < v2463 m → 0 < v2457 m → 0 < v2102 m → 0 < v2096 m → 0 < v1921 m → 0 < v1907 m → 0 < v1903 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1876 m → ¬ 0 < v2011 m → ¬ 0 < v2295 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h5
  have a6 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + 2 * a4 + a5 + 2 * a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13

theorem c33325 (m : Model) : 0 < v2547 m → 0 < v2543 m → 0 < v2364 m → 0 < v2226 m → 0 < v2222 m → 0 < v2182 m → 0 < v2176 m → 0 < v1923 m → 0 < v1573 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1810 m → ¬ 0 < v2154 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + 2 * a4 + 2 * a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c33342 (m : Model) : 0 < v2931 m → 0 < v2577 m → 0 < v2564 m → 0 < v1937 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1477 m → 0 < v1476 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1755 m → ¬ 0 < v1957 m → ¬ 0 < v2004 m → ¬ 0 < v2484 m → ¬ 0 < v2491 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 5 + m.W 1 6 - m.W 2 5 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) := h2
  have a3 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 4 - m.W 1 5 - m.W 2 4 + m.W 2 5) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 6 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 3 + m.W 0 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 3 + m.W 1 4 - m.W 2 3 - m.W 2 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 5 + m.W 1 5 - m.W 2 4) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + 3 * a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c33343 (m : Model) : 0 < v1946 m → 0 < v1866 m → 0 < v1842 m → 0 < v1573 m → 0 < v1477 m → 0 < v1476 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1453 m → ¬ 0 < v2482 m → ¬ 0 < v2493 m → ¬ 0 < v2642 m → ¬ 0 < v2673 m → ¬ 0 < v2792 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 1 4 + m.W 1 5) := h1
  have a2 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 1 4 - m.W 1 5 - m.W 2 4 + m.W 2 5) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (-m.W 1 3 - m.W 1 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 5 + m.W 1 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 - m.W 0 5 - m.W 0 6 + m.W 1 3 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 0 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + a6 + a7 + 2 * a8 + 3 * a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c33352 (m : Model) : 0 < v2935 m → 0 < v2931 m → 0 < v2543 m → 0 < v2537 m → 0 < v2519 m → 0 < v2226 m → 0 < v2186 m → 0 < v2182 m → 0 < v2176 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1717 m → ¬ 0 < v1730 m → ¬ 0 < v1843 m → ¬ 0 < v2154 m → ¬ 0 < v2410 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (m.W 1 4 - m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h7
  have a8 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h8
  have a9 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h9
  have a10 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h14
  have a15 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 3 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + 3 * a6 + 3 * a7 + 2 * a8 + a9 + a10 + a11 + a12 + 2 * a13 + a14 + 2 * a15 + a16 + a17 + 2 * a18 + a19

theorem c33353 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v2078 m → 0 < v1907 m → 0 < v1903 m → 0 < v1897 m → 0 < v1573 m → 0 < v1570 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1876 m → ¬ 0 < v2561 m → ¬ 0 < v2615 m → ¬ 0 < v2832 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 2 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h7
  have a8 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h8
  have a9 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h9
  have a10 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h10
  have a11 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h11
  have a12 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h12
  have a13 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h13
  have a14 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h14
  have a15 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 3 * a2 + 2 * a3 + 2 * a4 + 3 * a5 + 3 * a6 + a7 + a8 + a9 + a10 + 2 * a11 + a12 + a13 + a14 + 2 * a15 + a16 + a17 + 2 * a18 + a19

theorem c33354 (m : Model) : 0 < v2935 m → 0 < v2931 m → 0 < v2543 m → 0 < v2537 m → 0 < v2519 m → 0 < v2226 m → 0 < v2186 m → 0 < v1937 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1637 m → ¬ 0 < v1717 m → ¬ 0 < v2154 m → ¬ 0 < v2410 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (m.W 1 4 - m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + 2 * a6 + a7 + a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + a14 + a15 + a16 + a17

theorem c33362 (m : Model) : 0 < v2931 m → 0 < v2467 m → 0 < v2463 m → 0 < v2457 m → 0 < v2226 m → 0 < v2146 m → 0 < v2136 m → 0 < v2107 m → 0 < v2097 m → 0 < v1897 m → 0 < v1879 m → 0 < v1496 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v2153 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 0 6 - m.W 2 4 + m.W 2 6) := h5
  have a6 : 0 < (-m.W 0 4 - m.W 0 6 + m.W 2 4 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 2 5) := h7
  have a8 : 0 < (m.W 0 4 + m.W 0 5 - m.W 2 4 - m.W 2 5) := h8
  have a9 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 1 6) := h10
  have a11 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h11
  have a12 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h12
  have a13 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h13
  have a14 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h14
  have a15 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h15
  have a16 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h16
  have a17 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h17
  have a18 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 3 * a2 + 2 * a3 + a4 + a5 + a6 + a7 + a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + a14 + a15 + 2 * a16 + a17 + a18 + a19

theorem c33363 (m : Model) : 0 < v2546 m → 0 < v2536 m → 0 < v2457 m → 0 < v2226 m → 0 < v2222 m → 0 < v2216 m → 0 < v2186 m → 0 < v2158 m → 0 < v2147 m → 0 < v2137 m → 0 < v1573 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1457 m → 0 < v1455 m → ¬ 0 < v1875 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 1 4 + m.W 1 6 - m.W 2 4 + m.W 2 6) := h0
  have a1 : 0 < (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (-m.W 0 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 6 + m.W 2 4 - m.W 2 6) := h8
  have a9 : 0 < (m.W 0 4 + m.W 0 6 - m.W 2 4 - m.W 2 6) := h9
  have a10 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h10
  have a11 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h11
  have a12 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h12
  have a13 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h13
  have a14 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h14
  have a15 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h15
  have a16 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h16
  have a17 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h17
  have a18 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 3 * a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + 2 * a13 + a14 + a15 + a16 + 2 * a17 + a18 + a19

theorem c33410 (m : Model) : 0 < v2891 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1897 m → 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1913 m → ¬ 0 < v2074 m → ¬ 0 < v2253 m → ¬ 0 < v2642 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h10
  have a11 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h14
  have a15 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + 2 * a4 + a5 + a6 + 3 * a7 + a8 + 2 * a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19

theorem c33411 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v1613 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1915 m → ¬ 0 < v2004 m → ¬ 0 < v2051 m → ¬ 0 < v2516 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h9
  have a10 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h13
  have a14 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h14
  have a15 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 3 + m.W 0 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + 2 * a5 + a6 + a7 + a8 + a9 + a10 + 2 * a11 + 2 * a12 + 3 * a13 + a14 + a15 + a16 + a17 + a18 + a19

theorem c33424 (m : Model) : 0 < v2891 m → 0 < v2457 m → 0 < v2102 m → 0 < v1924 m → 0 < v1882 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → ¬ 0 < v1717 m → ¬ 0 < v1795 m → ¬ 0 < v2484 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h3
  have a4 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 3 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h8
  have a9 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 3 + m.W 1 4 - m.W 2 3 - m.W 2 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11

theorem c33430 (m : Model) : 0 < v2891 m → 0 < v2467 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1921 m → 0 < v1907 m → 0 < v1903 m → 0 < v1897 m → 0 < v1496 m → 0 < v1495 m → ¬ 0 < v1876 m → ¬ 0 < v1913 m → ¬ 0 < v2093 m → ¬ 0 < v2194 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h5
  have a6 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h8
  have a9 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 5 + m.W 0 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + 2 * a3 + a4 + 2 * a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c33431 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2216 m → 0 < v2186 m → 0 < v2182 m → 0 < v2176 m → 0 < v1923 m → 0 < v1613 m → 0 < v1475 m → 0 < v1455 m → ¬ 0 < v1915 m → ¬ 0 < v2154 m → ¬ 0 < v2436 m → ¬ 0 < v2531 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h6
  have a7 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h9
  have a10 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 6 + m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + 2 * a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c33432 (m : Model) : 0 < v2891 m → 0 < v2457 m → 0 < v2102 m → 0 < v1947 m → 0 < v1924 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1717 m → ¬ 0 < v1795 m → ¬ 0 < v2084 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h8
  have a9 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 3 + m.W 0 4 - m.W 2 3 - m.W 2 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + 2 * a1 + 4 * a2 + a3 + 2 * a4 + a5 + a6 + a7 + a8 + 2 * a9 + 2 * a10 + a11 + a12 + a13 + 2 * a14

theorem c33433 (m : Model) : 0 < v2576 m → 0 < v2543 m → 0 < v2226 m → 0 < v1936 m → 0 < v1922 m → 0 < v1613 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v2273 m → ¬ 0 < v2522 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 3 - m.W 1 4 + m.W 2 3 + m.W 2 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + 2 * a2 + a3 + 2 * a4 + 4 * a5 + a6 + a7 + a8 + 2 * a9 + 2 * a10 + a11 + a12 + 2 * a13 + a14

theorem c33450 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1725 m → ¬ 0 < v1731 m → ¬ 0 < v1916 m → ¬ 0 < v1954 m → ¬ 0 < v2114 m → ¬ 0 < v2363 m → ¬ 0 < v2410 m → ¬ 0 < v2653 m → ¬ 0 < v2724 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 5 - m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + 2 * a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12 + 2 * a13 + a14 + a15

theorem c33451 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1603 m → ¬ 0 < v1642 m → ¬ 0 < v1914 m → ¬ 0 < v2011 m → ¬ 0 < v2116 m → ¬ 0 < v2615 m → ¬ 0 < v2761 m → ¬ 0 < v2796 m → ¬ 0 < v2840 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 4 + m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 3 - m.W 1 4 - m.W 1 6 + m.W 2 3 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12 + 2 * a13 + a14 + a15

theorem c33458 (m : Model) : 0 < v2882 m → 0 < v2543 m → 0 < v2222 m → 0 < v1514 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1764 m → ¬ 0 < v1850 m → ¬ 0 < v1916 m → ¬ 0 < v2051 m → ¬ 0 < v2295 m → ¬ 0 < v2442 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 3 - m.W 1 4 + m.W 2 4 + m.W 2 6 - m.W 3 4 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + 3 * a4 + 2 * a5 + 2 * a6 + a7 + 2 * a8 + 4 * a9 + a10 + 2 * a11 + a12 + a13 + a14 + a15 + 2 * a16 + 2 * a17 + a18

theorem c33459 (m : Model) : 0 < v2463 m → 0 < v2102 m → 0 < v1604 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2011 m → ¬ 0 < v2204 m → ¬ 0 < v2253 m → ¬ 0 < v2575 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 2 5 - m.W 4 5) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 4 - m.W 2 3 + m.W 2 4 - m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + 2 * a3 + 2 * a4 + a5 + 2 * a6 + 4 * a7 + 3 * a8 + 2 * a9 + a10 + a11 + 2 * a12 + a13 + a14 + 2 * a15 + a16 + a17 + a18

theorem c33472 (m : Model) : 0 < v2543 m → 0 < v2182 m → 0 < v1947 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v2034 m → ¬ 0 < v2164 m → ¬ 0 < v2363 m → ¬ 0 < v2653 m → ¬ 0 < v2876 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 3 + m.W 0 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 2 + m.W 1 4 - m.W 1 5 - m.W 1 6 + m.W 2 4 - m.W 5 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 2 * a4 + 3 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 4 * a10 + 2 * a11 + 3 * a12 + a13 + 2 * a14 + 2 * a15 + a16 + a17

theorem c33473 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1903 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1594 m → ¬ 0 < v1882 m → ¬ 0 < v2011 m → ¬ 0 < v2236 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h3
  have a4 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 4 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 3 * a9 + 2 * a10 + a11 + 2 * a12 + a13 + a14 + 3 * a15 + 2 * a16 + 2 * a17


end RectangularCircumradii.Signed.SevenMix
