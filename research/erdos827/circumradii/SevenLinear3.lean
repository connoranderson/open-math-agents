import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c32472 (m : Model) : 0 < v2842 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2216 m → 0 < v2182 m → 0 < v2176 m → 0 < v1937 m → 0 < v1514 m → 0 < v1496 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1875 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h6
  have a7 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h13
  have a14 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h14
  have a15 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 4 * a4 + a5 + a6 + a7 + 2 * a8 + 3 * a9 + a10 + a11 + 3 * a12 + 5 * a13 + a14 + a15 + a16

theorem c32473 (m : Model) : 0 < v2467 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1946 m → 0 < v1907 m → 0 < v1903 m → 0 < v1724 m → 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v2153 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 3 5 - m.W 4 5) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h11
  have a12 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h12
  have a13 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h13
  have a14 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h14
  have a15 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + a2 + a3 + 2 * a4 + 2 * a5 + a6 + a7 + 2 * a8 + a9 + 5 * a10 + a11 + 3 * a12 + a13 + 3 * a14 + a15 + a16

theorem c32474 (m : Model) : 0 < v2842 m → 0 < v2467 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v2096 m → 0 < v1937 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1717 m → ¬ 0 < v1875 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h6
  have a7 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h8
  have a9 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h9
  have a10 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h10
  have a11 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h11
  have a12 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h12
  have a13 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h13
  have a14 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h14
  have a15 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h15
  have a16 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h16
  have a17 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h17
  have a18 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 4 * a2 + a3 + 3 * a4 + 2 * a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + 2 * a13 + 2 * a14 + 3 * a15 + 2 * a16 + 2 * a17 + a18 + a19

theorem c32475 (m : Model) : 0 < v2576 m → 0 < v2547 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2216 m → 0 < v1946 m → 0 < v1724 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v2153 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 3 5 - m.W 4 5) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h11
  have a12 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h12
  have a13 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h13
  have a14 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h14
  have a15 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h15
  have a16 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h16
  have a17 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h17
  have a18 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + 3 * a3 + a4 + 4 * a5 + a6 + a7 + 2 * a8 + 2 * a9 + 2 * a10 + 3 * a11 + 2 * a12 + a13 + a14 + 2 * a15 + a16 + a17 + a18 + a19

theorem c32478 (m : Model) : 0 < v2467 m → 0 < v2457 m → 0 < v2078 m → 0 < v1946 m → 0 < v1897 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → ¬ 0 < v2273 m → ¬ 0 < v2370 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + a7 + a8 + a9 + a10

theorem c32479 (m : Model) : 0 < v2519 m → 0 < v2226 m → 0 < v2216 m → 0 < v2186 m → 0 < v1937 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1717 m → ¬ 0 < v1795 m → ¬ 0 < v2775 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (m.W 1 4 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + 2 * a6 + 2 * a7 + a8 + a9 + a10

theorem c32480 (m : Model) : 0 < v2463 m → 0 < v2457 m → 0 < v2102 m → 0 < v2096 m → 0 < v1897 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1754 m → ¬ 0 < v1876 m → ¬ 0 < v2604 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 2 + m.W 1 4 - m.W 2 3 + m.W 2 4 - m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12

theorem c32486 (m : Model) : 0 < v2467 m → 0 < v2457 m → 0 < v1878 m → 0 < v1863 m → 0 < v1857 m → 0 < v1839 m → 0 < v1817 m → 0 < v1496 m → 0 < v1477 m → ¬ 0 < v2233 m → ¬ 0 < v2253 m → ¬ 0 < v2775 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 5 - m.W 4 5) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 5) := h4
  have a5 : 0 < (m.W 0 4 - m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 3 - m.W 1 6) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h8
  have a9 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 4 - m.W 1 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + 2 * a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11

theorem c32487 (m : Model) : 0 < v2586 m → 0 < v2582 m → 0 < v2558 m → 0 < v2306 m → 0 < v2226 m → 0 < v2216 m → 0 < v2159 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v2035 m → ¬ 0 < v2051 m → ¬ 0 < v2370 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (-m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (-m.W 1 2 + m.W 1 5 - m.W 2 6 + m.W 5 6) := h1
  have a2 : 0 < (-m.W 1 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 3 5 + m.W 3 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (m.W 0 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + 2 * a6 + 2 * a7 + a8 + a9 + a10 + a11

theorem c32489 (m : Model) : 0 < v2537 m → 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v2158 m → 0 < v1919 m → 0 < v1514 m → 0 < v1496 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1915 m → ¬ 0 < v2371 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (-m.W 0 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 1 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + a3 + a4 + 2 * a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c32494 (m : Model) : 0 < v2762 m → 0 < v2463 m → 0 < v2457 m → 0 < v2102 m → 0 < v2096 m → 0 < v1943 m → 0 < v1919 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1916 m → ¬ 0 < v2011 m → ¬ 0 < v2295 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 5 + m.W 1 6 - m.W 5 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 1 6) := h6
  have a7 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h7
  have a8 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h8
  have a9 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + 4 * a6 + a7 + a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16

theorem c32495 (m : Model) : 0 < v2547 m → 0 < v2543 m → 0 < v2364 m → 0 < v2226 m → 0 < v2222 m → 0 < v1942 m → 0 < v1918 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 1 + m.W 0 5 - m.W 1 6 + m.W 5 6) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h10
  have a11 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + 4 * a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c32499 (m : Model) : 0 < v2537 m → 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v1947 m → 0 < v1937 m → 0 < v1514 m → 0 < v1496 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1637 m → ¬ 0 < v1915 m → ¬ 0 < v2154 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 4 * a2 + 3 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + a14 + a15

theorem c32502 (m : Model) : 0 < v2547 m → 0 < v2537 m → 0 < v2226 m → 0 < v2216 m → 0 < v2186 m → 0 < v1937 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1795 m → ¬ 0 < v2051 m → ¬ 0 < v2676 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11

theorem c32503 (m : Model) : 0 < v2467 m → 0 < v2457 m → 0 < v2106 m → 0 < v2096 m → 0 < v1946 m → 0 < v1897 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → ¬ 0 < v1754 m → ¬ 0 < v2253 m → ¬ 0 < v2273 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + a8 + a9 + a10 + a11

theorem c32504 (m : Model) : 0 < v2182 m → 0 < v1514 m → ¬ 0 < v1924 m → ¬ 0 < v2114 m → ¬ 0 < v2407 m → ¬ 0 < v2564 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h0
  have a1 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h1
  have a2 : (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h2
  have a3 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h3
  have a4 : (-m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h6
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + a6

theorem c32507 (m : Model) : 0 < v2463 m → 0 < v2457 m → 0 < v1921 m → 0 < v1903 m → 0 < v1897 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1913 m → ¬ 0 < v2011 m → ¬ 0 < v2253 m → ¬ 0 < v2575 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 2 * a4 + 2 * a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17

theorem c32508 (m : Model) : 0 < v2543 m → 0 < v2182 m → 0 < v1947 m → 0 < v1923 m → 0 < v1455 m → ¬ 0 < v1694 m → ¬ 0 < v1924 m → ¬ 0 < v2034 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h4
  have a5 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c32509 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1921 m → 0 < v1903 m → 0 < v1496 m → ¬ 0 < v1922 m → ¬ 0 < v2011 m → ¬ 0 < v2236 m → ¬ 0 < v2334 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 2 - m.W 0 6 + m.W 2 4 + m.W 2 5 - m.W 2 6 + m.W 4 5) ≤ 0 := le_of_not_gt h8
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c32510 (m : Model) : 0 < v2564 m → 0 < v2547 m → 0 < v2543 m → 0 < v2519 m → 0 < v2226 m → 0 < v2222 m → 0 < v1946 m → 0 < v1918 m → 0 < v1897 m → 0 < v1514 m → 0 < v1513 m → 0 < v1512 m → 0 < v1496 m → 0 < v1494 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1913 m → ¬ 0 < v2613 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  have a0 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 1 4 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (-m.W 0 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h10
  have a11 : 0 < (m.W 3 3 - 2 * m.W 3 4 + m.W 4 4) := h11
  have a12 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h12
  have a13 : 0 < (m.W 2 3 - m.W 2 4 - m.W 3 3 + m.W 3 4) := h13
  have a14 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h14
  have a15 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h15
  have a16 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h16
  have a17 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h17
  have a18 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h18
  have a19 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h19
  have a20 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h20
  have a21 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h21
  have a22 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h22
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 3 * a2 + 2 * a3 + a4 + a5 + a6 + 4 * a7 + 3 * a8 + 2 * a9 + a10 + a11 + 3 * a12 + a13 + 4 * a14 + a15 + a16 + 4 * a17 + 3 * a18 + 2 * a19 + a20 + a21 + a22

theorem c32511 (m : Model) : 0 < v2463 m → 0 < v2457 m → 0 < v2186 m → 0 < v2102 m → 0 < v2096 m → 0 < v2078 m → 0 < v1937 m → 0 < v1919 m → 0 < v1842 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1494 m → 0 < v1493 m → 0 < v1474 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1915 m → ¬ 0 < v2411 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 2 5) := h5
  have a6 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 1 6) := h7
  have a8 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) := h8
  have a9 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h9
  have a10 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h10
  have a11 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h11
  have a12 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h12
  have a13 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h13
  have a14 : 0 < (m.W 2 3 - m.W 2 4 - m.W 3 3 + m.W 3 4) := h14
  have a15 : 0 < (m.W 2 2 - 2 * m.W 2 3 + m.W 3 3) := h15
  have a16 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h16
  have a17 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h17
  have a18 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h18
  have a19 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h19
  have a20 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h20
  have a21 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h21
  have a22 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h22
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 3 * a2 + 3 * a3 + a4 + 2 * a5 + a6 + 4 * a7 + 2 * a8 + a9 + a10 + 2 * a11 + a12 + 3 * a13 + a14 + a15 + a16 + 4 * a17 + 4 * a18 + 3 * a19 + 2 * a20 + a21 + a22

theorem c32516 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1921 m → 0 < v1903 m → 0 < v1496 m → ¬ 0 < v1922 m → ¬ 0 < v2236 m → ¬ 0 < v2561 m → ¬ 0 < v2594 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h8
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c32517 (m : Model) : 0 < v2543 m → 0 < v2182 m → 0 < v1947 m → 0 < v1923 m → 0 < v1455 m → ¬ 0 < v1843 m → ¬ 0 < v1924 m → ¬ 0 < v2034 m → ¬ 0 < v2396 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h4
  have a5 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h8
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8

theorem c32521 (m : Model) : 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v1937 m → 0 < v1923 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1850 m → ¬ 0 < v1915 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 3 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12

theorem c32522 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1946 m → 0 < v1907 m → 0 < v1903 m → 0 < v1514 m → 0 < v1477 m → ¬ 0 < v1876 m → ¬ 0 < v2074 m → ¬ 0 < v2573 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

theorem c32523 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2182 m → 0 < v2176 m → 0 < v1937 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1851 m → ¬ 0 < v2154 m → ¬ 0 < v2516 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

theorem c32526 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v2078 m → 0 < v1936 m → 0 < v1897 m → 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1794 m → ¬ 0 < v2561 m → ¬ 0 < v2768 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h7
  have a8 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 2 5 - m.W 3 4) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + 2 * a12

theorem c32527 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2519 m → 0 < v2186 m → 0 < v1947 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1843 m → ¬ 0 < v2276 m → ¬ 0 < v2368 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + 2 * a12

theorem c32528 (m : Model) : 0 < v2467 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v1921 m → 0 < v1878 m → 0 < v1867 m → 0 < v1863 m → 0 < v1839 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1456 m → ¬ 0 < v2253 m → ¬ 0 < v2553 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 5 - m.W 4 5) := h7
  have a8 : 0 < (m.W 0 4 - m.W 1 5) := h8
  have a9 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h9
  have a10 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h10
  have a11 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 2 - m.W 0 5 - m.W 0 6 + m.W 1 2 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + 4 * a5 + a6 + a7 + 4 * a8 + 2 * a9 + a10 + 3 * a11 + a12 + a13 + a14

theorem c32529 (m : Model) : 0 < v2582 m → 0 < v2576 m → 0 < v2558 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2216 m → 0 < v2159 m → 0 < v1923 m → 0 < v1477 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1835 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 1 2 + m.W 1 5 - m.W 2 6 + m.W 5 6) := h0
  have a1 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (-m.W 1 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 0 5 - m.W 2 6) := h7
  have a8 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 4 * a2 + a3 + a4 + 2 * a5 + a6 + 4 * a7 + a8 + a9 + a10 + 3 * a11 + 2 * a12 + a13 + a14

theorem c32533 (m : Model) : 0 < v2586 m → 0 < v2576 m → 0 < v2226 m → 0 < v2222 m → 0 < v2198 m → 0 < v2187 m → 0 < v2177 m → 0 < v1923 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1694 m → ¬ 0 < v1915 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 3 5) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 + m.W 0 6 - m.W 2 5 - m.W 2 6) := h6
  have a7 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h8
  have a9 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h9
  have a10 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h10
  have a11 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h11
  have a12 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h12
  have a13 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h13
  have a14 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 2 * a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + 2 * a12 + 2 * a13 + a14 + a15 + a16

theorem c32536 (m : Model) : 0 < v2463 m → 0 < v2439 m → 0 < v2106 m → 0 < v1878 m → 0 < v1863 m → 0 < v1839 m → 0 < v1817 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1454 m → ¬ 0 < v2153 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 5 - m.W 4 5) := h4
  have a5 : 0 < (m.W 0 4 - m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 3 - m.W 1 6) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + a4 + 4 * a5 + a6 + 2 * a7 + a8 + 2 * a9 + a10 + a11 + a12

theorem c32537 (m : Model) : 0 < v2582 m → 0 < v2558 m → 0 < v2537 m → 0 < v2306 m → 0 < v2222 m → 0 < v2198 m → 0 < v2159 m → 0 < v1514 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1875 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-m.W 1 2 + m.W 1 5 - m.W 2 6 + m.W 5 6) := h0
  have a1 : 0 < (-m.W 1 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 3 5 + m.W 3 6) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 3 5) := h5
  have a6 : 0 < (m.W 0 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + a7 + a8 + 2 * a9 + 2 * a10 + a11 + a12

theorem c32539 (m : Model) : 0 < v2582 m → 0 < v2576 m → 0 < v2558 m → 0 < v2537 m → 0 < v2222 m → 0 < v2198 m → 0 < v2177 m → 0 < v2159 m → 0 < v1923 m → 0 < v1477 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1456 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v2051 m → ¬ 0 < v2115 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-m.W 1 2 + m.W 1 5 - m.W 2 6 + m.W 5 6) := h0
  have a1 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (-m.W 1 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 4 + m.W 3 5) := h5
  have a6 : 0 < (m.W 0 5 + m.W 0 6 - m.W 2 5 - m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 2 6) := h7
  have a8 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h10
  have a11 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h11
  have a12 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h12
  have a13 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h13
  have a14 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h14
  have a15 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h15
  have a16 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 4 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + a6 + 2 * a7 + a8 + a9 + 2 * a10 + a11 + a12 + 3 * a13 + 2 * a14 + a15 + a16 + a17

theorem c32573 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1921 m → 0 < v1897 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1722 m → ¬ 0 < v2482 m → ¬ 0 < v2561 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h7
  have a8 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 1 3 - m.W 1 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11


end RectangularCircumradii.Signed.SevenMix
