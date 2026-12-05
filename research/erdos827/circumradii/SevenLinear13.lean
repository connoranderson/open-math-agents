import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c34210 (m : Model) : 0 < v2931 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v1923 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1730 m → ¬ 0 < v1843 m → ¬ 0 < v2051 m → ¬ 0 < v2396 m → ¬ 0 < v2410 m → ¬ 0 < v2514 m → ¬ 0 < v2564 m → ¬ 0 < v2881 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 3 * a9 + 3 * a10 + 2 * a11 + a12 + 2 * a13 + 2 * a14 + a15 + 2 * a16 + a17 + a18 + a19 + a20

theorem c34211 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1921 m → 0 < v1573 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1603 m → ¬ 0 < v1842 m → ¬ 0 < v2076 m → ¬ 0 < v2253 m → ¬ 0 < v2561 m → ¬ 0 < v2594 m → ¬ 0 < v2615 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + 2 * a5 + 3 * a6 + 3 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 2 * a11 + a12 + a13 + a14 + a15 + 2 * a16 + 2 * a17 + a18 + 2 * a19 + a20

theorem c34237 (m : Model) : 0 < v2102 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1722 m → ¬ 0 < v2114 m → ¬ 0 < v2332 m → ¬ 0 < v2487 m → ¬ 0 < v2561 m → ¬ 0 < v2608 m → ¬ 0 < v2682 m → ¬ 0 < v2796 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 6 - m.W 2 4 - m.W 2 5 + m.W 2 6 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 + m.W 2 4) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 5 - m.W 3 4) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 + m.W 1 3 - m.W 1 4 - m.W 1 6 + m.W 2 3 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + 2 * a11 + a12 + 2 * a13 + a14 + a15 + a16

theorem c34289 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1574 m → ¬ 0 < v1692 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1954 m → ¬ 0 < v2276 m → ¬ 0 < v2363 m → ¬ 0 < v2404 m → ¬ 0 < v2653 m → ¬ 0 < v2768 m → ¬ 0 < v2844 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 3 + m.W 1 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 5 - m.W 3 4) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + 4 * a5 + 2 * a6 + a7 + a8 + a9 + 2 * a10 + 2 * a11 + 2 * a12 + a13 + a14 + a15 + a16 + 2 * a17 + a18

theorem c34296 (m : Model) : 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1568 m → ¬ 0 < v1596 m → ¬ 0 < v1722 m → ¬ 0 < v1794 m → ¬ 0 < v1914 m → ¬ 0 < v2215 m → ¬ 0 < v2371 m → ¬ 0 < v2575 m → ¬ 0 < v2682 m → ¬ 0 < v2796 m → ¬ 0 < v2853 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (m.W 0 3 - m.W 1 2) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 5 - m.W 0 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 2 + m.W 1 3 - m.W 1 4 - m.W 1 6 + m.W 2 3 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 7 * a1 + 3 * a2 + 3 * a3 + a4 + 2 * a5 + 3 * a6 + 2 * a7 + 4 * a8 + 2 * a9 + a10 + a11 + a12 + a13 + 2 * a14 + 2 * a15 + 2 * a16 + 2 * a17 + 2 * a18

theorem c34297 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1574 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v1850 m → ¬ 0 < v1916 m → ¬ 0 < v1954 m → ¬ 0 < v2276 m → ¬ 0 < v2450 m → ¬ 0 < v2773 m → ¬ 0 < v2844 m → ¬ 0 < v2874 m → ¬ 0 < v2928 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 6 - m.W 1 6 + m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 3 * a1 + 2 * a2 + 3 * a3 + a4 + 7 * a5 + 3 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + a11 + 2 * a12 + a13 + a14 + a15 + 2 * a16 + 4 * a17 + 2 * a18

theorem c34334 (m : Model) : 0 < v2102 m → 0 < v1570 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1716 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v1841 m → ¬ 0 < v1914 m → ¬ 0 < v2164 m → ¬ 0 < v2332 m → ¬ 0 < v2371 m → ¬ 0 < v2853 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 3 + m.W 0 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 6 - m.W 2 4 - m.W 2 5 + m.W 2 6 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 2 * a1 + a2 + a3 + 5 * a4 + a5 + 5 * a6 + 4 * a7 + 2 * a8 + a9 + 2 * a10 + 3 * a11 + a12 + a13 + a14 + a15 + 2 * a16 + 2 * a17 + 2 * a18

theorem c34335 (m : Model) : 0 < v2935 m → 0 < v2543 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1574 m → ¬ 0 < v1692 m → ¬ 0 < v1731 m → ¬ 0 < v1882 m → ¬ 0 < v1916 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2563 m → ¬ 0 < v2773 m → ¬ 0 < v2834 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 3 + m.W 1 5 + m.W 1 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 3 * a1 + a2 + a3 + 2 * a4 + 4 * a5 + 5 * a6 + 5 * a7 + a8 + 2 * a9 + a10 + 2 * a11 + a12 + a13 + 2 * a14 + 3 * a15 + a16 + 2 * a17 + a18

theorem c34348 (m : Model) : 0 < v2931 m → 0 < v2463 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1921 m → 0 < v1907 m → 0 < v1903 m → 0 < v1454 m → ¬ 0 < v1722 m → ¬ 0 < v1876 m → ¬ 0 < v2011 m → ¬ 0 < v2255 m → ¬ 0 < v2493 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 5 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 5 + m.W 1 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 4 * a3 + 2 * a4 + 2 * a5 + a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c34349 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2222 m → 0 < v2182 m → 0 < v2176 m → 0 < v1947 m → 0 < v1923 m → 0 < v1573 m → 0 < v1514 m → ¬ 0 < v1764 m → ¬ 0 < v2050 m → ¬ 0 < v2154 m → ¬ 0 < v2491 m → ¬ 0 < v2653 m → ¬ 0 < v2844 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 - m.W 0 6 + m.W 1 2 + m.W 1 3 - m.W 1 6 + m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 5 + m.W 1 5 - m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + a1 + 2 * a2 + 2 * a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c34358 (m : Model) : 0 < v2935 m → 0 < v2931 m → 0 < v2537 m → 0 < v2226 m → 0 < v2186 m → 0 < v2182 m → 0 < v2176 m → 0 < v1919 m → 0 < v1574 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1915 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2411 m → ¬ 0 < v2516 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 1 6) := h7
  have a8 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 3 * a4 + 2 * a5 + a6 + 4 * a7 + 2 * a8 + 3 * a9 + 2 * a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c34359 (m : Model) : 0 < v2934 m → 0 < v2457 m → 0 < v2106 m → 0 < v1918 m → 0 < v1907 m → 0 < v1903 m → 0 < v1897 m → 0 < v1573 m → 0 < v1570 m → 0 < v1514 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1876 m → ¬ 0 < v1913 m → ¬ 0 < v2074 m → ¬ 0 < v2613 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h7
  have a8 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 4 * a3 + a4 + 2 * a5 + 3 * a6 + a7 + a8 + a9 + 2 * a10 + 3 * a11 + a12 + a13 + a14 + a15 + a16

theorem c34394 (m : Model) : 0 < v2891 m → 0 < v2467 m → 0 < v2106 m → 0 < v2102 m → 0 < v1947 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1635 m → ¬ 0 < v1916 m → ¬ 0 < v1923 m → ¬ 0 < v2093 m → ¬ 0 < v2196 m → ¬ 0 < v2295 m → ¬ 0 < v2562 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 5 + m.W 0 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 3 - m.W 1 5 + m.W 2 3 + m.W 2 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + a5 + a6 + a7 + a8 + 3 * a9 + 2 * a10 + 2 * a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18

theorem c34395 (m : Model) : 0 < v2576 m → 0 < v2543 m → 0 < v2537 m → 0 < v2216 m → 0 < v1936 m → 0 < v1613 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1810 m → ¬ 0 < v1844 m → ¬ 0 < v1914 m → ¬ 0 < v1921 m → ¬ 0 < v2434 m → ¬ 0 < v2531 m → ¬ 0 < v2713 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 3 + m.W 0 4 - m.W 1 3 - m.W 1 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 6 + m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 + m.W 0 4 - m.W 0 5 - m.W 0 6 + m.W 1 4 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + 3 * a5 + 2 * a6 + 2 * a7 + a8 + a9 + 3 * a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18

theorem c34504 (m : Model) : 0 < v2935 m → 0 < v2931 m → 0 < v2543 m → 0 < v2186 m → 0 < v1947 m → 0 < v1924 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1731 m → ¬ 0 < v1916 m → ¬ 0 < v1923 m → ¬ 0 < v2042 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2773 m → ¬ 0 < v2836 m → ¬ 0 < v2872 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 3 - m.W 0 4 + m.W 2 4 + m.W 2 6 - m.W 3 4 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 1 2 + m.W 1 3 - m.W 1 5 - m.W 1 6 + m.W 2 3 - m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 0 2 - m.W 0 4 + m.W 0 5 + m.W 0 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + 2 * a9 + 3 * a10 + a11 + 3 * a12 + a13 + a14 + a15 + a16 + 2 * a17 + a18 + a19 + 2 * a20

theorem c34505 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1922 m → 0 < v1897 m → 0 < v1573 m → 0 < v1570 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1457 m → ¬ 0 < v1597 m → ¬ 0 < v1714 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v1921 m → ¬ 0 < v2244 m → ¬ 0 < v2371 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 2 + m.W 0 4 - m.W 2 3 + m.W 2 4 - m.W 2 6 - m.W 3 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + 2 * a5 + a6 + a7 + 3 * a8 + a9 + 2 * a10 + 2 * a11 + 2 * a12 + a13 + a14 + 2 * a15 + a16 + a17 + a18 + a19 + 3 * a20

theorem c34506 (m : Model) : 0 < v2935 m → 0 < v2931 m → 0 < v2543 m → 0 < v2186 m → 0 < v1947 m → 0 < v1924 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1731 m → ¬ 0 < v1882 m → ¬ 0 < v1916 m → ¬ 0 < v1923 m → ¬ 0 < v2116 m → ¬ 0 < v2295 m → ¬ 0 < v2563 m → ¬ 0 < v2836 m → ¬ 0 < v2872 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 1 2 + m.W 1 3 - m.W 1 5 - m.W 1 6 + m.W 2 3 - m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 0 2 - m.W 0 4 + m.W 0 5 + m.W 0 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 3 * a8 + a9 + 3 * a10 + a11 + 3 * a12 + a13 + a14 + a15 + a16 + 2 * a17 + a18 + a19 + 2 * a20

theorem c34507 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1922 m → 0 < v1897 m → 0 < v1573 m → 0 < v1570 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1457 m → ¬ 0 < v1597 m → ¬ 0 < v1714 m → ¬ 0 < v1810 m → ¬ 0 < v1841 m → ¬ 0 < v1914 m → ¬ 0 < v1921 m → ¬ 0 < v2114 m → ¬ 0 < v2164 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h11
  have a12 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 3 + m.W 0 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 2 * a4 + 2 * a5 + a6 + a7 + 3 * a8 + a9 + a10 + 3 * a11 + 2 * a12 + a13 + 2 * a14 + a15 + a16 + a17 + a18 + a19 + 3 * a20

theorem c34518 (m : Model) : 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1568 m → ¬ 0 < v1605 m → ¬ 0 < v1722 m → ¬ 0 < v1794 m → ¬ 0 < v1914 m → ¬ 0 < v2215 m → ¬ 0 < v2332 m → ¬ 0 < v2371 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → ¬ 0 < v2796 m → ¬ 0 < v2853 m → ¬ 0 < v2934 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (m.W 0 3 - m.W 1 2) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 2 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 5 - m.W 0 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 6 - m.W 2 4 - m.W 2 5 + m.W 2 6 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 2 + m.W 1 3 - m.W 1 4 - m.W 1 6 + m.W 2 3 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 7 * a1 + 3 * a2 + 3 * a3 + a4 + 2 * a5 + 3 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + a10 + a11 + a12 + 2 * a13 + a14 + 4 * a15 + 2 * a16 + 2 * a17 + 2 * a18 + 2 * a19

theorem c34519 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1574 m → ¬ 0 < v1692 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v1954 m → ¬ 0 < v2276 m → ¬ 0 < v2450 m → ¬ 0 < v2773 m → ¬ 0 < v2844 m → ¬ 0 < v2880 m → ¬ 0 < v2928 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 6 - m.W 1 6 + m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 2 + m.W 0 4 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 3 * a1 + 2 * a2 + 3 * a3 + a4 + 7 * a5 + 3 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + 4 * a11 + a12 + 2 * a13 + a14 + a15 + a16 + 2 * a17 + 2 * a18 + 2 * a19

theorem c34572 (m : Model) : 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1594 m → ¬ 0 < v1603 m → ¬ 0 < v1842 m → ¬ 0 < v1914 m → ¬ 0 < v2093 m → ¬ 0 < v2116 m → ¬ 0 < v2253 m → ¬ 0 < v2561 m → ¬ 0 < v2594 m → ¬ 0 < v2615 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → ¬ 0 < v2892 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 5 + m.W 0 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h20
  have a21 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h21
  have a22 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h22
  have a23 : (m.W 1 2 - m.W 1 4 - m.W 1 5 + m.W 1 6 + m.W 2 6 - m.W 4 5) ≤ 0 := le_of_not_gt h23
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 3 * a3 + a4 + 6 * a5 + 3 * a6 + 3 * a7 + 3 * a8 + 6 * a9 + 3 * a10 + a11 + 5 * a12 + a13 + a14 + 3 * a15 + 4 * a16 + a17 + 5 * a18 + 3 * a19 + 4 * a20 + 2 * a21 + 2 * a22 + 5 * a23

theorem c34573 (m : Model) : 0 < v2543 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1612 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2051 m → ¬ 0 < v2114 m → ¬ 0 < v2363 m → ¬ 0 < v2396 m → ¬ 0 < v2410 m → ¬ 0 < v2531 m → ¬ 0 < v2564 m → ¬ 0 < v2876 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (m.W 0 4 + m.W 0 5 - m.W 1 2 - m.W 1 5 - m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 6 + m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h20
  have a21 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h21
  have a22 : (m.W 1 2 + m.W 1 4 - m.W 1 5 - m.W 1 6 + m.W 2 4 - m.W 5 6) ≤ 0 := le_of_not_gt h22
  have a23 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h23
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 3 * a1 + 3 * a2 + 3 * a3 + 3 * a4 + a5 + a6 + 6 * a7 + 6 * a8 + 3 * a9 + a10 + 5 * a11 + 2 * a12 + 5 * a13 + a14 + a15 + 4 * a16 + 2 * a17 + 3 * a18 + 4 * a19 + 3 * a20 + a21 + a22 + 5 * a23

theorem c34580 (m : Model) : 0 < v2891 m → 0 < v2467 m → 0 < v2106 m → 0 < v2102 m → 0 < v1947 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1644 m → ¬ 0 < v1675 m → ¬ 0 < v1916 m → ¬ 0 < v1923 m → ¬ 0 < v2196 m → ¬ 0 < v2295 m → ¬ 0 < v2562 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 - m.W 1 6 + m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h5
  have a6 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h6
  have a7 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h7
  have a8 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : (m.W 0 2 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 2 4 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 3 - m.W 1 5 + m.W 2 3 + m.W 2 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 5 * a0 + 3 * a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + a8 + 6 * a9 + 4 * a10 + 3 * a11 + a12 + a13 + a14 + a15 + 2 * a16 + 2 * a17 + a18 + a19

theorem c34581 (m : Model) : 0 < v2576 m → 0 < v2543 m → 0 < v2537 m → 0 < v2216 m → 0 < v1936 m → 0 < v1613 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1810 m → ¬ 0 < v1844 m → ¬ 0 < v1914 m → ¬ 0 < v1921 m → ¬ 0 < v2011 m → ¬ 0 < v2313 m → ¬ 0 < v2434 m → ¬ 0 < v2722 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 3 + m.W 0 4 - m.W 1 3 - m.W 1 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + 3 * a3 + a4 + 5 * a5 + 3 * a6 + 4 * a7 + a8 + a9 + 6 * a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + 2 * a18 + a19

theorem c34588 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → ¬ 0 < v1842 m → ¬ 0 < v1914 m → ¬ 0 < v2088 m → ¬ 0 < v2116 m → ¬ 0 < v2368 m → ¬ 0 < v2370 m → ¬ 0 < v2561 m → ¬ 0 < v2575 m → ¬ 0 < v2615 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h3
  have a4 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 5 - m.W 2 4) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 2 * a1 + 2 * a2 + a3 + a4 + 2 * a5 + a6 + 2 * a7 + a8 + 2 * a9 + a10 + a11 + 2 * a12 + 2 * a13 + a14

theorem c34589 (m : Model) : 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1725 m → ¬ 0 < v1731 m → ¬ 0 < v1843 m → ¬ 0 < v1850 m → ¬ 0 < v1916 m → ¬ 0 < v2114 m → ¬ 0 < v2363 m → ¬ 0 < v2410 m → ¬ 0 < v2528 m → ¬ 0 < v2564 m → ¬ 0 < v2768 m → ¬ 0 < v2775 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h0
  have a1 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h1
  have a2 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h2
  have a3 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h3
  have a4 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h4
  have a5 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h5
  have a6 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 5 - m.W 3 4) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 3 * a2 + 2 * a3 + a4 + 2 * a5 + a6 + a7 + a8 + 2 * a9 + a10 + 2 * a11 + a12 + 2 * a13 + a14

theorem c34614 (m : Model) : 0 < v2931 m → 0 < v2543 m → 0 < v1924 m → 0 < v1574 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1694 m → ¬ 0 < v1717 m → ¬ 0 < v1916 m → ¬ 0 < v2295 m → ¬ 0 < v2410 m → ¬ 0 < v2514 m → ¬ 0 < v2653 m → ¬ 0 < v2881 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h2
  have a3 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 3 * a1 + 2 * a2 + a3 + a4 + a5 + a6 + 2 * a7 + 6 * a8 + 4 * a9 + 8 * a10 + 7 * a11 + a12 + 2 * a13 + a14 + a15 + 3 * a16 + 4 * a17 + 2 * a18 + 4 * a19 + a20

theorem c34615 (m : Model) : 0 < v2934 m → 0 < v2102 m → 0 < v1922 m → 0 < v1573 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1603 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2011 m → ¬ 0 < v2076 m → ¬ 0 < v2334 m → ¬ 0 < v2615 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 2 - m.W 0 6 + m.W 2 4 + m.W 2 5 - m.W 2 6 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 3 * a1 + 2 * a2 + 2 * a3 + 7 * a4 + 8 * a5 + 4 * a6 + a7 + a8 + 6 * a9 + 2 * a10 + a11 + a12 + 4 * a13 + a14 + a15 + 2 * a16 + 4 * a17 + a18 + 3 * a19 + 2 * a20

theorem c34744 (m : Model) : 0 < v2954 m → 0 < v2931 m → 0 < v2546 m → 0 < v2542 m → 0 < v2461 m → 0 < v2459 m → 0 < v2429 m → 0 < v2144 m → 0 < v2140 m → 0 < v1907 m → 0 < v1867 m → 0 < v1657 m → 0 < v1543 m → 0 < v1542 m → 0 < v1531 m → 0 < v1519 m → 0 < v1510 m → 0 < v1503 m → 0 < v1466 m → 0 < v1445 m → 0 < v1444 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.U 0 + m.U 3) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 1 4 + m.W 1 6 - m.W 2 4 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 2 6 + m.W 4 6) := h3
  have a4 : 0 < (m.W 1 2 + m.W 1 3 - m.W 2 6 - m.W 3 6) := h4
  have a5 : 0 < (m.W 1 2 + m.W 1 6 - m.W 2 3 - m.W 3 6) := h5
  have a6 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h6
  have a7 : 0 < (-m.W 0 2 + m.W 0 6 - m.W 2 4 + m.W 4 6) := h7
  have a8 : 0 < (-m.W 0 2 - m.W 0 4 + m.W 2 6 + m.W 4 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h10
  have a11 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 5) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 + m.W 5 5 - m.W 5 6) := h12
  have a13 : 0 < (-m.U 5 + m.U 6 - m.W 4 5 + m.W 4 6) := h13
  have a14 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h14
  have a15 : 0 < (-m.U 4 + m.U 5 - m.W 1 4 + m.W 1 5) := h15
  have a16 : 0 < (-m.U 3 + m.U 4 + m.W 3 6 - m.W 4 6) := h16
  have a17 : 0 < (-m.U 3 + m.U 4 - m.W 2 3 + m.W 2 4) := h17
  have a18 : 0 < (-m.U 1 + m.U 2 - m.W 1 3 + m.W 2 3) := h18
  have a19 : 0 < (-m.U 0 + m.U 1 - m.W 0 3 + m.W 1 3) := h19
  have a20 : 0 < (-m.U 0 + m.U 1 + m.W 0 3 - m.W 1 3) := h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 8 * a0 + 2 * a1 + a2 + a3 + 2 * a4 + 2 * a5 + 4 * a6 + a7 + 2 * a8 + 3 * a9 + a10 + 3 * a11 + 3 * a12 + a13 + 3 * a14 + 4 * a15 + 2 * a16 + 2 * a17 + 4 * a18 + 5 * a19 + 3 * a20

theorem c34745 (m : Model) : 0 < v2958 m → 0 < v2746 m → 0 < v2576 m → 0 < v2224 m → 0 < v2220 m → 0 < v2188 m → 0 < v2176 m → 0 < v2141 m → 0 < v2139 m → 0 < v2103 m → 0 < v2097 m → 0 < v1573 m → 0 < v1540 m → 0 < v1539 m → 0 < v1522 m → 0 < v1487 m → 0 < v1480 m → 0 < v1469 m → 0 < v1453 m → 0 < v1442 m → 0 < v1441 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (-m.U 3 - m.U 6) := h0
  have a1 : 0 < (-m.W 1 5 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h1
  have a2 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 5 - m.W 3 4 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 2 + m.W 0 4 - m.W 2 6 - m.W 4 6) := h7
  have a8 : 0 < (m.W 0 2 + m.W 0 6 - m.W 2 4 - m.W 4 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 4 + m.W 2 5 - m.W 4 5) := h9
  have a10 : 0 < (m.W 0 4 + m.W 0 5 - m.W 2 4 - m.W 2 5) := h10
  have a11 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 - m.W 3 5 + m.W 3 6) := h12
  have a13 : 0 < (-m.U 5 + m.U 6 + m.W 3 5 - m.W 3 6) := h13
  have a14 : 0 < (-m.U 4 + m.U 5 + m.W 3 4 - m.W 3 5) := h14
  have a15 : 0 < (-m.U 2 + m.U 3 + m.W 2 4 - m.W 3 4) := h15
  have a16 : 0 < (-m.U 2 + m.U 3 - m.W 0 2 + m.W 0 3) := h16
  have a17 : 0 < (-m.U 1 + m.U 2 + m.W 1 5 - m.W 2 5) := h17
  have a18 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h18
  have a19 : 0 < (-m.U 0 + m.U 1 + m.W 0 2 - m.W 1 2) := h19
  have a20 : 0 < (-m.U 0 + m.U 1 - m.W 0 1 + m.W 1 1) := h20
  apply (lt_irrefl (0:ℝ))
  linear_combination 8 * a0 + 3 * a1 + a2 + 2 * a3 + 2 * a4 + 4 * a5 + 3 * a6 + 2 * a7 + a8 + a9 + a10 + 2 * a11 + 3 * a12 + 5 * a13 + 4 * a14 + 2 * a15 + 2 * a16 + 4 * a17 + 3 * a18 + a19 + 3 * a20

theorem c34782 (m : Model) : 0 < v2977 m → 0 < v2931 m → 0 < v2463 m → 0 < v2102 m → 0 < v1897 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v1794 m → ¬ 0 < v1841 m → ¬ 0 < v2011 m → ¬ 0 < v2082 m → ¬ 0 < v2596 m → ¬ 0 < v2682 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 2 2 + m.W 2 3 - 2 * m.W 2 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 3 - m.W 0 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 4 * a1 + a2 + 2 * a3 + 2 * a4 + 3 * a5 + 3 * a6 + 4 * a7 + 2 * a8 + 6 * a9 + 5 * a10 + 2 * a11 + 3 * a12 + 2 * a13 + a14 + 4 * a15 + a16 + a17

theorem c34783 (m : Model) : 0 < v2980 m → 0 < v2543 m → 0 < v2222 m → 0 < v2186 m → 0 < v1573 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1764 m → ¬ 0 < v2276 m → ¬ 0 < v2394 m → ¬ 0 < v2524 m → ¬ 0 < v2563 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-2 * m.W 1 4 + m.W 3 4 + m.W 4 4) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 3 + m.W 1 4 - m.W 2 3 - m.W 2 6 + m.W 3 4 - m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + 2 * a3 + 4 * a4 + 5 * a5 + 2 * a6 + 6 * a7 + 4 * a8 + 3 * a9 + 3 * a10 + a11 + a12 + 2 * a13 + 4 * a14 + a15 + 3 * a16 + 2 * a17

theorem c34829 (m : Model) : 0 < v2509 m → 0 < v1729 m → ¬ 0 < v2049 m → ¬ 0 < v3038 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h0
  have a1 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h1
  have a2 : (m.U 0 - m.U 2 - m.U 3 + m.U 6) ≤ 0 := le_of_not_gt h2
  have a3 : (-m.U 1 - m.U 6) ≤ 0 := le_of_not_gt h3
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3

theorem c34869 (m : Model) : 0 < v3039 m → 0 < v2882 m → 0 < v2543 m → 0 < v1573 m → 0 < v1547 m → 0 < v1531 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1764 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2451 m → ¬ 0 < v2808 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 1 - m.W 6 6) := h0
  have a1 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 4 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h4
  have a5 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h11
  have a12 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 6 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 2 6 - m.W 3 4) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + 2 * a16

theorem c34952 (m : Model) : 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2102 m → 0 < v2068 m → 0 < v1869 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v2963 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h3
  have a4 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h4
  have a5 : 0 < (-m.U 0 - m.U 1 - m.U 4 - m.U 6) := h5
  have a6 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h6
  have a7 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h7
  have a8 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : (-m.U 1 + m.U 3) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + a11 + a12 + a13 + a14


end RectangularCircumradii.Signed.SevenMix
