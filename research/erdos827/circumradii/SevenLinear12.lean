import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c33806 (m : Model) : 0 < v2891 m → 0 < v2463 m → 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v2096 m → 0 < v1947 m → 0 < v1919 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1635 m → ¬ 0 < v1916 m → ¬ 0 < v2274 m → ¬ 0 < v2295 m → ¬ 0 < v2604 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (m.W 0 2 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 2 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h8
  have a9 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h9
  have a10 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h10
  have a11 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h13
  have a14 : (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 2 + m.W 1 4 - m.W 2 3 + m.W 2 4 - m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + a1 + 2 * a2 + 2 * a3 + 4 * a4 + 3 * a5 + 3 * a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + a18

theorem c33807 (m : Model) : 0 < v2576 m → 0 < v2547 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v1936 m → 0 < v1918 m → 0 < v1613 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1796 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2402 m → ¬ 0 < v2713 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (-m.W 0 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 4 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h10
  have a11 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 3 - m.W 1 4 + m.W 2 4 + m.W 2 5 - m.W 3 4 + m.W 4 5) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 + m.W 0 4 - m.W 0 5 - m.W 0 6 + m.W 1 4 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 3 * a1 + 4 * a2 + 2 * a3 + 2 * a4 + a5 + 3 * a6 + 2 * a7 + 3 * a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + a18

theorem c33840 (m : Model) : 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v2182 m → 0 < v1923 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1717 m → ¬ 0 < v1843 m → ¬ 0 < v2010 m → ¬ 0 < v2154 m → ¬ 0 < v2363 m → ¬ 0 < v2653 m → ¬ 0 < v2775 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h3
  have a4 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 - m.W 0 5 + m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + a1 + a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + a8 + 3 * a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17

theorem c33841 (m : Model) : 0 < v2463 m → 0 < v2457 m → 0 < v1921 m → 0 < v1903 m → 0 < v1897 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1596 m → ¬ 0 < v1876 m → ¬ 0 < v2011 m → ¬ 0 < v2370 m → ¬ 0 < v2561 m → ¬ 0 < v2655 m → ¬ 0 < v2761 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h9
  have a10 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 3 * a1 + 2 * a2 + a3 + a4 + 3 * a5 + 2 * a6 + 2 * a7 + a8 + 2 * a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17

theorem c33854 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2222 m → 0 < v2163 m → 0 < v1947 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1456 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v1715 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2371 m → ¬ 0 < v2653 m → ¬ 0 < v2775 m → ¬ 0 < v2844 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h8
  have a9 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h9
  have a10 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + a2 + 2 * a3 + 3 * a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14 + 2 * a15 + a16 + a17 + a18 + a19 + a20

theorem c33855 (m : Model) : 0 < v2463 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1881 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1722 m → ¬ 0 < v1914 m → ¬ 0 < v2011 m → ¬ 0 < v2370 m → ¬ 0 < v2561 m → ¬ 0 < v2773 m → ¬ 0 < v2833 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h4
  have a5 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h6
  have a7 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h9
  have a10 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h10
  have a11 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h11
  have a12 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h12
  have a13 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h13
  have a14 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 0 6 + m.W 2 3 - m.W 5 6) ≤ 0 := le_of_not_gt h20
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + a2 + 3 * a3 + 2 * a4 + a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + 2 * a18 + a19 + a20

theorem c33858 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1810 m → ¬ 0 < v1842 m → ¬ 0 < v1914 m → ¬ 0 < v1920 m → ¬ 0 < v2011 m → ¬ 0 < v2116 m → ¬ 0 < v2253 m → ¬ 0 < v2594 m → ¬ 0 < v2615 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 6 - m.W 2 5 + m.W 2 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + 2 * a14 + a15 + a16

theorem c33859 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1725 m → ¬ 0 < v1916 m → ¬ 0 < v1925 m → ¬ 0 < v2051 m → ¬ 0 < v2114 m → ¬ 0 < v2295 m → ¬ 0 < v2363 m → ¬ 0 < v2396 m → ¬ 0 < v2410 m → ¬ 0 < v2564 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + 2 * a5 + a6 + a7 + a8 + a9 + 2 * a10 + 2 * a11 + a12 + a13 + 2 * a14 + a15 + 2 * a16

theorem c33860 (m : Model) : 0 < v1496 m → 0 < v1495 m → ¬ 0 < v1842 m → ¬ 0 < v1914 m → ¬ 0 < v2116 m → ¬ 0 < v2253 m → ¬ 0 < v2334 m → ¬ 0 < v2448 m → ¬ 0 < v2561 m → ¬ 0 < v2615 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h2
  have a3 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h3
  have a4 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h5
  have a6 : (-m.W 0 2 - m.W 0 6 + m.W 2 4 + m.W 2 5 - m.W 2 6 + m.W 4 5) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 2 * a4 + a5 + a6 + 2 * a7 + a8 + 2 * a9 + a10 + a11

theorem c33861 (m : Model) : 0 < v1475 m → 0 < v1455 m → ¬ 0 < v1694 m → ¬ 0 < v1725 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2051 m → ¬ 0 < v2114 m → ¬ 0 < v2208 m → ¬ 0 < v2363 m → ¬ 0 < v2410 m → ¬ 0 < v2564 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h1
  have a2 : (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) ≤ 0 := le_of_not_gt h2
  have a3 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h3
  have a4 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h4
  have a5 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 5 - m.W 3 4) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + 2 * a8 + a9 + 2 * a10 + a11

theorem c33868 (m : Model) : 0 < v2457 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1844 m → ¬ 0 < v1880 m → ¬ 0 < v1914 m → ¬ 0 < v2116 m → ¬ 0 < v2253 m → ¬ 0 < v2561 m → ¬ 0 < v2594 m → ¬ 0 < v2615 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (m.W 0 3 + m.W 0 4 - m.W 1 3 - m.W 1 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 6 - m.W 2 4 + m.W 2 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 3 * a1 + 4 * a2 + 4 * a3 + 4 * a4 + 4 * a5 + 4 * a6 + a7 + 3 * a8 + a9 + 2 * a10 + a11 + 5 * a12 + a13 + 2 * a14 + 2 * a15 + 2 * a16

theorem c33869 (m : Model) : 0 < v2226 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1764 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2051 m → ¬ 0 < v2114 m → ¬ 0 < v2165 m → ¬ 0 < v2363 m → ¬ 0 < v2396 m → ¬ 0 < v2410 m → ¬ 0 < v2562 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 4 + m.W 0 5 - m.W 2 4 - m.W 2 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 3 - m.W 1 5 + m.W 2 3 + m.W 2 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + 4 * a2 + 4 * a3 + 4 * a4 + 4 * a5 + 3 * a6 + 2 * a7 + 5 * a8 + a9 + a10 + 2 * a11 + 3 * a12 + 2 * a13 + a14 + 2 * a15 + a16

theorem c33886 (m : Model) : 0 < v2873 m → 0 < v2543 m → 0 < v2537 m → 0 < v2186 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1796 m → ¬ 0 < v2051 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 0 2 + m.W 0 4 - m.W 0 5 - m.W 0 6 + m.W 2 4 - m.W 5 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h7
  have a8 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h12
  have a13 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 3 * a1 + 3 * a2 + 3 * a3 + 2 * a4 + 2 * a5 + a6 + 2 * a7 + 2 * a8 + 2 * a9 + a10 + 2 * a11 + 2 * a12 + a13 + a14 + a15 + a16 + 2 * a17

theorem c33890 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2182 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1731 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2051 m → ¬ 0 < v2295 m → ¬ 0 < v2410 m → ¬ 0 < v2844 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h2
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
  have a14 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h20
  have a21 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h21
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + 2 * a9 + 5 * a10 + 8 * a11 + 5 * a12 + a13 + a14 + 3 * a15 + a16 + 2 * a17 + a18 + 2 * a19 + 2 * a20 + 2 * a21

theorem c33891 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1903 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1722 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2253 m → ¬ 0 < v2561 m → ¬ 0 < v2615 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h2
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
  have a14 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h19
  have a20 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h20
  have a21 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h21
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + a2 + a3 + a4 + 5 * a5 + a6 + 8 * a7 + 5 * a8 + a9 + a10 + 2 * a11 + a12 + a13 + 2 * a14 + 2 * a15 + a16 + a17 + 2 * a18 + 3 * a19 + 2 * a20 + a21

theorem c33892 (m : Model) : 0 < v2931 m → 0 < v2543 m → 0 < v1924 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1916 m → ¬ 0 < v2295 m → ¬ 0 < v2410 m → ¬ 0 < v2514 m → ¬ 0 < v2531 m → ¬ 0 < v2653 m → ¬ 0 < v2881 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 6 + m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + 4 * a7 + 4 * a8 + 6 * a9 + 5 * a10 + 2 * a11 + a12 + 2 * a13 + 2 * a14 + a15 + a16 + 2 * a17 + 2 * a18 + a19

theorem c33893 (m : Model) : 0 < v2102 m → 0 < v1922 m → 0 < v1573 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v1571 m → ¬ 0 < v1603 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2011 m → ¬ 0 < v2076 m → ¬ 0 < v2093 m → ¬ 0 < v2615 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h2
  have a3 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 5 + m.W 0 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + 5 * a3 + 6 * a4 + 4 * a5 + a6 + a7 + 4 * a8 + a9 + a10 + a11 + 2 * a12 + 2 * a13 + a14 + 2 * a15 + a16 + a17 + 2 * a18 + 2 * a19

theorem c33898 (m : Model) : 0 < v2931 m → 0 < v2543 m → 0 < v2537 m → 0 < v2186 m → 0 < v2182 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1843 m → ¬ 0 < v1850 m → ¬ 0 < v2034 m → ¬ 0 < v2051 m → ¬ 0 < v2364 m → ¬ 0 < v2410 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + 3 * a3 + 2 * a4 + a5 + 3 * a6 + 4 * a7 + 4 * a8 + 3 * a9 + a10 + a11 + a12 + 3 * a13 + 2 * a14 + 3 * a15 + a16

theorem c33899 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1903 m → 0 < v1897 m → 0 < v1573 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v2011 m → ¬ 0 < v2236 m → ¬ 0 < v2253 m → ¬ 0 < v2561 m → ¬ 0 < v2575 m → ¬ 0 < v2615 m → ¬ 0 < v2762 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + 3 * a3 + 2 * a4 + 3 * a5 + 4 * a6 + 4 * a7 + 3 * a8 + a9 + a10 + a11 + 3 * a12 + a13 + a14 + 3 * a15 + 2 * a16

theorem c33908 (m : Model) : 0 < v2882 m → 0 < v2543 m → 0 < v2537 m → 0 < v1947 m → 0 < v1573 m → 0 < v1514 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1796 m → ¬ 0 < v1843 m → ¬ 0 < v1851 m → ¬ 0 < v2051 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 4 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h12
  have a13 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 6 * a1 + 3 * a2 + 2 * a3 + 2 * a4 + a5 + 2 * a6 + 2 * a7 + a8 + 2 * a9 + 3 * a10 + 4 * a11 + 2 * a12 + a13 + a14 + a15 + a16 + a17 + a18 + 2 * a19

theorem c33922 (m : Model) : 0 < v2543 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1574 m → ¬ 0 < v1764 m → ¬ 0 < v1954 m → ¬ 0 < v2116 m → ¬ 0 < v2394 m → ¬ 0 < v2448 m → ¬ 0 < v2527 m → ¬ 0 < v2653 m → ¬ 0 < v2844 m → ¬ 0 < v2933 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 6 + m.W 2 4) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + a6 + a7 + a8 + a9 + a10 + a11 + 2 * a12 + 2 * a13 + a14 + a15 + a16

theorem c33968 (m : Model) : 0 < v2932 m → 0 < v2543 m → 0 < v2537 m → 0 < v2186 m → 0 < v2182 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1717 m → ¬ 0 < v1843 m → ¬ 0 < v1890 m → ¬ 0 < v1956 m → ¬ 0 < v2034 m → ¬ 0 < v2364 m → ¬ 0 < v2410 m → ¬ 0 < v2514 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 1 3 - m.W 1 4 - m.W 1 5 + m.W 1 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6 + 4 * a7 + 7 * a8 + 4 * a9 + 3 * a10 + 2 * a11 + a12 + a13 + a14 + 2 * a15 + 3 * a16 + 3 * a17

theorem c33969 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1903 m → 0 < v1897 m → 0 < v1572 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v2076 m → ¬ 0 < v2175 m → ¬ 0 < v2236 m → ¬ 0 < v2561 m → ¬ 0 < v2615 m → ¬ 0 < v2762 m → ¬ 0 < v2794 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 2 - m.W 1 5 - m.W 2 5 + m.W 3 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 4 * a5 + 7 * a6 + 4 * a7 + a8 + a9 + 3 * a10 + a11 + a12 + 2 * a13 + 3 * a14 + 2 * a15 + a16 + 3 * a17

theorem c33986 (m : Model) : 0 < v2935 m → 0 < v2931 m → 0 < v2882 m → 0 < v2543 m → 0 < v1947 m → 0 < v1514 m → 0 < v1496 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1851 m → ¬ 0 < v1882 m → ¬ 0 < v2116 m → ¬ 0 < v2295 m → ¬ 0 < v2484 m → ¬ 0 < v2563 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 3 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 3 + m.W 1 4 - m.W 2 3 - m.W 2 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 5 * a2 + 6 * a3 + 3 * a4 + a5 + 2 * a6 + 3 * a7 + a8 + a9 + 2 * a10 + a11 + a12 + 2 * a13 + 2 * a14

theorem c33987 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1604 m → 0 < v1573 m → 0 < v1570 m → 0 < v1514 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1810 m → ¬ 0 < v1841 m → ¬ 0 < v2114 m → ¬ 0 < v2164 m → ¬ 0 < v2482 m → ¬ 0 < v2573 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 2 5 - m.W 4 5) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h3
  have a4 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 3 - m.W 1 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 6 * a0 + 3 * a1 + 5 * a2 + 2 * a3 + 2 * a4 + 3 * a5 + 2 * a6 + a7 + a8 + 2 * a9 + a10 + 2 * a11 + 2 * a12 + a13 + a14

theorem c34016 (m : Model) : 0 < v2102 m → 0 < v1570 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1572 m → ¬ 0 < v1716 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v2244 m → ¬ 0 < v2371 m → ¬ 0 < v2596 m → ¬ 0 < v2853 m → ¬ 0 < v2934 m → False := by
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
  have a9 : (m.W 0 3 + m.W 0 5 - m.W 1 2 - m.W 1 5 - m.W 2 5 + m.W 3 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 + m.W 0 4 - m.W 2 3 + m.W 2 4 - m.W 2 6 - m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + 2 * a1 + a2 + a3 + 5 * a4 + a5 + 5 * a6 + 4 * a7 + 2 * a8 + a9 + a10 + 2 * a11 + 2 * a12 + a13 + a14 + 2 * a15 + a16 + 2 * a17 + 2 * a18

theorem c34045 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2182 m → 0 < v2176 m → 0 < v1947 m → 0 < v1923 m → 0 < v1573 m → 0 < v1514 m → 0 < v1454 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2370 m → ¬ 0 < v2491 m → ¬ 0 < v2516 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 5 + m.W 1 5 - m.W 2 4) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 4 * a0 + a1 + 2 * a2 + 2 * a3 + 2 * a4 + a5 + a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11 + 2 * a12 + a13 + a14 + a15

theorem c34060 (m : Model) : 0 < v2935 m → 0 < v2543 m → 0 < v2186 m → 0 < v1947 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1731 m → ¬ 0 < v1851 m → ¬ 0 < v2042 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → ¬ 0 < v2484 m → ¬ 0 < v2773 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 3 - m.W 0 4 + m.W 2 4 + m.W 2 6 - m.W 3 4 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 3 + m.W 1 4 - m.W 2 3 - m.W 2 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 5 * a2 + 3 * a3 + a4 + 2 * a5 + 3 * a6 + 2 * a7 + 3 * a8 + a9 + a10 + 2 * a11 + a12 + a13 + 2 * a14 + a15

theorem c34061 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1897 m → 0 < v1570 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v2244 m → ¬ 0 < v2371 m → ¬ 0 < v2482 m → ¬ 0 < v2573 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 4 - m.W 2 3 + m.W 2 4 - m.W 2 6 - m.W 3 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 3 - m.W 1 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 3 * a1 + 5 * a2 + 2 * a3 + 3 * a4 + 2 * a5 + 3 * a6 + 2 * a7 + a8 + a9 + a10 + 2 * a11 + a12 + 2 * a13 + a14 + a15

theorem c34067 (m : Model) : 0 < v2547 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2186 m → 0 < v1573 m → 0 < v1514 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1654 m → ¬ 0 < v1796 m → ¬ 0 < v1843 m → ¬ 0 < v1914 m → ¬ 0 < v2051 m → ¬ 0 < v2276 m → ¬ 0 < v2295 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have a0 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h4
  have a5 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h8
  have a9 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h14
  have a15 : (-m.W 0 4 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 5) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h19
  have a20 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h20
  have a21 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h21
  apply (lt_irrefl (0:ℝ))
  linear_combination 7 * a0 + 7 * a1 + 5 * a2 + 2 * a3 + a4 + 3 * a5 + a6 + 2 * a7 + 2 * a8 + 2 * a9 + 5 * a10 + 6 * a11 + 6 * a12 + 5 * a13 + 2 * a14 + 2 * a15 + 3 * a16 + a17 + 2 * a18 + a19 + 3 * a20 + a21

theorem c34093 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2182 m → 0 < v2176 m → 0 < v1947 m → 0 < v1923 m → 0 < v1573 m → 0 < v1454 m → ¬ 0 < v2050 m → ¬ 0 < v2154 m → ¬ 0 < v2491 m → ¬ 0 < v2653 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 1 - m.W 0 6 + m.W 1 2 + m.W 1 3 - m.W 1 6 + m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 5 + m.W 1 5 - m.W 2 4) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 3 * a0 + a1 + a2 + a3 + 2 * a4 + a5 + 2 * a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c34126 (m : Model) : 0 < v2463 m → 0 < v2439 m → 0 < v1918 m → 0 < v1903 m → 0 < v1897 m → 0 < v1842 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1754 m → ¬ 0 < v1876 m → ¬ 0 < v1913 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 4 * a1 + 2 * a2 + a3 + 4 * a4 + a5 + a6 + 2 * a7 + 3 * a8 + 3 * a9 + a10 + a11 + a12 + a13 + a14

theorem c34127 (m : Model) : 0 < v2564 m → 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v1919 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1915 m → ¬ 0 < v2051 m → ¬ 0 < v2154 m → ¬ 0 < v2676 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (m.W 0 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 4 * a2 + 4 * a3 + a4 + 2 * a5 + a6 + 3 * a7 + 3 * a8 + 2 * a9 + a10 + a11 + a12 + a13 + a14

theorem c34134 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1725 m → ¬ 0 < v1850 m → ¬ 0 < v1916 m → ¬ 0 < v1925 m → ¬ 0 < v2051 m → ¬ 0 < v2114 m → ¬ 0 < v2363 m → ¬ 0 < v2410 m → ¬ 0 < v2564 m → ¬ 0 < v2653 m → ¬ 0 < v2874 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + 2 * a5 + a6 + 2 * a7 + a8 + a9 + a10 + 2 * a11 + a12 + 2 * a13 + a14 + a15 + a16 + 2 * a17

theorem c34135 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1596 m → ¬ 0 < v1603 m → ¬ 0 < v1842 m → ¬ 0 < v1914 m → ¬ 0 < v1920 m → ¬ 0 < v2011 m → ¬ 0 < v2116 m → ¬ 0 < v2253 m → ¬ 0 < v2575 m → ¬ 0 < v2615 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 6 - m.W 2 5 + m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h16
  have a17 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h17
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + 2 * a12 + a13 + 2 * a14 + 2 * a15 + a16 + a17


end RectangularCircumradii.Signed.SevenMix
