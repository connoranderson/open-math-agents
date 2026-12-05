import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c32719 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1605 m → ¬ 0 < v1722 m → ¬ 0 < v1914 m → ¬ 0 < v2313 m → ¬ 0 < v2370 m → ¬ 0 < v2561 m → ¬ 0 < v2840 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (m.W 0 2 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 4 - m.W 1 4 + m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + 2 * a11 + a12 + a13

theorem c32720 (m : Model) : 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1683 m → ¬ 0 < v1725 m → ¬ 0 < v1731 m → ¬ 0 < v1916 m → ¬ 0 < v2114 m → ¬ 0 < v2410 m → ¬ 0 < v2844 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h0
  have a1 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h1
  have a2 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h5
  have a6 : (-m.W 0 2 - m.W 0 5 + m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 5 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c32721 (m : Model) : 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → ¬ 0 < v1603 m → ¬ 0 < v1722 m → ¬ 0 < v1914 m → ¬ 0 < v2116 m → ¬ 0 < v2321 m → ¬ 0 < v2615 m → ¬ 0 < v2840 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 5 - m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + 2 * a10 + a11 + a12 + a13

theorem c32724 (m : Model) : 0 < v2576 m → 0 < v2547 m → 0 < v2364 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1724 m → ¬ 0 < v1810 m → ¬ 0 < v2371 m → ¬ 0 < v2722 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h3
  have a4 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h4
  have a5 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h7
  have a8 : (m.W 0 3 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12

theorem c32725 (m : Model) : 0 < v2762 m → 0 < v2096 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1495 m → 0 < v1457 m → ¬ 0 < v1603 m → ¬ 0 < v1644 m → ¬ 0 < v2295 m → ¬ 0 < v2773 m → ¬ 0 < v2842 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) := h0
  have a1 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 2 4 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12

theorem c32729 (m : Model) : 0 < v2102 m → 0 < v1903 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1605 m → ¬ 0 < v1762 m → ¬ 0 < v2561 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (m.W 0 2 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 3 - m.W 0 4 + m.W 1 4 + m.W 1 5 - m.W 3 4 + m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + 2 * a4 + a5 + a6 + a7 + a8 + a9 + a10 + 2 * a11 + a12 + a13 + a14

theorem c32731 (m : Model) : 0 < v2102 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1603 m → ¬ 0 < v1810 m → ¬ 0 < v2011 m → ¬ 0 < v2253 m → ¬ 0 < v2602 m → ¬ 0 < v2615 m → ¬ 0 < v2761 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h1
  have a2 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h4
  have a5 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 5 + m.W 3 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 3 * a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c32732 (m : Model) : 0 < v2543 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1954 m → ¬ 0 < v2051 m → ¬ 0 < v2363 m → ¬ 0 < v2404 m → ¬ 0 < v2410 m → ¬ 0 < v2653 m → ¬ 0 < v2881 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h1
  have a2 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 2 - m.W 0 5 - m.W 2 5 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 3 + m.W 1 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + 3 * a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14 + 2 * a15

theorem c32746 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2186 m → 0 < v2182 m → 0 < v1947 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2676 m → ¬ 0 < v2874 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c32747 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1903 m → 0 < v1897 m → 0 < v1514 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1596 m → ¬ 0 < v1754 m → ¬ 0 < v1876 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h4
  have a5 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h5
  have a6 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h10
  have a11 : (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12 + a13 + a14

theorem c32748 (m : Model) : 0 < v2543 m → 0 < v2182 m → 0 < v1947 m → 0 < v1923 m → 0 < v1455 m → ¬ 0 < v1843 m → ¬ 0 < v1924 m → ¬ 0 < v2034 m → ¬ 0 < v2653 m → ¬ 0 < v2876 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h3
  have a4 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h4
  have a5 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h5
  have a6 : (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 4 - m.W 2 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 1 2 + m.W 1 4 - m.W 1 5 - m.W 1 6 + m.W 2 4 - m.W 5 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9

theorem c32749 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1921 m → 0 < v1903 m → 0 < v1496 m → ¬ 0 < v1594 m → ¬ 0 < v1922 m → ¬ 0 < v2011 m → ¬ 0 < v2236 m → ¬ 0 < v2561 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h2
  have a3 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 2 4 + m.W 2 5 + m.W 4 5) ≤ 0 := le_of_not_gt h5
  have a6 : (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 4 - m.W 2 6 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9

theorem c32754 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v2096 m → 0 < v1907 m → 0 < v1903 m → 0 < v1897 m → 0 < v1514 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1876 m → ¬ 0 < v2011 m → ¬ 0 < v2615 m → ¬ 0 < v2832 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 3 * a5 + 4 * a6 + a7 + a8 + a9 + 2 * a10 + a11 + 2 * a12 + a13 + a14 + a15 + a16

theorem c32755 (m : Model) : 0 < v2547 m → 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2186 m → 0 < v2182 m → 0 < v2176 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1717 m → ¬ 0 < v1730 m → ¬ 0 < v2154 m → ¬ 0 < v2410 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 1 + m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 1 5 + m.W 2 3) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + 4 * a4 + 3 * a5 + 2 * a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + 2 * a14 + a15 + a16

theorem c32756 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v2078 m → 0 < v1907 m → 0 < v1903 m → 0 < v1897 m → 0 < v1514 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1876 m → ¬ 0 < v2011 m → ¬ 0 < v2273 m → ¬ 0 < v2832 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 2 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + 2 * a3 + 2 * a4 + 3 * a5 + 4 * a6 + a7 + a8 + a9 + 2 * a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c32757 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2519 m → 0 < v2226 m → 0 < v2186 m → 0 < v2182 m → 0 < v2176 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1717 m → ¬ 0 < v1730 m → ¬ 0 < v1795 m → ¬ 0 < v2154 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 4 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h5
  have a6 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h9
  have a10 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h10
  have a11 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h11
  have a12 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + 2 * a2 + 2 * a3 + 4 * a4 + 3 * a5 + 2 * a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c32762 (m : Model) : 0 < v1496 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1568 m → ¬ 0 < v1722 m → ¬ 0 < v1914 m → ¬ 0 < v2321 m → ¬ 0 < v2596 m → ¬ 0 < v2615 m → ¬ 0 < v2853 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a0 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : (m.W 0 3 - m.W 1 2) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 3 - m.W 0 5 + m.W 1 4 + m.W 1 5 - m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 1 + m.W 0 5 - m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 1 5 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 2 4 + m.W 2 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 3 * a1 + a2 + a3 + a4 + a5 + 2 * a6 + 2 * a7 + a8 + 2 * a9 + a10 + a11 + a12

theorem c32780 (m : Model) : 0 < v2102 m → 0 < v1922 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1762 m → ¬ 0 < v1810 m → ¬ 0 < v2011 m → ¬ 0 < v2682 m → ¬ 0 < v2761 m → ¬ 0 < v2840 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h1
  have a2 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h2
  have a3 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h3
  have a4 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h9
  have a10 : (-m.W 0 3 - m.W 0 4 + m.W 1 4 + m.W 1 5 - m.W 3 4 + m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 2 - m.W 0 3 + m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 3 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 0 2 + m.W 0 3 - m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c32781 (m : Model) : 0 < v2543 m → 0 < v1924 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1475 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1725 m → ¬ 0 < v1764 m → ¬ 0 < v2295 m → ¬ 0 < v2363 m → ¬ 0 < v2653 m → ¬ 0 < v2684 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h9
  have a10 : (m.W 0 3 + m.W 0 6 - m.W 1 4 - m.W 1 6 + m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 3 - m.W 1 6 + m.W 2 4 + m.W 2 6 - m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 2 + m.W 1 5 - m.W 2 3 + m.W 2 5 - m.W 2 6 - m.W 3 6) ≤ 0 := le_of_not_gt h15
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

theorem c32786 (m : Model) : 0 < v2842 m → 0 < v2536 m → 0 < v2503 m → 0 < v2457 m → 0 < v2226 m → 0 < v2222 m → 0 < v2198 m → 0 < v1937 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1476 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1875 m → ¬ 0 < v2051 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 3 6) := h0
  have a1 : 0 < (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 5 - m.W 4 5) := h2
  have a3 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h5
  have a6 : 0 < (-m.W 0 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h8
  have a9 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h9
  have a10 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h10
  have a11 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h11
  have a12 : 0 < (m.W 1 4 - m.W 1 5 - m.W 2 4 + m.W 2 5) := h12
  have a13 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h13
  have a14 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h14
  have a15 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + 4 * a5 + 2 * a6 + a7 + a8 + a9 + 2 * a10 + a11 + a12 + 3 * a13 + 4 * a14 + a15 + a16

theorem c32787 (m : Model) : 0 < v2502 m → 0 < v2463 m → 0 < v2457 m → 0 < v2439 m → 0 < v2226 m → 0 < v2107 m → 0 < v1946 m → 0 < v1724 m → 0 < v1496 m → 0 < v1477 m → 0 < v1476 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v2153 m → ¬ 0 < v2253 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 1 2 + m.W 1 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h2
  have a3 : 0 < (m.W 1 3 - m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 + m.W 2 4 - m.W 2 5) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 4 - m.W 1 5 + m.W 3 5 - m.W 4 5) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 1 4 - m.W 1 5 - m.W 2 4 + m.W 2 5) := h10
  have a11 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h11
  have a12 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h14
  have a15 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 4 * a1 + a2 + 2 * a3 + a4 + a5 + a6 + 2 * a7 + 4 * a8 + 3 * a9 + a10 + a11 + a12 + 2 * a13 + a14 + a15 + a16

theorem c32793 (m : Model) : 0 < v2762 m → 0 < v2463 m → 0 < v2186 m → 0 < v2096 m → 0 < v1867 m → 0 < v1496 m → 0 < v1495 m → 0 < v1457 m → ¬ 0 < v1717 m → ¬ 0 < v1795 m → ¬ 0 < v2095 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 5 - m.W 0 6 + m.W 2 4 + m.W 2 6 + m.W 4 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

theorem c32794 (m : Model) : 0 < v2576 m → 0 < v2537 m → 0 < v2364 m → 0 < v1897 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v2004 m → ¬ 0 < v2273 m → ¬ 0 < v2482 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 2 4 - m.W 2 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 1 5 - m.W 1 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 3 - m.W 1 4 + m.W 2 3 + m.W 2 5 - m.W 3 4 + m.W 3 5) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c32796 (m : Model) : 0 < v2463 m → 0 < v2457 m → 0 < v2439 m → 0 < v2106 m → 0 < v1946 m → 0 < v1903 m → 0 < v1897 m → 0 < v1879 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1876 m → ¬ 0 < v1913 m → ¬ 0 < v2832 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h1
  have a2 : 0 < (m.W 1 3 - m.W 2 6) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h5
  have a6 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 4 - m.W 1 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h9
  have a10 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h10
  have a11 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h11
  have a12 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h12
  have a13 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h13
  have a14 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h14
  have a15 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h15
  have a16 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h16
  have a17 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + 2 * a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19

theorem c32797 (m : Model) : 0 < v2537 m → 0 < v2226 m → 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v2158 m → 0 < v1937 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1717 m → ¬ 0 < v1915 m → ¬ 0 < v2154 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have a0 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 4 + m.W 3 5) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h5
  have a6 : 0 < (-m.W 0 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h8
  have a9 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h9
  have a10 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h10
  have a11 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h11
  have a12 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h12
  have a13 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h13
  have a14 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h14
  have a15 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h15
  have a16 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h16
  have a17 : (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h17
  have a18 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h18
  have a19 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h19
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + 2 * a15 + a16 + a17 + a18 + a19

theorem c32798 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1918 m → 0 < v1897 m → 0 < v1514 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1754 m → ¬ 0 < v1876 m → ¬ 0 < v2573 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13

theorem c32799 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2186 m → 0 < v1919 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1851 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2676 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c32800 (m : Model) : 0 < v2457 m → 0 < v2106 m → 0 < v2102 m → 0 < v1918 m → 0 < v1897 m → 0 < v1514 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1754 m → ¬ 0 < v1876 m → ¬ 0 < v2173 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 4 + m.W 0 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 2 * a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13

theorem c32801 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2226 m → 0 < v2186 m → 0 < v1919 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1454 m → ¬ 0 < v1891 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2676 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (m.W 0 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : (m.W 0 2 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + 2 * a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c32802 (m : Model) : 0 < v2102 m → 0 < v2096 m → 0 < v1946 m → 0 < v1936 m → 0 < v1897 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1754 m → ¬ 0 < v1841 m → ¬ 0 < v1876 m → ¬ 0 < v2162 m → ¬ 0 < v2794 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h4
  have a5 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 5 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 3 - m.W 0 5 + m.W 2 3 + m.W 2 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 2 - m.W 1 3 + m.W 1 4 + m.W 1 6 - m.W 2 3 + m.W 4 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 2 * a4 + a5 + 2 * a6 + 2 * a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13

theorem c32803 (m : Model) : 0 < v2547 m → 0 < v2543 m → 0 < v2186 m → 0 < v1947 m → 0 < v1937 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1884 m → ¬ 0 < v1956 m → ¬ 0 < v2154 m → ¬ 0 < v2563 m → ¬ 0 < v2676 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have a0 : 0 < (m.W 1 4 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h8
  have a9 : (m.W 0 3 + m.W 0 4 - m.W 1 3 - m.W 1 6 + m.W 3 4 - m.W 3 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 5 + m.W 2 5 - m.W 3 4 - m.W 3 5 - m.W 4 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 4 - m.W 1 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + a3 + a4 + 2 * a5 + 2 * a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + a13

theorem c32804 (m : Model) : 0 < v2762 m → 0 < v2463 m → 0 < v1919 m → 0 < v1882 m → 0 < v1867 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → ¬ 0 < v1881 m → ¬ 0 < v2154 m → ¬ 0 < v2596 m → ¬ 0 < v2773 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 4 + m.W 1 5 - m.W 2 4 + m.W 3 5) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 1 6) := h2
  have a3 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 3 + m.W 1 6 - m.W 3 4 + m.W 3 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 + m.W 1 4 - m.W 1 5) := h4
  have a5 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h5
  have a6 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h6
  have a7 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h7
  have a8 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h8
  have a9 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h9
  have a10 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h10
  have a11 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 6 + m.W 2 4 - m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + a7 + 2 * a8 + 2 * a9 + 2 * a10 + a11 + a12 + a13 + a14

theorem c32805 (m : Model) : 0 < v2576 m → 0 < v2364 m → 0 < v2222 m → 0 < v2164 m → 0 < v1918 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1876 m → ¬ 0 < v2163 m → ¬ 0 < v2371 m → ¬ 0 < v2394 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 1 5 - m.W 1 6 + m.W 2 5 + m.W 2 6) := h0
  have a1 : 0 < (m.W 1 3 + m.W 1 5 - m.W 2 4 - m.W 2 5 + m.W 3 5 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 0 3 + m.W 0 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) := h3
  have a4 : 0 < (-m.W 0 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h5
  have a6 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h6
  have a7 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h7
  have a8 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 5 + m.W 2 4 + m.W 2 6 - m.W 4 5 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + a3 + 2 * a4 + 2 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + a9 + 2 * a10 + a11 + a12 + a13 + a14

theorem c32810 (m : Model) : 0 < v2463 m → 0 < v2439 m → 0 < v2226 m → 0 < v1946 m → 0 < v1936 m → 0 < v1907 m → 0 < v1903 m → 0 < v1897 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1913 m → ¬ 0 < v2773 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h0
  have a1 : 0 < (m.W 1 3 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 3 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 6 + m.W 1 4 - m.W 1 6) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 4 + m.W 1 6 - m.W 4 6) := h6
  have a7 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h7
  have a8 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h8
  have a9 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h11
  have a12 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h12
  have a13 : (m.W 0 1 + m.W 0 2 + m.W 1 2 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14

theorem c32811 (m : Model) : 0 < v2457 m → 0 < v2222 m → 0 < v2198 m → 0 < v2186 m → 0 < v2182 m → 0 < v2176 m → 0 < v1947 m → 0 < v1937 m → 0 < v1514 m → 0 < v1496 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → ¬ 0 < v1915 m → ¬ 0 < v2371 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 3 + m.W 1 6 - m.W 2 3 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 4 + m.W 3 5) := h2
  have a3 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 5 - m.W 2 6 + m.W 5 6) := h4
  have a5 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 2 5 + m.W 2 6) := h5
  have a6 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h6
  have a7 : 0 < (m.W 0 5 + m.W 0 6 - m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h9
  have a10 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h10
  have a11 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h11
  have a12 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h12
  have a13 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 4 5 + m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 1 - m.W 0 2 - m.W 0 3 + m.W 0 4 + m.W 1 4 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + 2 * a2 + 2 * a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14


end RectangularCircumradii.Signed.SevenMix
