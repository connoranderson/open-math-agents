import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c44317 (m : Model) : 0 < v2609 m → ¬ 0 < v1566 m → ¬ 0 < v2089 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 1 - m.U 3 - m.U 4 + m.U 5) := h0
  have a1 : (-m.U 0 + m.U 1 + m.U 2 - m.U 3) ≤ 0 := le_of_not_gt h1
  have a2 : (m.U 0 - m.U 2 - m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c44318 (m : Model) : 0 < v2406 m → ¬ 0 < v2526 m → ¬ 0 < v2929 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (-m.U 1 + m.U 2 + m.U 3 - m.U 5) := h0
  have a1 : (-m.U 1 + m.U 2 + m.U 4 - m.U 6) ≤ 0 := le_of_not_gt h1
  have a2 : (m.U 3 - m.U 4 - m.U 5 + m.U 6) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c45427 (m : Model) : 0 < v1966 m → ¬ 0 < v2086 m → ¬ 0 < v4074 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (-m.U 0 + m.U 2 + m.U 3 - m.U 4) := h0
  have a1 : (-m.U 0 + m.U 2 + m.U 4 - m.U 5) ≤ 0 := le_of_not_gt h1
  have a2 : (-m.U 0 + m.U 2 + 2 * m.U 3 - 3 * m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2

theorem c46482 (m : Model) : 0 < v2975 m → 0 < v2228 m → 0 < v2108 m → 0 < v2029 m → 0 < v1517 m → 0 < v1516 m → False := by
  intro h0 h1 h2 h3 h4 h5
  have a0 : 0 < (m.U 2 + m.U 3 - 2 * m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 6) := h1
  have a2 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 6) := h2
  have a3 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 6) := h3
  have a4 : 0 < (-m.U 4 + m.U 5 - m.W 0 4 + m.W 0 5) := h4
  have a5 : 0 < (-m.U 4 + m.U 5 + m.W 0 4 - m.W 0 5) := h5
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + 2 * a3 + a4 + a5

theorem c50502 (m : Model) : 0 < v3924 m → 0 < v2342 m → 0 < v1528 m → 0 < v1516 m → 0 < v1497 m → 0 < v1462 m → 0 < v1461 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (m.U 1 - m.U 2 + 2 * m.U 3 - 2 * m.U 5) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 4 6 + m.W 5 6) := h1
  have a2 : 0 < (-m.U 4 + m.U 5 + m.W 4 6 - m.W 5 6) := h2
  have a3 : 0 < (-m.U 4 + m.U 5 + m.W 0 4 - m.W 0 5) := h3
  have a4 : 0 < (-m.U 3 + m.U 4) := h4
  have a5 : 0 < (-m.U 1 + m.U 2 - m.W 1 1 + m.W 1 2) := h5
  have a6 : 0 < (-m.U 1 + m.U 2 + m.W 1 1 - m.W 1 2) := h6
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + 4 * a4 + a5 + a6

theorem c50503 (m : Model) : 0 < v3927 m → 0 < v1703 m → 0 < v1527 m → 0 < v1526 m → 0 < v1478 m → 0 < v1472 m → 0 < v1460 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (2 * m.U 1 - 2 * m.U 3 + m.U 4 - m.U 5) := h0
  have a1 : 0 < (m.W 0 1 - m.W 0 2 + m.W 1 6 - m.W 2 6) := h1
  have a2 : 0 < (-m.U 4 + m.U 5 - m.W 4 5 + m.W 5 5) := h2
  have a3 : 0 < (-m.U 4 + m.U 5 + m.W 4 5 - m.W 5 5) := h3
  have a4 : 0 < (-m.U 2 + m.U 3) := h4
  have a5 : 0 < (-m.U 1 + m.U 2 - m.W 1 6 + m.W 2 6) := h5
  have a6 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h6
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + 4 * a4 + 2 * a5 + 2 * a6

theorem c50548 (m : Model) : 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2429 m → 0 < v2106 m → 0 < v2102 m → 0 < v2068 m → 0 < v1936 m → 0 < v1921 m → 0 < v1879 m → 0 < v1869 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1530 m → 0 < v1528 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3034 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h5
  have a6 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h6
  have a7 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 1 6) := h9
  have a10 : 0 < (-m.U 0 - m.U 1 - m.U 4 - m.U 6) := h10
  have a11 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h12
  have a13 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h13
  have a14 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h14
  have a15 : 0 < (-m.U 4 + m.U 5 + m.W 4 6 - m.W 5 6) := h15
  have a16 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h16
  have a17 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h17
  have a18 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h18
  have a19 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h19
  have a20 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h20
  have a21 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h21
  have a22 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h22
  have a23 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h23
  have a24 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h24
  have a25 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h25
  have a26 : (-m.U 0 + m.U 5) ≤ 0 := le_of_not_gt h26
  apply (lt_irrefl (0:ℝ))
  linear_combination 8 * a0 + 2 * a1 + 8 * a2 + 2 * a3 + 2 * a4 + 8 * a5 + 4 * a6 + 3 * a7 + 4 * a8 + 2 * a9 + 2 * a10 + 6 * a11 + 6 * a12 + 8 * a13 + 2 * a14 + 2 * a15 + 6 * a16 + 2 * a17 + 6 * a18 + 2 * a19 + 2 * a20 + 5 * a21 + 8 * a22 + 4 * a23 + 4 * a24 + 4 * a25 + 2 * a26

theorem c50549 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2509 m → 0 < v2222 m → 0 < v2188 m → 0 < v2158 m → 0 < v2148 m → 0 < v1947 m → 0 < v1923 m → 0 < v1729 m → 0 < v1573 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1460 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v3037 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h4
  have a5 : 0 < (-m.W 0 5 + m.W 2 6) := h5
  have a6 : 0 < (m.U 0 + m.U 2 + m.U 5 + m.U 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h9
  have a10 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h10
  have a11 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h12
  have a13 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h13
  have a14 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h14
  have a15 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h15
  have a16 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h16
  have a17 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h17
  have a18 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h18
  have a19 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h19
  have a20 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h20
  have a21 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h21
  have a22 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h22
  have a23 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h23
  have a24 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h24
  have a25 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h25
  have a26 : (-m.U 1 + m.U 6) ≤ 0 := le_of_not_gt h26
  apply (lt_irrefl (0:ℝ))
  linear_combination 8 * a0 + 2 * a1 + 4 * a2 + 8 * a3 + 2 * a4 + 2 * a5 + 2 * a6 + 3 * a7 + 4 * a8 + 2 * a9 + 8 * a10 + 4 * a11 + 4 * a12 + 4 * a13 + 8 * a14 + 2 * a15 + 2 * a16 + 2 * a17 + 2 * a18 + 5 * a19 + 2 * a20 + 6 * a21 + 6 * a22 + 8 * a23 + 6 * a24 + 6 * a25 + 2 * a26

theorem c50670 (m : Model) : 0 < v1989 m → 0 < v1948 m → 0 < v1521 m → 0 < v1520 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (-m.U 0 - m.U 2 - m.U 3 - m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 2 + m.U 3 + m.U 4) := h1
  have a2 : 0 < (-m.U 4 + m.U 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.U 4 + m.U 5 + m.W 2 4 - m.W 2 5) := h3
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3

theorem c50671 (m : Model) : 0 < v2789 m → 0 < v2628 m → 0 < v1468 m → 0 < v1467 m → False := by
  intro h0 h1 h2 h3
  have a0 : 0 < (-m.U 2 - m.U 3 - m.U 4 - m.U 6) := h0
  have a1 : 0 < (m.U 1 + m.U 3 + m.U 4 + m.U 6) := h1
  have a2 : 0 < (-m.U 1 + m.U 2 - m.W 1 4 + m.W 2 4) := h2
  have a3 : 0 < (-m.U 1 + m.U 2 + m.W 1 4 - m.W 2 4) := h3
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3

theorem c50672 (m : Model) : 0 < v3036 m → 0 < v2931 m → 0 < v2102 m → 0 < v1897 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → ¬ 0 < v1794 m → ¬ 0 < v1810 m → ¬ 0 < v1968 m → ¬ 0 < v2213 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (-m.W 0 0 + m.W 5 5) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h9
  have a10 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h10
  have a11 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h11
  have a12 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 4 - m.W 2 3) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + 2 * a8 + a9 + a10 + a11 + a12 + a13 + 2 * a14 + a15 + a16

theorem c53414 (m : Model) : 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2429 m → 0 < v2106 m → 0 < v2102 m → 0 < v2068 m → 0 < v1936 m → 0 < v1921 m → 0 < v1879 m → 0 < v1869 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1530 m → 0 < v1528 m → 0 < v1514 m → 0 < v1513 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2955 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h3
  have a4 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h4
  have a5 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h5
  have a6 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h6
  have a7 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h8
  have a9 : 0 < (m.W 0 4 - m.W 1 6) := h9
  have a10 : 0 < (-m.U 0 - m.U 1 - m.U 4 - m.U 6) := h10
  have a11 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h12
  have a13 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h13
  have a14 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h14
  have a15 : 0 < (-m.U 4 + m.U 5 + m.W 4 6 - m.W 5 6) := h15
  have a16 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h16
  have a17 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h17
  have a18 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h18
  have a19 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h19
  have a20 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h20
  have a21 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h21
  have a22 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h22
  have a23 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h23
  have a24 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h24
  have a25 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h25
  have a26 : (m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h26
  apply (lt_irrefl (0:ℝ))
  linear_combination 6 * a0 + 2 * a1 + 6 * a2 + 2 * a3 + a4 + 6 * a5 + 4 * a6 + 2 * a7 + 3 * a8 + a9 + a10 + 5 * a11 + 5 * a12 + 6 * a13 + a14 + a15 + 5 * a16 + a17 + 5 * a18 + a19 + 2 * a20 + 4 * a21 + 6 * a22 + 3 * a23 + 3 * a24 + 3 * a25 + 2 * a26

theorem c53415 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2509 m → 0 < v2222 m → 0 < v2188 m → 0 < v2158 m → 0 < v2148 m → 0 < v1947 m → 0 < v1923 m → 0 < v1729 m → 0 < v1573 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1475 m → 0 < v1474 m → 0 < v1473 m → 0 < v1460 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → ¬ 0 < v2959 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 6) := h2
  have a3 : 0 < (-m.W 0 3 + m.W 0 4 - m.W 3 5 + m.W 4 5) := h3
  have a4 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h4
  have a5 : 0 < (-m.W 0 5 + m.W 2 6) := h5
  have a6 : 0 < (m.U 0 + m.U 2 + m.U 5 + m.U 6) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h7
  have a8 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h8
  have a9 : 0 < (m.U 0 - m.U 1 - m.U 3 + m.U 4) := h9
  have a10 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h10
  have a11 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h11
  have a12 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h12
  have a13 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h13
  have a14 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h14
  have a15 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h15
  have a16 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h16
  have a17 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h17
  have a18 : 0 < (-m.U 1 + m.U 2 - m.W 0 1 + m.W 0 2) := h18
  have a19 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h19
  have a20 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h20
  have a21 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h21
  have a22 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h22
  have a23 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h23
  have a24 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h24
  have a25 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h25
  have a26 : (-m.U 1 - m.U 2) ≤ 0 := le_of_not_gt h26
  apply (lt_irrefl (0:ℝ))
  linear_combination 6 * a0 + a1 + 4 * a2 + 6 * a3 + 2 * a4 + a5 + a6 + 2 * a7 + 3 * a8 + 2 * a9 + 6 * a10 + 3 * a11 + 3 * a12 + 3 * a13 + 6 * a14 + a15 + a16 + a17 + a18 + 4 * a19 + 2 * a20 + 5 * a21 + 5 * a22 + 6 * a23 + 5 * a24 + 5 * a25 + 2 * a26

theorem c54812 (m : Model) : 0 < v1909 m → 0 < v1908 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.U 0 - m.U 1 - m.U 5 - m.U 6) := h0
  have a1 : 0 < (m.U 0 + m.U 1 + m.U 5 + m.U 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c56752 (m : Model) : 0 < v2389 m → 0 < v2388 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 5) := h0
  have a1 : 0 < (m.U 1 + m.U 2 + m.U 3 + m.U 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c57223 (m : Model) : 0 < v2589 m → 0 < v2068 m → 0 < v1494 m → 0 < v1487 m → 0 < v1486 m → 0 < v1439 m → 0 < v1438 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6
  have a0 : 0 < (-m.U 1 - m.U 3 - m.U 4 - m.U 5) := h0
  have a1 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (m.W 2 3 - m.W 2 4 - m.W 3 3 + m.W 3 4) := h2
  have a3 : 0 < (-m.U 2 + m.U 3 + m.W 2 4 - m.W 3 4) := h3
  have a4 : 0 < (-m.U 2 + m.U 3 - m.W 2 3 + m.W 3 3) := h4
  have a5 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h5
  have a6 : 0 < (-m.U 0 + m.U 1 + m.W 0 0 - m.W 0 1) := h6
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6

theorem c61852 (m : Model) : 0 < v2931 m → 0 < v2846 m → 0 < v2463 m → 0 < v2206 m → 0 < v2102 m → 0 < v2068 m → 0 < v1547 m → 0 < v1545 m → 0 < v1531 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → 0 < v1457 m → 0 < v1454 m → ¬ 0 < v4075 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.U 2 + m.U 3 + m.U 5 - m.U 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.U 0 + m.U 3 + m.U 4 - m.U 5) := h3
  have a4 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h4
  have a5 : 0 < (m.U 0 + m.U 2 + m.U 4 + m.U 5) := h5
  have a6 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h6
  have a7 : 0 < (-m.U 5 + m.U 6 + m.W 5 6 - m.W 6 6) := h7
  have a8 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h8
  have a9 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h9
  have a10 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h10
  have a11 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h11
  have a12 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h12
  have a13 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h13
  have a14 : (m.U 0 + m.U 2 + 2 * m.U 3 + 3 * m.U 4 + m.U 5) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + 2 * a3 + a4 + 4 * a5 + 2 * a6 + 2 * a7 + 2 * a8 + 2 * a9 + 2 * a10 + a11 + a12 + a13 + 2 * a14

theorem c62532 (m : Model) : 0 < v2102 m → 0 < v1936 m → 0 < v1474 m → 0 < v1473 m → 0 < v1453 m → 0 < v1452 m → ¬ 0 < v1571 m → ¬ 0 < v1603 m → ¬ 0 < v1810 m → ¬ 0 < v1914 m → ¬ 0 < v1920 m → ¬ 0 < v2253 m → ¬ 0 < v2575 m → ¬ 0 < v2934 m → ¬ 0 < v5078 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h1
  have a2 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h4
  have a5 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h5
  have a6 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 6 - m.W 2 5 + m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 0 - m.W 5 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + 3 * a4 + 2 * a5 + a6 + a7 + a8 + a9 + 2 * a10 + a11 + a12 + a13 + 2 * a14

theorem c62533 (m : Model) : 0 < v2543 m → 0 < v1947 m → 0 < v1547 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → ¬ 0 < v1574 m → ¬ 0 < v1850 m → ¬ 0 < v1916 m → ¬ 0 < v1925 m → ¬ 0 < v2051 m → ¬ 0 < v2295 m → ¬ 0 < v2881 m → ¬ 0 < v2933 m → ¬ 0 < v5080 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h1
  have a2 : 0 < (m.W 5 5 - 2 * m.W 5 6 + m.W 6 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h5
  have a6 : (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) ≤ 0 := le_of_not_gt h6
  have a7 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 + m.W 0 6 - m.W 1 2 - m.W 1 3 + m.W 1 6 - m.W 2 3) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 1 + m.W 6 6) ≤ 0 := le_of_not_gt h14
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + 2 * a2 + 3 * a3 + a4 + a5 + a6 + a7 + a8 + 2 * a9 + a10 + a11 + a12 + a13 + 2 * a14

theorem c62582 (m : Model) : 0 < v5094 m → 0 < v2931 m → 0 < v2102 m → 0 < v1474 m → 0 < v1473 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1810 m → ¬ 0 < v2011 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (m.W 0 5 - m.W 0 6) := h0
  have a1 : 0 < (m.W 0 3 - m.W 0 4 - m.W 0 5 + m.W 0 6 + m.W 3 6 - m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h3
  have a4 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h4
  have a5 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h5
  have a6 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h6
  have a7 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h7
  have a8 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9

theorem c62583 (m : Model) : 0 < v5095 m → 0 < v2543 m → 0 < v1573 m → 0 < v1531 m → 0 < v1530 m → 0 < v1514 m → 0 < v1513 m → ¬ 0 < v1764 m → ¬ 0 < v2295 m → ¬ 0 < v2653 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have a0 : 0 < (-m.W 0 6 + m.W 1 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h2
  have a3 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h3
  have a4 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 3 4 - m.W 3 5 - m.W 4 4 + m.W 4 5) := h6
  have a7 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h7
  have a8 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h8
  have a9 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9

theorem c62878 (m : Model) : 0 < v5151 m → 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1496 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1603 m → ¬ 0 < v1810 m → ¬ 0 < v1844 m → ¬ 0 < v1920 m → ¬ 0 < v2011 m → ¬ 0 < v2093 m → ¬ 0 < v2575 m → ¬ 0 < v2682 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 0 3 - m.W 0 4 + m.W 3 4 - m.W 4 4) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (-m.W 0 2 - m.W 0 6 + m.W 1 4 + m.W 1 6 - m.W 2 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 3 + m.W 0 4 - m.W 1 3 - m.W 1 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 6 - m.W 2 5 + m.W 2 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h13
  have a14 : (m.W 0 5 + m.W 0 6 - m.W 2 4 - m.W 2 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c62879 (m : Model) : 0 < v5153 m → 0 < v2543 m → 0 < v1531 m → 0 < v1530 m → 0 < v1513 m → 0 < v1473 m → 0 < v1457 m → 0 < v1455 m → 0 < v1453 m → ¬ 0 < v1764 m → ¬ 0 < v1850 m → ¬ 0 < v1925 m → ¬ 0 < v2295 m → ¬ 0 < v2531 m → ¬ 0 < v2562 m → ¬ 0 < v2653 m → ¬ 0 < v2881 m → False := by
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
  have a9 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 6 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 1 - m.W 0 2 - m.W 0 4 + m.W 0 6 + m.W 1 6 - m.W 2 4) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 3 - m.W 1 5 + m.W 2 3 + m.W 2 6 - m.W 3 5 + m.W 3 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 5 + m.W 1 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16

theorem c63249 (m : Model) : 0 < v3225 m → 0 < v1573 m → 0 < v1514 m → 0 < v1457 m → 0 < v1456 m → ¬ 0 < v1764 m → ¬ 0 < v2514 m → ¬ 0 < v2564 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  have a0 : 0 < (-m.W 2 3 + m.W 3 4) := h0
  have a1 : 0 < (m.W 0 3 + m.W 0 6 - m.W 1 2 - m.W 1 6 - m.W 2 6 + m.W 3 6) := h1
  have a2 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h4
  have a5 : (m.W 0 3 + m.W 0 4 - m.W 1 4 - m.W 1 5 + m.W 3 4 - m.W 4 5) ≤ 0 := le_of_not_gt h5
  have a6 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h6
  have a7 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h7
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7

theorem c63479 (m : Model) : 0 < v3562 m → 0 < v2469 m → 0 < v2429 m → 0 < v2188 m → 0 < v2148 m → 0 < v1577 m → 0 < v1542 m → 0 < v1541 m → 0 < v1454 m → 0 < v1453 m → 0 < v1452 m → 0 < v1439 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.U 2 - m.U 6) := h0
  have a1 : 0 < (-m.U 1 - m.U 2 - m.U 4 - m.U 5) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 6) := h2
  have a3 : 0 < (m.U 0 + m.U 3 + m.U 4 + m.U 5) := h3
  have a4 : 0 < (m.U 0 + m.U 2 + m.U 5 + m.U 6) := h4
  have a5 : 0 < (m.W 0 2 + m.W 0 3 - m.W 1 2 - m.W 1 3) := h5
  have a6 : 0 < (-m.U 5 + m.U 6 - m.W 4 5 + m.W 4 6) := h6
  have a7 : 0 < (-m.U 5 + m.U 6 + m.W 4 5 - m.W 4 6) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h9
  have a10 : 0 < (m.W 0 0 - 2 * m.W 0 1 + m.W 1 1) := h10
  have a11 : 0 < (-m.U 0 + m.U 1 - m.W 0 0 + m.W 0 1) := h11
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + 2 * a2 + 2 * a3 + 2 * a4 + 2 * a5 + a6 + a7 + 2 * a8 + 4 * a9 + 4 * a10 + 4 * a11

theorem c64021 (m : Model) : 0 < v3497 m → 0 < v2769 m → ¬ 0 < v3223 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (-2 * m.U 2 - m.U 3 - m.U 5) := h0
  have a1 : 0 < (m.U 2 - m.U 3 - m.U 4 + m.U 5) := h1
  have a2 : (-m.U 2 - 2 * m.U 3 - m.U 4) ≤ 0 := le_of_not_gt h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c64394 (m : Model) : 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1897 m → 0 < v1514 m → 0 < v1496 m → 0 < v1495 m → 0 < v1477 m → 0 < v1457 m → ¬ 0 < v1794 m → ¬ 0 < v2561 m → ¬ 0 < v5154 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h2
  have a3 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 4 - m.W 1 6) := h3
  have a4 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h4
  have a5 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h5
  have a6 : 0 < (m.W 2 4 - m.W 2 5 - m.W 3 4 + m.W 3 5) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h8
  have a9 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 4 - m.W 3 4) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + 2 * a5 + a6 + a7 + a8 + a9 + a10 + 2 * a11

theorem c64395 (m : Model) : 0 < v2543 m → 0 < v2537 m → 0 < v2186 m → 0 < v1947 m → 0 < v1475 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → ¬ 0 < v1843 m → ¬ 0 < v2276 m → ¬ 0 < v5155 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have a0 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 6) := h1
  have a2 : 0 < (-m.W 0 5 + m.W 0 6 - m.W 2 5 + m.W 2 6) := h2
  have a3 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h3
  have a4 : 0 < (m.W 1 3 - m.W 1 4 - m.W 2 3 + m.W 2 4) := h4
  have a5 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h5
  have a6 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h6
  have a7 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h7
  have a8 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h8
  have a9 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 2 5 - m.W 2 6 - m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 2 3 + m.W 2 6) ≤ 0 := le_of_not_gt h11
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2 + a3 + a4 + a5 + a6 + 2 * a7 + a8 + a9 + a10 + 2 * a11

theorem c64772 (m : Model) : 0 < v3500 m → 0 < v2106 m → 0 < v2102 m → 0 < v1936 m → 0 < v1572 m → 0 < v1514 m → 0 < v1496 m → 0 < v1477 m → ¬ 0 < v1571 m → ¬ 0 < v1794 m → ¬ 0 < v2561 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have a0 : 0 < (-m.W 1 4 + m.W 3 4) := h0
  have a1 : 0 < (-m.W 0 4 + m.W 0 5 - m.W 2 4 + m.W 2 5) := h1
  have a2 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h2
  have a3 : 0 < (-m.W 0 5 - m.W 0 6 + m.W 1 5 + m.W 1 6) := h3
  have a4 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 2 - m.W 1 5 - m.W 2 5 + m.W 3 5) := h4
  have a5 : 0 < (m.W 3 5 - m.W 3 6 - m.W 4 5 + m.W 4 6) := h5
  have a6 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h6
  have a7 : 0 < (m.W 1 5 - m.W 1 6 - m.W 2 5 + m.W 2 6) := h7
  have a8 : (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) ≤ 0 := le_of_not_gt h8
  have a9 : (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 1 - m.W 0 2 + m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 2 6) ≤ 0 := le_of_not_gt h10
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + a5 + 2 * a6 + a7 + a8 + a9 + a10

theorem c65103 (m : Model) : 0 < v5087 m → 0 < v2543 m → 0 < v1947 m → 0 < v1473 m → 0 < v1457 m → 0 < v1456 m → 0 < v1455 m → 0 < v1454 m → 0 < v1453 m → ¬ 0 < v1731 m → ¬ 0 < v1843 m → ¬ 0 < v1916 m → ¬ 0 < v2274 m → ¬ 0 < v2295 m → ¬ 0 < v2514 m → ¬ 0 < v2564 m → ¬ 0 < v2881 m → ¬ 0 < v2933 m → ¬ 0 < v3226 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have a0 : 0 < (-2 * m.W 2 2 + m.W 3 5 + m.W 3 6) := h0
  have a1 : 0 < (m.W 1 2 - m.W 1 4 + m.W 2 6 - m.W 4 6) := h1
  have a2 : 0 < (m.W 0 5 - m.W 0 6 + m.W 1 5 - m.W 1 6) := h2
  have a3 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h3
  have a4 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h4
  have a5 : 0 < (m.W 0 4 - m.W 0 5 - m.W 1 4 + m.W 1 5) := h5
  have a6 : 0 < (m.W 0 3 - m.W 0 4 - m.W 1 3 + m.W 1 4) := h6
  have a7 : 0 < (m.W 0 2 - m.W 0 3 - m.W 1 2 + m.W 1 3) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4) ≤ 0 := le_of_not_gt h9
  have a10 : (-m.W 0 4 - m.W 0 6 + m.W 1 5 + m.W 1 6 - m.W 4 6 + m.W 5 6) ≤ 0 := le_of_not_gt h10
  have a11 : (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) ≤ 0 := le_of_not_gt h11
  have a12 : (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 2 5 + m.W 2 6 + m.W 5 6) ≤ 0 := le_of_not_gt h12
  have a13 : (-m.W 0 4 - m.W 0 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) ≤ 0 := le_of_not_gt h14
  have a15 : (m.W 1 3 + m.W 1 5 - m.W 2 3 - m.W 2 6 + m.W 3 5 - m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (m.W 0 2 - m.W 0 4 + m.W 0 5 - m.W 0 6 + m.W 2 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  have a17 : (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) ≤ 0 := le_of_not_gt h17
  have a18 : (m.W 2 3 - m.W 3 4) ≤ 0 := le_of_not_gt h18
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 4 * a1 + 3 * a2 + 4 * a3 + 5 * a4 + 6 * a5 + 10 * a6 + 8 * a7 + 4 * a8 + 4 * a9 + 2 * a10 + 4 * a11 + 2 * a12 + 4 * a13 + 4 * a14 + 2 * a15 + 2 * a16 + 4 * a17 + 8 * a18

theorem c65620 (m : Model) : 0 < v3098 m → 0 < v2908 m → 0 < v2389 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 1 + m.U 2 - m.U 4 - m.U 6) := h0
  have a1 : 0 < (m.U 3 + m.U 4 + m.U 5 + m.U 6) := h1
  have a2 : 0 < (-m.U 1 - m.U 2 - m.U 3 - m.U 5) := h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c65621 (m : Model) : 0 < v3095 m → 0 < v2588 m → 0 < v1549 m → False := by
  intro h0 h1 h2
  have a0 : 0 < (m.U 0 + m.U 2 - m.U 4 - m.U 5) := h0
  have a1 : 0 < (m.U 1 + m.U 3 + m.U 4 + m.U 5) := h1
  have a2 : 0 < (-m.U 0 - m.U 1 - m.U 2 - m.U 3) := h2
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1 + a2

theorem c66840 (m : Model) : 0 < v2953 m → 0 < v1492 m → 0 < v1491 m → 0 < v1468 m → 0 < v1467 m → 0 < v1437 m → False := by
  intro h0 h1 h2 h3 h4 h5
  have a0 : 0 < (m.U 0 - m.U 3) := h0
  have a1 : 0 < (-m.U 2 + m.U 3 - m.W 2 6 + m.W 3 6) := h1
  have a2 : 0 < (-m.U 2 + m.U 3 + m.W 2 6 - m.W 3 6) := h2
  have a3 : 0 < (-m.U 1 + m.U 2 - m.W 1 4 + m.W 2 4) := h3
  have a4 : 0 < (-m.U 1 + m.U 2 + m.W 1 4 - m.W 2 4) := h4
  have a5 : 0 < (-m.U 0 + m.U 1) := h5
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + a1 + a2 + a3 + a4 + 2 * a5

theorem c66841 (m : Model) : 0 < v2957 m → 0 < v1532 m → 0 < v1521 m → 0 < v1520 m → 0 < v1499 m → 0 < v1498 m → False := by
  intro h0 h1 h2 h3 h4 h5
  have a0 : 0 < (m.U 3 - m.U 6) := h0
  have a1 : 0 < (-m.U 5 + m.U 6) := h1
  have a2 : 0 < (-m.U 4 + m.U 5 - m.W 2 4 + m.W 2 5) := h2
  have a3 : 0 < (-m.U 4 + m.U 5 + m.W 2 4 - m.W 2 5) := h3
  have a4 : 0 < (-m.U 3 + m.U 4 - m.W 0 3 + m.W 0 4) := h4
  have a5 : 0 < (-m.U 3 + m.U 4 + m.W 0 3 - m.W 0 4) := h5
  apply (lt_irrefl (0:ℝ))
  linear_combination 2 * a0 + 2 * a1 + a2 + a3 + a4 + a5

theorem c67444 (m : Model) : 0 < v5151 m → 0 < v2102 m → 0 < v1531 m → 0 < v1530 m → 0 < v1496 m → 0 < v1474 m → 0 < v1473 m → 0 < v1457 m → 0 < v1453 m → ¬ 0 < v1810 m → ¬ 0 < v1844 m → ¬ 0 < v1920 m → ¬ 0 < v2011 m → ¬ 0 < v2253 m → ¬ 0 < v2334 m → ¬ 0 < v2682 m → ¬ 0 < v2855 m → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have a0 : 0 < (m.W 0 3 - m.W 0 4 + m.W 3 4 - m.W 4 4) := h0
  have a1 : 0 < (-m.W 0 2 + m.W 0 4 - m.W 2 5 + m.W 4 5) := h1
  have a2 : 0 < (m.W 4 5 - m.W 4 6 - m.W 5 5 + m.W 5 6) := h2
  have a3 : 0 < (m.W 4 4 - 2 * m.W 4 5 + m.W 5 5) := h3
  have a4 : 0 < (m.W 2 5 - m.W 2 6 - m.W 3 5 + m.W 3 6) := h4
  have a5 : 0 < (m.W 1 2 - m.W 1 3 - m.W 2 2 + m.W 2 3) := h5
  have a6 : 0 < (m.W 1 1 - 2 * m.W 1 2 + m.W 2 2) := h6
  have a7 : 0 < (m.W 0 5 - m.W 0 6 - m.W 1 5 + m.W 1 6) := h7
  have a8 : 0 < (m.W 0 1 - m.W 0 2 - m.W 1 1 + m.W 1 2) := h8
  have a9 : (-m.W 0 2 - m.W 0 6 + m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 6) ≤ 0 := le_of_not_gt h9
  have a10 : (m.W 0 3 + m.W 0 4 - m.W 1 3 - m.W 1 5 + m.W 3 4 - m.W 3 5) ≤ 0 := le_of_not_gt h10
  have a11 : (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 6 - m.W 2 5 + m.W 2 6) ≤ 0 := le_of_not_gt h11
  have a12 : (m.W 0 1 + m.W 0 5 - m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 2 3) ≤ 0 := le_of_not_gt h12
  have a13 : (m.W 0 5 + m.W 0 6 - m.W 3 4 - m.W 3 5 - m.W 4 5 + m.W 5 6) ≤ 0 := le_of_not_gt h13
  have a14 : (-m.W 0 2 - m.W 0 6 + m.W 2 4 + m.W 2 5 - m.W 2 6 + m.W 4 5) ≤ 0 := le_of_not_gt h14
  have a15 : (-m.W 1 2 - m.W 1 5 + m.W 2 3 - m.W 2 5 + m.W 2 6 + m.W 3 6) ≤ 0 := le_of_not_gt h15
  have a16 : (-m.W 2 4 - m.W 2 6 + m.W 3 4 + m.W 3 5 + m.W 4 5 - m.W 4 6) ≤ 0 := le_of_not_gt h16
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + 2 * a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16


end RectangularCircumradii.Signed.SevenMix
