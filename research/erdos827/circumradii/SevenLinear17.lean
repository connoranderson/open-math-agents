import SevenMixVectors

/-! Integer combinations of logarithmic inequalities on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c95002 (m : Model) : 0 < v1568 m → 0 < v1567 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 3 - m.W 1 2) := h0
  have a1 : 0 < (-m.W 0 3 + m.W 1 2) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95003 (m : Model) : 0 < v1571 m → 0 < v1570 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 3 + m.W 0 4 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4) := h0
  have a1 : 0 < (-m.W 0 3 - m.W 0 4 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95004 (m : Model) : 0 < v1574 m → 0 < v1572 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 2 + m.W 1 5 + m.W 2 5 - m.W 3 5) := h0
  have a1 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 2 - m.W 1 5 - m.W 2 5 + m.W 3 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95014 (m : Model) : 0 < v1596 m → 0 < v1594 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 1 + m.W 0 5 + m.W 1 5 - m.W 2 4 - m.W 2 5 - m.W 4 5) := h0
  have a1 : 0 < (-m.W 0 1 - m.W 0 5 - m.W 1 5 + m.W 2 4 + m.W 2 5 + m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95063 (m : Model) : 0 < v1694 m → 0 < v1692 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 0 4 - m.W 0 6 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 4 6) := h0
  have a1 : 0 < (m.W 0 4 + m.W 0 6 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95075 (m : Model) : 0 < v1717 m → 0 < v1715 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 1 + m.W 0 6 + m.W 1 6 - m.W 3 4 - m.W 3 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 1 - m.W 0 6 - m.W 1 6 + m.W 3 4 + m.W 3 6 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95114 (m : Model) : 0 < v1796 m → 0 < v1794 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 1 + m.W 0 4 + m.W 1 4 - m.W 3 4 - m.W 3 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 1 - m.W 0 4 - m.W 1 4 + m.W 3 4 + m.W 3 6 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95142 (m : Model) : 0 < v1851 m → 0 < v1850 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 2 5) := h0
  have a1 : 0 < (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 2 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95154 (m : Model) : 0 < v1876 m → 0 < v1874 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95157 (m : Model) : 0 < v1881 m → 0 < v1880 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 2 + m.W 0 4 - m.W 1 2 - m.W 1 6 + m.W 2 4 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 2 - m.W 0 4 + m.W 1 2 + m.W 1 6 - m.W 2 4 + m.W 2 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95173 (m : Model) : 0 < v1916 m → 0 < v1914 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 1 + m.W 0 3 + m.W 1 3 - m.W 3 5 - m.W 3 6 - m.W 5 6) := h0
  have a1 : 0 < (-m.W 0 1 - m.W 0 3 - m.W 1 3 + m.W 3 5 + m.W 3 6 + m.W 5 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95176 (m : Model) : 0 < v1921 m → 0 < v1920 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 2 + m.W 0 5 - m.W 1 2 - m.W 1 6 + m.W 2 5 - m.W 2 6) := h0
  have a1 : 0 < (-m.W 0 2 - m.W 0 5 + m.W 1 2 + m.W 1 6 - m.W 2 5 + m.W 2 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95177 (m : Model) : 0 < v1924 m → 0 < v1922 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 3 + m.W 0 5 - m.W 1 3 - m.W 1 6 + m.W 3 5 - m.W 3 6) := h0
  have a1 : 0 < (-m.W 0 3 - m.W 0 5 + m.W 1 3 + m.W 1 6 - m.W 3 5 + m.W 3 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95178 (m : Model) : 0 < v1925 m → 0 < v1923 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 4 + m.W 0 5 - m.W 1 4 - m.W 1 6 + m.W 4 5 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 4 - m.W 0 5 + m.W 1 4 + m.W 1 6 - m.W 4 5 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95180 (m : Model) : 0 < v1928 m → 0 < v1927 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 6 - m.W 1 5) := h0
  have a1 : 0 < (-m.W 0 6 + m.W 1 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95219 (m : Model) : 0 < v2008 m → 0 < v2007 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 5 - m.W 2 3) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 2 3) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95239 (m : Model) : 0 < v2048 m → 0 < v2047 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 6 - m.W 2 3) := h0
  have a1 : 0 < (-m.W 0 6 + m.W 2 3) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95258 (m : Model) : 0 < v2088 m → 0 < v2087 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 5 - m.W 2 4) := h0
  have a1 : 0 < (-m.W 0 5 + m.W 2 4) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95271 (m : Model) : 0 < v2116 m → 0 < v2114 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 2 + m.W 0 3 + m.W 2 3 - m.W 3 4 - m.W 3 6 - m.W 4 6) := h0
  have a1 : 0 < (-m.W 0 2 - m.W 0 3 - m.W 2 3 + m.W 3 4 + m.W 3 6 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95301 (m : Model) : 0 < v2175 m → 0 < v2173 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 0 4 - m.W 0 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) := h0
  have a1 : 0 < (m.W 0 4 + m.W 0 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95380 (m : Model) : 0 < v2334 m → 0 < v2332 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 0 2 - m.W 0 6 + m.W 2 4 + m.W 2 5 - m.W 2 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 0 2 + m.W 0 6 - m.W 2 4 - m.W 2 5 + m.W 2 6 - m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95408 (m : Model) : 0 < v2396 m → 0 < v2394 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 2 + m.W 1 4 + m.W 2 4 - m.W 3 4 - m.W 3 5 - m.W 4 5) := h0
  have a1 : 0 < (-m.W 1 2 - m.W 1 4 - m.W 2 4 + m.W 3 4 + m.W 3 5 + m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95415 (m : Model) : 0 < v2408 m → 0 < v2407 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 5 - m.W 2 3) := h0
  have a1 : 0 < (-m.W 1 5 + m.W 2 3) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95474 (m : Model) : 0 < v2528 m → 0 < v2527 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 6 - m.W 2 4) := h0
  have a1 : 0 < (-m.W 1 6 + m.W 2 4) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95497 (m : Model) : 0 < v2575 m → 0 < v2573 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 1 4 - m.W 1 6 + m.W 2 4 + m.W 2 5 + m.W 4 5 - m.W 4 6) := h0
  have a1 : 0 < (m.W 1 4 + m.W 1 6 - m.W 2 4 - m.W 2 5 - m.W 4 5 + m.W 4 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95506 (m : Model) : 0 < v2596 m → 0 < v2594 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 2 + m.W 1 3 + m.W 2 3 - m.W 2 4 - m.W 2 5 - m.W 4 5) := h0
  have a1 : 0 < (-m.W 1 2 - m.W 1 3 - m.W 2 3 + m.W 2 4 + m.W 2 5 + m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95510 (m : Model) : 0 < v2604 m → 0 < v2602 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 2 + m.W 1 4 - m.W 2 3 + m.W 2 4 - m.W 2 5 - m.W 3 5) := h0
  have a1 : 0 < (-m.W 1 2 - m.W 1 4 + m.W 2 3 - m.W 2 4 + m.W 2 5 + m.W 3 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95594 (m : Model) : 0 < v2775 m → 0 < v2773 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 2 5 - m.W 2 6 + m.W 3 4 + m.W 3 6 + m.W 4 6 - m.W 5 6) := h0
  have a1 : 0 < (m.W 2 5 + m.W 2 6 - m.W 3 4 - m.W 3 6 - m.W 4 6 + m.W 5 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95622 (m : Model) : 0 < v2833 m → 0 < v2832 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 0 2 + m.W 0 3 - m.W 0 5 - m.W 0 6 + m.W 2 3 - m.W 5 6) := h0
  have a1 : 0 < (-m.W 0 2 - m.W 0 3 + m.W 0 5 + m.W 0 6 - m.W 2 3 + m.W 5 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95627 (m : Model) : 0 < v2844 m → 0 < v2842 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 2 - m.W 1 3 + m.W 1 5 - m.W 1 6 + m.W 2 5 - m.W 3 6) := h0
  have a1 : 0 < (-m.W 1 2 + m.W 1 3 - m.W 1 5 + m.W 1 6 - m.W 2 5 + m.W 3 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95642 (m : Model) : 0 < v2876 m → 0 < v2874 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 1 2 + m.W 1 4 - m.W 1 5 - m.W 1 6 + m.W 2 4 - m.W 5 6) := h0
  have a1 : 0 < (-m.W 1 2 - m.W 1 4 + m.W 1 5 + m.W 1 6 - m.W 2 4 + m.W 5 6) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95669 (m : Model) : 0 < v2928 m → 0 < v2927 m → False := by
  intro h0 h1
  have a0 : 0 < (m.W 3 6 - m.W 4 5) := h0
  have a1 : 0 < (-m.W 3 6 + m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95671 (m : Model) : 0 < v2934 m → 0 < v2932 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 1 3 + m.W 1 4 + m.W 1 5 - m.W 1 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 1 3 - m.W 1 4 - m.W 1 5 + m.W 1 6 + m.W 3 6 - m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95672 (m : Model) : 0 < v2935 m → 0 < v2933 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.W 2 3 + m.W 2 4 + m.W 2 5 - m.W 2 6 - m.W 3 6 + m.W 4 5) := h0
  have a1 : 0 < (m.W 2 3 - m.W 2 4 - m.W 2 5 + m.W 2 6 + m.W 3 6 - m.W 4 5) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1

theorem c95742 (m : Model) : 0 < v3223 m → 0 < v3221 m → False := by
  intro h0 h1
  have a0 : 0 < (-m.U 2 - 2 * m.U 3 - m.U 4) := h0
  have a1 : 0 < (m.U 2 + 2 * m.U 3 + m.U 4) := h1
  apply (lt_irrefl (0:ℝ))
  linear_combination a0 + a1


end RectangularCircumradii.Signed.SevenMix
