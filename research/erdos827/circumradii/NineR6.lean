import NineR5

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c305264 (m : Model) : ¬ m.v 102 ≤ m.v 23 → ¬ m.v 14 = m.v 21 → ¬ m.v 14 = m.v 102 → ¬ m.v 32 = m.v 104 → False := by
  intro n2246 n4544 n2934 n1934
  have n4529 : ¬ m.v 12 = m.v 23 := (fun tmp => c278162 m tmp)
  have n4514 : ¬ m.v 11 = m.v 32 := (fun tmp => c277642 m tmp)
  have n2919 : ¬ m.v 12 = m.v 104 := (fun tmp => c278304 m tmp)
  have n2904 : ¬ m.v 11 = m.v 113 := (fun tmp => c277793 m tmp)
  have n2229 : ¬ m.v 21 = m.v 104 := (fun tmp => c280075 m tmp)
  have n2214 : ¬ m.v 11 = m.v 194 := (fun tmp => c277939 m tmp)
  have n1918 : ¬ m.v 23 = m.v 113 := (fun tmp => c281192 m tmp)
  have n1999 : ¬ m.v 21 = m.v 113 := (fun tmp => c280108 m tmp)
  have n1984 : ¬ m.v 12 = m.v 194 := (fun tmp => c278465 m tmp)
  have n1903 : ¬ m.v 14 = m.v 194 := (fun tmp => c279427 m tmp)
  have n2244 : ¬ m.v 23 = m.v 102 := (fun tmp => neg_eq_right tmp n2246)
  have n2016 : ¬ m.v 102 ≤ m.v 32 := (fun tmp => c285013 m tmp n2246)
  have p2014 : m.v 32 = m.v 102 := Classical.byContradiction (fun tmp => c277325 m n1903 n1918 n1934 n1984 n1999 tmp n2214 n2229 n2244 n2904 n2919 n2934 n4514 n4529 n4544)
  exact neg_eq_right p2014 n2016

theorem c305265 (m : Model) : ¬ 1 < m.q 2562 → False := by
  intro n1529
  have p1527 : m.q 1833 < 1 := Classical.byContradiction (fun tmp => c3309 m tmp n1529)
  have n1239 : ¬ 1 < m.q 1833 := (fun tmp => c3310 m tmp n1529)
  have n1528 : ¬ m.q 1833 = 1 := (fun tmp => c3308 m p1527 tmp)
  exact c305209 m n1528 n1239

theorem c305266 (m : Model) : m.q 2562 = 1 → False := by
  intro p1678
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c3631 m p1529 p1678

theorem c305267 (m : Model) : m.v 375 ≤ m.v 294 → False := by
  intro p1679
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c3635 m p1529 p1679

theorem c305268 (m : Model) : m.v 375 ≤ m.v 285 → False := by
  intro p1681
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c3639 m p1529 p1681

theorem c305269 (m : Model) : m.v 375 ≤ m.v 284 → False := by
  intro p1683
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c3643 m p1529 p1683

theorem c305270 (m : Model) : m.v 294 ≤ m.v 285 → False := by
  intro p1685
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c3647 m p1529 p1685

theorem c305272 (m : Model) : m.v 285 ≤ m.v 284 → False := by
  intro p1689
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c3655 m p1529 p1689

theorem c305273 (m : Model) : ¬ m.v 41 ≤ m.v 24 → False := by
  intro n6570
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c304924 m n6570 p1529

theorem c305274 (m : Model) : m.v 24 ≤ m.v 41 → False := by
  intro p6569
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c305265 m tmp)
  exact c304925 m p6569 p1529

theorem c305275 (m : Model) : ¬ m.v 294 ≤ m.v 375 → False := by
  intro n1680
  have n1679 : ¬ m.v 375 ≤ m.v 294 := (fun tmp => c305267 m tmp)
  exact neg_total n1680 n1679

theorem c305276 (m : Model) : ¬ m.v 285 ≤ m.v 375 → False := by
  intro n1682
  have n1681 : ¬ m.v 375 ≤ m.v 285 := (fun tmp => c305268 m tmp)
  exact neg_total n1682 n1681

theorem c305277 (m : Model) : ¬ m.v 284 ≤ m.v 375 → False := by
  intro n1684
  have n1683 : ¬ m.v 375 ≤ m.v 284 := (fun tmp => c305269 m tmp)
  exact neg_total n1684 n1683

theorem c305278 (m : Model) : ¬ m.v 285 ≤ m.v 294 → False := by
  intro n1686
  have n1685 : ¬ m.v 294 ≤ m.v 285 := (fun tmp => c305270 m tmp)
  exact neg_total n1686 n1685

theorem c305280 (m : Model) : ¬ m.v 284 ≤ m.v 285 → False := by
  intro n1690
  have n1689 : ¬ m.v 285 ≤ m.v 284 := (fun tmp => c305272 m tmp)
  exact neg_total n1690 n1689

theorem c305281 (m : Model) : m.v 24 ≤ m.v 203 → False := by
  intro p4042
  have p6570 : m.v 41 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305273 m tmp)
  exact c283417 m p6570 p4042

theorem c305283 (m : Model) : m.v 15 ≤ m.v 41 → False := by
  intro p5649
  have p6570 : m.v 41 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305273 m tmp)
  have n61 : ¬ m.v 15 ≤ m.v 24 := (fun tmp => c305171 m tmp)
  exact neg_trans p5649 p6570 n61

theorem c305284 (m : Model) : ¬ m.v 41 ≤ m.v 15 → False := by
  intro n5650
  have p6570 : m.v 41 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305273 m tmp)
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  exact neg_trans p6570 p60 n5650

theorem c305286 (m : Model) : m.v 24 = m.v 203 → False := by
  intro p4050
  have n4042 : ¬ m.v 24 ≤ m.v 203 := (fun tmp => c305281 m tmp)
  exact neg_eq_left p4050 n4042

theorem c305298 (m : Model) : ¬ m.v 23 ≤ m.v 103 → ¬ m.v 41 = m.v 104 → ¬ m.v 14 = m.v 22 → ¬ m.v 41 = m.v 103 → False := by
  intro n2429 n1980 n4728 n2026
  have n4713 : ¬ m.v 13 = m.v 23 := (fun tmp => c278739 m tmp)
  have n4698 : ¬ m.v 11 = m.v 41 := (fun tmp => c277673 m tmp)
  have n3103 : ¬ m.v 13 = m.v 104 := (fun tmp => c278857 m tmp)
  have n3088 : ¬ m.v 11 = m.v 122 := (fun tmp => c277830 m tmp)
  have n2413 : ¬ m.v 22 = m.v 104 := (fun tmp => c280632 m tmp)
  have n2398 : ¬ m.v 11 = m.v 203 := (fun tmp => c277984 m tmp)
  have n1964 : ¬ m.v 23 = m.v 122 := (fun tmp => c281196 m tmp)
  have n2010 : ¬ m.v 22 = m.v 122 := (fun tmp => c280657 m tmp)
  have n1995 : ¬ m.v 13 = m.v 203 := (fun tmp => c278985 m tmp)
  have n1949 : ¬ m.v 14 = m.v 203 := (fun tmp => c279431 m tmp)
  have n2428 : ¬ m.v 23 = m.v 103 := (fun tmp => neg_eq_left tmp n2429)
  have n3119 : ¬ m.v 14 ≤ m.v 103 := (fun tmp => c281020 m tmp n2429)
  have p3118 : m.v 14 = m.v 103 := Classical.byContradiction (fun tmp => c277329 m n1949 n1964 n1980 n1995 n2010 n2026 n2398 n2413 n2428 n3088 n3103 tmp n4698 n4713 n4728)
  exact neg_eq_left p3118 n3119

theorem c305301 (m : Model) : ¬ m.v 23 ≤ m.v 24 → m.v 14 ≤ m.v 102 → ¬ 1 < m.q 1014 → m.v 14 ≤ m.v 21 → ¬ m.v 33 = m.v 105 → m.v 23 ≤ m.v 102 → False := by
  intro n486 p2935 n584 p4545 n1935 p2245
  have p485 : m.v 24 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n486 tmp)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => neg_trans p2245 tmp n486)
  have n241 : ¬ 1 < m.q 213 := (fun tmp => c1015 m tmp p485)
  have p239 : m.q 132 < 1 := Classical.byContradiction (fun tmp => c491 m tmp n241)
  have n253 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c516 m p239 tmp)
  have n4592 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => neg_trans p4545 tmp n253)
  have n2982 : ¬ m.v 102 ≤ m.v 15 := (fun tmp => neg_trans p2935 tmp n253)
  have n4590 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_right tmp n4592)
  have n2980 : ¬ m.v 15 = m.v 102 := (fun tmp => neg_eq_right tmp n2982)
  exact c305086 m n2292 n4590 n1935 n2980 n584

theorem c305304 (m : Model) : m.v 14 = m.v 22 → m.v 113 ≤ m.v 193 → m.v 204 ≤ m.v 132 → False := by
  intro p4728 p4732 p4735
  have n4731 : ¬ m.outer 932 := (fun tmp => c12792 m p4728 tmp p4732)
  exact c12795 m p4728 n4731 p4735

theorem c305306 (m : Model) : ¬ m.v 284 ≤ m.v 213 → m.v 284 ≤ m.v 203 → False := by
  intro n6161 p1389
  have p1684 : m.v 284 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305277 m tmp)
  have p6160 : m.v 213 ≤ m.v 284 := Classical.byContradiction (fun tmp => neg_total tmp n6161)
  have n1530 : ¬ m.v 375 ≤ m.v 213 := (fun tmp => neg_trans p1684 tmp n6161)
  have p1538 : m.v 213 ≤ m.v 203 := Classical.byContradiction (fun tmp => neg_trans p6160 p1389 tmp)
  have n1528 : ¬ m.q 1833 = 1 := (fun tmp => c3316 m tmp n1530)
  have n1239 : ¬ 1 < m.q 1833 := (fun tmp => c3329 m tmp p1538)
  exact c305209 m n1528 n1239

theorem c305307 (m : Model) : m.v 24 = m.v 31 → m.v 284 ≤ m.v 213 → m.v 105 ≤ m.v 112 → False := by
  intro p6154 p6161 p6158
  have n6157 : ¬ m.outer 1743 := (fun tmp => c17132 m p6154 tmp p6158)
  exact c17135 m p6154 n6157 p6161

theorem c305308 (m : Model) : m.v 123 = m.v 193 → ¬ m.v 24 = m.v 31 → ¬ m.v 42 = m.v 193 → ¬ 1 < m.q 1014 → False := by
  intro p4602 n6154 n2992 n584
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  have n364 : ¬ 1 < m.q 924 := (fun tmp => c305116 m tmp)
  have p373 : m.v 33 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305133 m tmp)
  have p2277 : m.v 105 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305189 m tmp)
  have p365 : m.v 195 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305127 m tmp)
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  have n363 : ¬ m.q 195 = 1 := (fun tmp => c305212 m tmp)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1226 m tmp n584)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c886 m tmp n426)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c398 m p191 tmp)
  have n2188 : ¬ m.v 33 ≤ m.v 123 := (fun tmp => neg_trans p591 tmp n196)
  have p195 : m.v 123 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have n6140 : ¬ m.v 22 ≤ m.v 33 := (fun tmp => c281880 m tmp n596)
  have n3612 : ¬ m.v 22 ≤ m.v 195 := (fun tmp => neg_trans tmp p365 n6140)
  have n3620 : ¬ m.v 22 = m.v 195 := (fun tmp => neg_eq_left tmp n3612)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c885 m tmp n426)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c892 m p423 tmp)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have n2968 : ¬ m.v 31 ≤ m.v 204 := (fun tmp => neg_trans p593 tmp n428)
  have n2976 : ¬ m.v 31 = m.v 204 := (fun tmp => neg_eq_left tmp n2968)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2041 m tmp n584)
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c2052 m p961 tmp)
  have n3597 : ¬ m.v 21 ≤ m.v 204 := (fun tmp => neg_trans p2277 tmp n966)
  have n3605 : ¬ m.v 21 = m.v 204 := (fun tmp => neg_eq_left tmp n3597)
  have n3152 : ¬ m.v 31 ≤ m.v 195 := (fun tmp => neg_trans tmp p365 n596)
  have n3160 : ¬ m.v 31 = m.v 195 := (fun tmp => neg_eq_left tmp n3152)
  have n6139 : ¬ m.v 22 = m.v 33 := (fun tmp => neg_eq_left tmp n6140)
  have n6125 : ¬ m.v 21 ≤ m.v 42 := (fun tmp => neg_trans p373 tmp n592)
  have n6124 : ¬ m.v 21 = m.v 42 := (fun tmp => neg_eq_left tmp n6125)
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c1240 m p582 tmp)
  have n2953 : ¬ m.v 22 ≤ m.v 285 := (fun tmp => c281902 m tmp n590)
  have n2961 : ¬ m.v 22 = m.v 285 := (fun tmp => neg_eq_left tmp n2953)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n3137 : ¬ m.v 21 ≤ m.v 285 := (fun tmp => neg_trans p373 tmp n588)
  have n3145 : ¬ m.v 21 = m.v 285 := (fun tmp => neg_eq_left tmp n3137)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c305112 m n364 tmp n583)
  have n2870 : ¬ m.v 24 = m.v 285 := (fun tmp => neg_eq_left tmp n2863)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n1958 : ¬ m.v 24 ≤ m.v 123 := (fun tmp => neg_trans p54 tmp n970)
  have n964 : ¬ m.v 123 ≤ m.v 204 := (fun tmp => c2048 m p961 tmp)
  have p963 : m.v 204 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n964 tmp)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have n2885 : ¬ m.v 33 = m.v 204 := (fun tmp => c305191 m tmp n583)
  have p4594 : m.v 123 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_eq_left p4602 tmp)
  have p4595 : m.v 193 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_eq_right p4602 tmp)
  have p1411 : m.v 204 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_trans p963 p4594 tmp)
  have n3628 : ¬ m.v 24 ≤ m.v 193 := (fun tmp => neg_trans tmp p4595 n1958)
  have n3168 : ¬ m.v 33 ≤ m.v 193 := (fun tmp => neg_trans tmp p4595 n2188)
  have p2985 : m.v 193 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_trans p4595 p195 tmp)
  have n1104 : ¬ 1 < m.q 1743 := (fun tmp => c3043 m tmp p1411)
  have n3636 : ¬ m.v 24 = m.v 193 := (fun tmp => neg_eq_left tmp n3628)
  have n3176 : ¬ m.v 33 = m.v 193 := (fun tmp => neg_eq_left tmp n3168)
  have p1401 : m.q 1743 < 1 := Classical.byContradiction (fun tmp => c3019 m n1104 tmp n1402)
  have p2901 : m.v 42 = m.v 195 := Classical.byContradiction (fun tmp => c277347 m n363 n424 n583 n1402 n2870 n2885 tmp n2961 n2976 n2992 n3145 n3160 n3176 n3605 n3620 n3636 n6124 n6139 n6154)
  have n1414 : ¬ m.v 193 ≤ m.v 195 := (fun tmp => c3048 m p1401 tmp)
  have p2894 : m.v 42 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_eq_left p2901 tmp)
  exact neg_trans p2985 p2894 n1414

theorem c305310 (m : Model) : m.v 42 = m.v 195 → ¬ 1 < m.q 1743 → ¬ m.v 123 = m.v 193 → m.v 15 = m.v 102 → m.v 105 ≤ m.v 112 → False := by
  intro p2901 n1104 n4602 p2980 p6158
  have p138 : m.v 33 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305164 m tmp)
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  have p3767 : m.v 194 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305215 m tmp)
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  have p56 : m.v 105 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305184 m tmp)
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  have p367 : m.v 195 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305128 m tmp)
  have p371 : m.v 33 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305132 m tmp)
  have p365 : m.v 195 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305127 m tmp)
  have n3774 : ¬ m.v 24 = m.v 194 := (fun tmp => c305214 m tmp)
  have n363 : ¬ m.q 195 = 1 := (fun tmp => c305212 m tmp)
  have n61 : ¬ m.v 15 ≤ m.v 24 := (fun tmp => c305171 m tmp)
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  have n5384 : ¬ m.v 105 = m.v 194 := (fun tmp => c305083 m tmp)
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  have p1401 : m.q 1743 < 1 := Classical.byContradiction (fun tmp => c3019 m n1104 tmp n1402)
  have n1414 : ¬ m.v 193 ≤ m.v 195 := (fun tmp => c3048 m p1401 tmp)
  have p1413 : m.v 195 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_total n1414 tmp)
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c2993 m tmp n1104)
  have n1400 : ¬ m.v 193 ≤ m.v 194 := (fun tmp => c3016 m p1387 tmp)
  have p2982 : m.v 102 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2980 tmp)
  have n3303 : ¬ m.v 15 ≤ m.v 104 := (fun tmp => c284940 m p2982 tmp)
  have n3302 : ¬ m.v 15 = m.v 104 := (fun tmp => neg_eq_left tmp n3303)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c884 m tmp n425)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n206 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c418 m p191 tmp)
  have p205 : m.v 15 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n206 tmp)
  have p2890 : m.v 102 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p2982 p205 tmp)
  have p2981 : m.v 15 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_eq_left p2980 tmp)
  have p2061 : m.v 33 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p138 p2981 tmp)
  have p2291 : m.v 24 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p60 p2981 tmp)
  have n2993 : ¬ m.v 51 = m.v 194 := (fun tmp => c7521 m p2980 tmp)
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c285552 m tmp p6158)
  have n962 : ¬ m.q 933 = 1 := (fun tmp => c2069 m tmp n974)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2037 m n425 tmp n962)
  have n964 : ¬ m.v 123 ≤ m.v 204 := (fun tmp => c2048 m p961 tmp)
  have p963 : m.v 204 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n964 tmp)
  have p1115 : m.v 114 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p913 p6158 tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c2391 m tmp p1115)
  have n918 : ¬ m.v 102 ≤ m.v 105 := (fun tmp => c285032 m tmp p6158)
  have n906 : ¬ m.q 924 = 1 := (fun tmp => c1941 m tmp n918)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c305114 m tmp n906)
  have n914 : ¬ m.v 105 ≤ m.v 114 := (fun tmp => c1932 m p905 tmp)
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => neg_trans p6158 tmp n914)
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c2393 m tmp n1116)
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c2361 m n584 tmp n1103)
  have n1112 : ¬ m.v 114 ≤ m.v 123 := (fun tmp => c2384 m p1102 tmp)
  have n4488 : ¬ m.v 114 ≤ m.v 204 := (fun tmp => neg_trans tmp p963 n1112)
  have n4495 : ¬ m.v 114 = m.v 204 := (fun tmp => neg_eq_left tmp n4488)
  have n1106 : ¬ m.v 123 ≤ m.v 285 := (fun tmp => c2372 m p1102 tmp)
  have p1105 : m.v 285 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n1106 tmp)
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c2052 m p961 tmp)
  have n4578 : ¬ m.v 112 ≤ m.v 204 := (fun tmp => neg_trans p6158 tmp n966)
  have n4586 : ¬ m.v 112 = m.v 204 := (fun tmp => neg_eq_left tmp n4578)
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c1920 m p905 tmp)
  have n4762 : ¬ m.v 112 ≤ m.v 195 := (fun tmp => neg_trans p1115 tmp n908)
  have n4770 : ¬ m.v 112 = m.v 195 := (fun tmp => neg_eq_left tmp n4762)
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c398 m p191 tmp)
  have n910 : ¬ m.v 105 ≤ m.v 195 := (fun tmp => c1924 m p905 tmp)
  have p909 : m.v 195 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n910 tmp)
  have p907 : m.v 195 ≤ m.v 114 := Classical.byContradiction (fun tmp => neg_total n908 tmp)
  have p2894 : m.v 42 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_eq_left p2901 tmp)
  have n2891 : ¬ m.outer 193 := (fun tmp => c7212 m p2901 tmp p2890)
  have n4505 : ¬ m.v 195 ≤ m.v 123 := (fun tmp => neg_trans p2894 tmp n196)
  have p2204 : m.v 42 ≤ m.v 114 := Classical.byContradiction (fun tmp => neg_trans p2894 p907 tmp)
  have p2984 : m.v 42 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_trans p2894 p1413 tmp)
  have n2892 : ¬ m.v 41 ≤ m.v 194 := (fun tmp => c7215 m p2901 n2891 tmp)
  have n4511 : ¬ m.v 123 = m.v 195 := (fun tmp => neg_eq_right tmp n4505)
  have n2983 : ¬ m.outer 195 := (fun tmp => c7472 m p2980 tmp p2984)
  have p2893 : m.v 194 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_total n2892 tmp)
  have n5376 : ¬ m.v 105 ≤ m.v 194 := (fun tmp => c305084 m tmp n4602 n4511 n4770 n4495 n1400 n1402 n1103 n4586 p1105)
  have n2987 : ¬ m.v 194 ≤ m.v 51 := (fun tmp => c7475 m p2980 n2983 tmp)
  have p5377 : m.v 194 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n5376 tmp)
  have p2986 : m.v 51 ≤ m.v 194 := Classical.byContradiction (fun tmp => neg_total tmp n2987)
  have n4883 : ¬ m.v 11 ≤ m.v 51 := (fun tmp => c290368 m tmp n2987)
  have n251 : ¬ m.v 14 ≤ m.v 51 := (fun tmp => c290428 m tmp n2987)
  have n6263 : ¬ m.v 21 ≤ m.v 51 := (fun tmp => c290458 m tmp n2987)
  have n484 : ¬ m.v 23 ≤ m.v 51 := (fun tmp => c290524 m tmp n2987)
  have n640 : ¬ m.v 32 ≤ m.v 51 := (fun tmp => c290591 m tmp n2987)
  have n2067 : ¬ m.v 104 ≤ m.v 51 := (fun tmp => c290693 m tmp n2987)
  have n2021 : ¬ m.v 105 ≤ m.v 51 := (fun tmp => neg_trans p5377 tmp n2987)
  have n735 : ¬ m.v 41 ≤ m.v 51 := (fun tmp => neg_trans p2893 tmp n2987)
  have p4884 : m.v 51 ≤ m.v 11 := Classical.byContradiction (fun tmp => c284172 m p2986 tmp)
  have p250 : m.v 51 ≤ m.v 14 := Classical.byContradiction (fun tmp => c284174 m p2986 tmp)
  have p6264 : m.v 51 ≤ m.v 21 := Classical.byContradiction (fun tmp => c284175 m p2986 tmp)
  have p483 : m.v 51 ≤ m.v 23 := Classical.byContradiction (fun tmp => c284177 m p2986 tmp)
  have p481 : m.v 51 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_trans p2986 p3767 tmp)
  have p639 : m.v 51 ≤ m.v 32 := Classical.byContradiction (fun tmp => c284179 m p2986 tmp)
  have p2066 : m.v 51 ≤ m.v 104 := Classical.byContradiction (fun tmp => c284180 m p2986 tmp)
  have p2296 : m.v 51 ≤ m.v 113 := Classical.byContradiction (fun tmp => c284181 m p2986 tmp)
  have p2020 : m.v 51 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_trans p2986 p5377 tmp)
  have p734 : m.v 51 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_trans p2986 p2893 tmp)
  have n4882 : ¬ m.v 11 = m.v 51 := (fun tmp => neg_eq_left tmp n4883)
  have n240 : ¬ m.q 132 = 1 := (fun tmp => c513 m tmp n251)
  have n6262 : ¬ m.v 21 = m.v 51 := (fun tmp => neg_eq_left tmp n6263)
  have n472 : ¬ m.q 213 = 1 := (fun tmp => c1013 m tmp n484)
  have n628 : ¬ m.q 294 = 1 := (fun tmp => c1349 m tmp n640)
  have n2073 : ¬ m.v 51 = m.v 104 := (fun tmp => neg_eq_right tmp n2067)
  have n2027 : ¬ m.v 51 = m.v 105 := (fun tmp => neg_eq_right tmp n2021)
  have n724 : ¬ m.q 375 = 1 := (fun tmp => c1551 m tmp n735)
  have n194 : ¬ 1 < m.q 132 := (fun tmp => c511 m tmp p250)
  have n241 : ¬ 1 < m.q 213 := (fun tmp => c1011 m tmp p483)
  have p248 : m.v 51 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p481 p60 tmp)
  have n474 : ¬ 1 < m.q 294 := (fun tmp => c1347 m tmp p639)
  have n630 : ¬ 1 < m.q 375 := (fun tmp => c1549 m tmp p734)
  have n3314 : ¬ m.v 33 = m.v 194 := (fun tmp => c305052 m tmp n472)
  have p239 : m.q 132 < 1 := Classical.byContradiction (fun tmp => c487 m n194 tmp n240)
  have p471 : m.q 213 < 1 := Classical.byContradiction (fun tmp => c985 m n241 tmp n472)
  have p627 : m.q 294 < 1 := Classical.byContradiction (fun tmp => c1321 m n474 tmp n628)
  have p723 : m.q 375 < 1 := Classical.byContradiction (fun tmp => c1525 m n630 tmp n724)
  have n243 : ¬ m.v 51 ≤ m.v 132 := (fun tmp => c496 m p239 tmp)
  have n245 : ¬ m.v 15 ≤ m.v 132 := (fun tmp => c500 m p239 tmp)
  have n253 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c516 m p239 tmp)
  have n476 : ¬ m.v 51 ≤ m.v 213 := (fun tmp => c996 m p471 tmp)
  have n478 : ¬ m.v 24 ≤ m.v 213 := (fun tmp => c1000 m p471 tmp)
  have n486 : ¬ m.v 23 ≤ m.v 24 := (fun tmp => c1016 m p471 tmp)
  have n632 : ¬ m.v 51 ≤ m.v 294 := (fun tmp => c1332 m p627 tmp)
  have n634 : ¬ m.v 33 ≤ m.v 294 := (fun tmp => c1336 m p627 tmp)
  have n638 : ¬ m.v 33 ≤ m.v 51 := (fun tmp => c1344 m p627 tmp)
  have n642 : ¬ m.v 32 ≤ m.v 33 := (fun tmp => c1352 m p627 tmp)
  have n733 : ¬ m.v 42 ≤ m.v 51 := (fun tmp => c1546 m p723 tmp)
  have p242 : m.v 132 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_total n243 tmp)
  have n1012 : ¬ m.v 105 ≤ m.v 132 := (fun tmp => neg_trans p2020 tmp n243)
  have n4597 : ¬ m.v 194 ≤ m.v 132 := (fun tmp => neg_trans p2986 tmp n243)
  have n3273 : ¬ m.v 11 ≤ m.v 132 := (fun tmp => neg_trans p4884 tmp n243)
  have n2050 : ¬ m.v 23 ≤ m.v 132 := (fun tmp => neg_trans p483 tmp n243)
  have n2004 : ¬ m.v 24 ≤ m.v 132 := (fun tmp => neg_trans p481 tmp n243)
  have n1159 : ¬ m.v 113 ≤ m.v 132 := (fun tmp => neg_trans p2296 tmp n243)
  have n6265 : ¬ m.v 102 ≤ m.v 132 := (fun tmp => neg_trans p2981 tmp n245)
  have n4898 : ¬ m.v 14 ≤ m.v 24 := (fun tmp => neg_trans tmp p60 n253)
  have n3288 : ¬ m.v 14 ≤ m.v 105 := (fun tmp => neg_trans tmp p56 n253)
  have p475 : m.v 213 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_total n476 tmp)
  have n1989 : ¬ m.v 15 ≤ m.v 213 := (fun tmp => neg_trans p248 tmp n476)
  have n2035 : ¬ m.v 14 ≤ m.v 213 := (fun tmp => neg_trans p250 tmp n476)
  have n1454 : ¬ m.v 194 ≤ m.v 213 := (fun tmp => neg_trans p2986 tmp n476)
  have n2583 : ¬ m.v 11 ≤ m.v 213 := (fun tmp => neg_trans p4884 tmp n476)
  have n3735 : ¬ m.v 21 ≤ m.v 213 := (fun tmp => neg_trans p6264 tmp n476)
  have n2970 : ¬ m.v 32 ≤ m.v 213 := (fun tmp => neg_trans p639 tmp n476)
  have n4580 : ¬ m.v 113 ≤ m.v 213 := (fun tmp => neg_trans p2296 tmp n476)
  have n5345 : ¬ m.v 102 ≤ m.v 213 := (fun tmp => neg_trans p2291 tmp n478)
  have n2598 : ¬ m.v 23 ≤ m.v 105 := (fun tmp => neg_trans tmp p54 n486)
  have n3750 : ¬ m.v 23 ≤ m.v 195 := (fun tmp => neg_trans tmp p367 n486)
  have n6278 : ¬ m.v 23 ≤ m.v 33 := (fun tmp => neg_trans tmp p371 n486)
  have n2909 : ¬ m.v 24 ≤ m.v 294 := (fun tmp => neg_trans p481 tmp n632)
  have n2955 : ¬ m.v 23 ≤ m.v 294 := (fun tmp => neg_trans p483 tmp n632)
  have n3275 : ¬ m.v 21 ≤ m.v 294 := (fun tmp => neg_trans p6264 tmp n632)
  have n4519 : ¬ m.v 105 ≤ m.v 294 := (fun tmp => neg_trans p2020 tmp n632)
  have n4565 : ¬ m.v 104 ≤ m.v 294 := (fun tmp => neg_trans p2066 tmp n632)
  have n4885 : ¬ m.v 102 ≤ m.v 294 := (fun tmp => neg_trans p2061 tmp n634)
  have n2924 : ¬ m.v 33 ≤ m.v 213 := (fun tmp => neg_trans tmp p475 n638)
  have n3290 : ¬ m.v 32 ≤ m.v 195 := (fun tmp => neg_trans tmp p365 n642)
  have p732 : m.v 51 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n733 tmp)
  have n3108 : ¬ m.v 42 ≤ m.v 213 := (fun tmp => neg_trans tmp p475 n733)
  have n2941 : ¬ m.v 195 ≤ m.v 51 := (fun tmp => neg_trans p2894 tmp n733)
  have n4551 : ¬ m.v 195 ≤ m.v 132 := (fun tmp => neg_trans tmp p242 n2941)
  have p1011 : m.v 132 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_trans p242 p2020 tmp)
  have p1158 : m.v 132 ≤ m.v 113 := Classical.byContradiction (fun tmp => neg_trans p242 p2296 tmp)
  have n1004 : ¬ m.q 942 = 1 := (fun tmp => c2159 m tmp n1012)
  have n4603 : ¬ m.v 132 = m.v 194 := (fun tmp => neg_eq_right tmp n4597)
  have n3272 : ¬ m.v 11 = m.v 132 := (fun tmp => neg_eq_left tmp n3273)
  have n2057 : ¬ m.v 23 = m.v 132 := (fun tmp => neg_eq_left tmp n2050)
  have n2011 : ¬ m.v 24 = m.v 132 := (fun tmp => neg_eq_left tmp n2004)
  have n1148 : ¬ m.q 1023 = 1 := (fun tmp => c2489 m tmp n1159)
  have n6273 : ¬ m.v 102 = m.v 132 := (fun tmp => neg_eq_left tmp n6265)
  have n4897 : ¬ m.v 14 = m.v 24 := (fun tmp => neg_eq_left tmp n4898)
  have n3287 : ¬ m.v 14 = m.v 105 := (fun tmp => neg_eq_left tmp n3288)
  have n1996 : ¬ m.v 15 = m.v 213 := (fun tmp => neg_eq_left tmp n1989)
  have n2042 : ¬ m.v 14 = m.v 213 := (fun tmp => neg_eq_left tmp n2035)
  have n1444 : ¬ m.q 1752 = 1 := (fun tmp => c3139 m tmp n1454)
  have n2582 : ¬ m.v 11 = m.v 213 := (fun tmp => neg_eq_left tmp n2583)
  have n3743 : ¬ m.v 21 = m.v 213 := (fun tmp => neg_eq_left tmp n3735)
  have n2977 : ¬ m.v 32 = m.v 213 := (fun tmp => neg_eq_left tmp n2970)
  have n4587 : ¬ m.v 113 = m.v 213 := (fun tmp => neg_eq_left tmp n4580)
  have n5353 : ¬ m.v 102 = m.v 213 := (fun tmp => neg_eq_left tmp n5345)
  have n2597 : ¬ m.v 23 = m.v 105 := (fun tmp => neg_eq_left tmp n2598)
  have n3758 : ¬ m.v 23 = m.v 195 := (fun tmp => neg_eq_left tmp n3750)
  have n6277 : ¬ m.v 23 = m.v 33 := (fun tmp => neg_eq_left tmp n6278)
  have n2916 : ¬ m.v 24 = m.v 294 := (fun tmp => neg_eq_left tmp n2909)
  have n2962 : ¬ m.v 23 = m.v 294 := (fun tmp => neg_eq_left tmp n2955)
  have n3283 : ¬ m.v 21 = m.v 294 := (fun tmp => neg_eq_left tmp n3275)
  have n4526 : ¬ m.v 105 = m.v 294 := (fun tmp => neg_eq_left tmp n4519)
  have n4572 : ¬ m.v 104 = m.v 294 := (fun tmp => neg_eq_left tmp n4565)
  have n4893 : ¬ m.v 102 = m.v 294 := (fun tmp => neg_eq_left tmp n4885)
  have n2931 : ¬ m.v 33 = m.v 213 := (fun tmp => neg_eq_left tmp n2924)
  have n3298 : ¬ m.v 32 = m.v 195 := (fun tmp => neg_eq_left tmp n3290)
  have p2940 : m.v 51 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_trans p732 p2894 tmp)
  have n4534 : ¬ m.v 114 ≤ m.v 213 := (fun tmp => neg_trans p2204 tmp n3108)
  have n2947 : ¬ m.v 51 = m.v 195 := (fun tmp => neg_eq_right tmp n2941)
  have n4557 : ¬ m.v 132 = m.v 195 := (fun tmp => neg_eq_right tmp n4551)
  have n473 : ¬ 1 < m.q 942 := (fun tmp => c2157 m tmp p1011)
  have n629 : ¬ 1 < m.q 1023 := (fun tmp => c2487 m tmp p1158)
  have p6292 : m.v 24 = m.v 32 := Classical.byContradiction (fun tmp => c277350 m n363 n472 n628 n1444 n2916 n2931 n2947 n2962 n2977 n2993 n3283 n3298 n3314 n3743 n3758 n3774 n6262 n6277 tmp)
  have n4541 : ¬ m.v 114 = m.v 213 := (fun tmp => neg_eq_left tmp n4534)
  have p1003 : m.q 942 < 1 := Classical.byContradiction (fun tmp => c2137 m n473 tmp n1004)
  have p1147 : m.q 1023 < 1 := Classical.byContradiction (fun tmp => c2461 m n629 tmp n1148)
  have p6294 : m.v 32 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_eq_right p6292 tmp)
  have n6304 : ¬ m.v 105 = m.v 113 := (fun tmp => c17600 m p6292 tmp)
  have n1016 : ¬ m.v 104 ≤ m.v 105 := (fun tmp => c2166 m p1003 tmp)
  have n1161 : ¬ m.v 113 ≤ m.v 114 := (fun tmp => c2492 m p1147 tmp)
  have n5373 : ¬ m.v 15 ≤ m.v 32 := (fun tmp => neg_trans tmp p6294 n61)
  have n5360 : ¬ m.v 104 ≤ m.v 195 := (fun tmp => neg_trans tmp p909 n1016)
  have n6280 : ¬ m.v 104 ≤ m.v 114 := (fun tmp => neg_trans tmp p913 n1016)
  have n4900 : ¬ m.v 113 ≤ m.v 195 := (fun tmp => neg_trans tmp p907 n1161)
  have n5372 : ¬ m.v 15 = m.v 32 := (fun tmp => neg_eq_left tmp n5373)
  have n5368 : ¬ m.v 104 = m.v 195 := (fun tmp => neg_eq_left tmp n5360)
  have n6288 : ¬ m.v 104 = m.v 114 := (fun tmp => neg_eq_left tmp n6280)
  have n4908 : ¬ m.v 113 = m.v 195 := (fun tmp => neg_eq_left tmp n4900)
  have n2612 : ¬ m.v 24 = m.v 104 := (fun tmp => c305251 m p2940 n5372 tmp n908 n638)
  have p4924 : m.v 114 = m.v 194 := Classical.byContradiction (fun tmp => c277375 m n906 n1004 n1148 n1444 n4526 n4541 n4557 n4572 n4587 n4603 n4893 n4908 tmp n5353 n5368 n5384 n6273 n6288 n6304)
  have p4912 : m.v 15 = m.v 23 := Classical.byContradiction (fun tmp => c277333 m n51 n240 n472 n1004 n1996 n2011 n2027 n2042 n2057 n2073 n2582 n2597 n2612 n3272 n3287 n3302 n4882 n4897 tmp)
  exact c13400 m p4912 p4924

theorem c305311 (m : Model) : ¬ m.v 203 ≤ m.v 51 → False := by
  intro n3171
  have p3170 : m.v 51 ≤ m.v 203 := Classical.byContradiction (fun tmp => neg_total tmp n3171)
  have n484 : ¬ m.v 23 ≤ m.v 51 := (fun tmp => c291467 m tmp n3171)
  have p483 : m.v 51 ≤ m.v 23 := Classical.byContradiction (fun tmp => c284187 m p3170 tmp)
  have n472 : ¬ m.q 213 = 1 := (fun tmp => c1013 m tmp n484)
  have n241 : ¬ 1 < m.q 213 := (fun tmp => c1011 m tmp p483)
  have p471 : m.q 213 < 1 := Classical.byContradiction (fun tmp => c985 m n241 tmp n472)
  have n476 : ¬ m.v 51 ≤ m.v 213 := (fun tmp => c996 m p471 tmp)
  have p475 : m.v 213 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_total n476 tmp)
  have n1539 : ¬ m.v 203 ≤ m.v 213 := (fun tmp => neg_trans p3170 tmp n476)
  have p1538 : m.v 213 ≤ m.v 203 := Classical.byContradiction (fun tmp => neg_trans p475 p3170 tmp)
  have n1528 : ¬ m.q 1833 = 1 := (fun tmp => c3331 m tmp n1539)
  have n1239 : ¬ 1 < m.q 1833 := (fun tmp => c3329 m tmp p1538)
  exact c305209 m n1528 n1239

theorem c305312 (m : Model) : m.v 33 = m.v 193 → m.v 103 ≤ m.v 15 → False := by
  intro p3176 p3166
  have p3171 : m.v 203 ≤ m.v 51 := Classical.byContradiction (fun tmp => c305311 m tmp)
  have n3167 : ¬ m.outer 204 := (fun tmp => c8042 m p3176 tmp p3166)
  exact c8045 m p3176 n3167 p3171

theorem c305313 (m : Model) : m.v 42 = m.v 195 → ¬ m.v 123 = m.v 193 → m.v 15 = m.v 102 → m.v 105 ≤ m.v 112 → False := by
  intro p2901 n4602 p2980 p6158
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c883 m tmp n425)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c892 m p423 tmp)
  have p427 : m.v 204 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n428 tmp)
  have p2894 : m.v 42 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_eq_left p2901 tmp)
  have p1104 : 1 < m.q 1743 := Classical.byContradiction (fun tmp => c305310 m p2901 tmp n4602 p2980 p6158)
  have p1409 : m.v 204 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_trans p427 p2894 tmp)
  exact c3039 m p1104 p1409

theorem c305314 (m : Model) : m.v 15 = m.v 102 → m.v 105 ≤ m.v 112 → ¬ m.v 24 = m.v 31 → False := by
  intro p2980 p6158 n6154
  have p375 : m.v 24 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305136 m tmp)
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  have n363 : ¬ m.q 195 = 1 := (fun tmp => c305212 m tmp)
  have n3766 : ¬ m.v 24 ≤ m.v 194 := (fun tmp => c305213 m tmp)
  have n1089 : ¬ 1 < m.q 1742 := (fun tmp => c4168 m tmp)
  have p3171 : m.v 203 ≤ m.v 51 := Classical.byContradiction (fun tmp => c305311 m tmp)
  have p1115 : m.v 114 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p913 p6158 tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c2391 m tmp p1115)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c883 m tmp n425)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c892 m p423 tmp)
  have p427 : m.v 204 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n428 tmp)
  have n2968 : ¬ m.v 31 ≤ m.v 204 := (fun tmp => neg_trans tmp p427 n594)
  have n2976 : ¬ m.v 31 = m.v 204 := (fun tmp => neg_eq_left tmp n2968)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c305111 m p6158 tmp)
  have p2864 : m.v 285 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n2863 tmp)
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c912 m p423 tmp)
  have n2953 : ¬ m.v 22 ≤ m.v 285 := (fun tmp => neg_trans tmp p2864 n438)
  have n2961 : ¬ m.v 22 = m.v 285 := (fun tmp => neg_eq_left tmp n2953)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n6125 : ¬ m.v 21 ≤ m.v 42 := (fun tmp => neg_trans p375 tmp n434)
  have n6124 : ¬ m.v 21 = m.v 42 := (fun tmp => neg_eq_left tmp n6125)
  have n430 : ¬ m.v 24 ≤ m.v 204 := (fun tmp => c896 m p423 tmp)
  have n3597 : ¬ m.v 21 ≤ m.v 204 := (fun tmp => neg_trans p375 tmp n430)
  have n3605 : ¬ m.v 21 = m.v 204 := (fun tmp => neg_eq_left tmp n3597)
  have p2461 : m.v 105 ≤ m.v 22 := Classical.byContradiction (fun tmp => c286323 m p6158 tmp)
  have n918 : ¬ m.v 102 ≤ m.v 105 := (fun tmp => c285032 m tmp p6158)
  have n906 : ¬ m.q 924 = 1 := (fun tmp => c1941 m tmp n918)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c305114 m tmp n906)
  have n910 : ¬ m.v 105 ≤ m.v 195 := (fun tmp => c1924 m p905 tmp)
  have n3612 : ¬ m.v 22 ≤ m.v 195 := (fun tmp => neg_trans p2461 tmp n910)
  have n3620 : ¬ m.v 22 = m.v 195 := (fun tmp => neg_eq_left tmp n3612)
  have p2463 : m.v 114 ≤ m.v 31 := Classical.byContradiction (fun tmp => c287776 m p1115 tmp)
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c1920 m p905 tmp)
  have n3152 : ¬ m.v 31 ≤ m.v 195 := (fun tmp => neg_trans p2463 tmp n908)
  have n3160 : ¬ m.v 31 = m.v 195 := (fun tmp => neg_eq_left tmp n3152)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have n2885 : ¬ m.v 33 = m.v 204 := (fun tmp => c305191 m tmp n583)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have n3137 : ¬ m.v 21 ≤ m.v 285 := (fun tmp => neg_trans p375 tmp n2863)
  have n3145 : ¬ m.v 21 = m.v 285 := (fun tmp => neg_eq_left tmp n3137)
  have p6143 : m.v 114 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p913 p973 tmp)
  have n6139 : ¬ m.v 22 = m.v 33 := (fun tmp => c17092 m tmp p6143)
  have n2870 : ¬ m.v 24 = m.v 285 := (fun tmp => neg_eq_left tmp n2863)
  have p2982 : m.v 102 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2980 tmp)
  have n2992 : ¬ m.v 42 = m.v 193 := (fun tmp => c7520 m p2980 tmp)
  have p3166 : m.v 103 ≤ m.v 15 := Classical.byContradiction (fun tmp => c285513 m p2982 tmp)
  have p3626 : m.v 112 ≤ m.v 15 := Classical.byContradiction (fun tmp => c286878 m p2982 tmp)
  have n4602 : ¬ m.v 123 = m.v 193 := (fun tmp => c305308 m tmp n6154 n2992 n584)
  have n3176 : ¬ m.v 33 = m.v 193 := (fun tmp => c305312 m tmp p3166)
  have n2901 : ¬ m.v 42 = m.v 195 := (fun tmp => c305313 m tmp n4602 p2980 p6158)
  have p3636 : m.v 24 = m.v 193 := Classical.byContradiction (fun tmp => c277347 m n363 n424 n583 n1402 n2870 n2885 n2901 n2961 n2976 n2992 n3145 n3160 n3176 n3605 n3620 tmp n6124 n6139 n6154)
  have p3628 : m.v 24 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_eq_left p3636 tmp)
  have n3627 : ¬ m.outer 285 := (fun tmp => c9442 m p3636 tmp p3626)
  have n1400 : ¬ m.v 193 ≤ m.v 194 := (fun tmp => neg_trans p3628 tmp n3766)
  have n3631 : ¬ m.v 284 ≤ m.v 51 := (fun tmp => c9445 m p3636 n3627 tmp)
  have n1388 : ¬ m.q 1742 = 1 := (fun tmp => c3017 m tmp n1400)
  have p3630 : m.v 51 ≤ m.v 284 := Classical.byContradiction (fun tmp => neg_total tmp n3631)
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c2989 m n1089 tmp n1388)
  have p1390 : m.v 203 ≤ m.v 284 := Classical.byContradiction (fun tmp => neg_trans p3171 p3630 tmp)
  exact c2996 m p1387 p1390

theorem c305315 (m : Model) : m.v 24 = m.v 193 → ¬ m.v 15 = m.v 102 → ¬ m.v 22 = m.v 123 → ¬ m.v 24 = m.v 123 → ¬ m.v 13 = m.v 24 → ¬ m.v 13 = m.v 204 → ¬ m.v 15 = m.v 204 → ¬ m.q 123 = 1 → ¬ m.v 11 = m.v 204 → ¬ m.v 11 = m.v 123 → ¬ m.v 24 ≤ m.v 42 → ¬ m.q 204 = 1 → ¬ 1 < m.q 1014 → ¬ m.q 933 = 1 → ¬ m.v 22 = m.v 105 → ¬ m.v 13 = m.v 105 → False := by
  intro p3636 n2980 n2056 n1965 n4759 n2041 n1950 n192 n2444 n3134 n434 n424 n584 n962 n2459 n3149
  have p62 : m.v 24 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305156 m tmp)
  have n3766 : ¬ m.v 24 ≤ m.v 194 := (fun tmp => c305213 m tmp)
  have p371 : m.v 33 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305132 m tmp)
  have n1089 : ¬ 1 < m.q 1742 := (fun tmp => c4168 m tmp)
  have p3171 : m.v 203 ≤ m.v 51 := Classical.byContradiction (fun tmp => c305311 m tmp)
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  have n4745 : ¬ m.v 11 ≤ m.v 42 := (fun tmp => neg_trans p62 tmp n434)
  have n4744 : ¬ m.v 11 = m.v 42 := (fun tmp => neg_eq_left tmp n4745)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have p3628 : m.v 24 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_eq_left p3636 tmp)
  have n2985 : ¬ m.v 193 ≤ m.v 42 := (fun tmp => neg_trans p3628 tmp n434)
  have n1400 : ¬ m.v 193 ≤ m.v 194 := (fun tmp => neg_trans p3628 tmp n3766)
  have p3168 : m.v 33 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_trans p371 p3628 tmp)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c284997 m tmp p3628)
  have n2476 : ¬ m.v 103 ≤ m.v 24 := (fun tmp => c285486 m tmp p3628)
  have n2065 : ¬ m.v 103 ≤ m.v 42 := (fun tmp => c290211 m tmp n2985)
  have n1388 : ¬ m.q 1742 = 1 := (fun tmp => c3017 m tmp n1400)
  have n3164 : ¬ m.v 15 = m.v 103 := (fun tmp => c305054 m tmp p3171 p3168)
  have n2474 : ¬ m.v 24 = m.v 103 := (fun tmp => neg_eq_right tmp n2476)
  have n2072 : ¬ m.v 42 = m.v 103 := (fun tmp => neg_eq_right tmp n2065)
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c2989 m n1089 tmp n1388)
  have n1390 : ¬ m.v 203 ≤ m.v 284 := (fun tmp => c2996 m p1387 tmp)
  have p1389 : m.v 284 ≤ m.v 203 := Classical.byContradiction (fun tmp => neg_total n1390 tmp)
  have p3631 : m.v 284 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_trans p1389 p3171 tmp)
  have p3627 : m.outer 285 := Classical.byContradiction (fun tmp => c9445 m p3636 tmp p3631)
  have n3626 : ¬ m.v 112 ≤ m.v 15 := (fun tmp => c9442 m p3636 p3627 tmp)
  have n4592 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => c286755 m tmp n3626)
  have n4776 : ¬ m.v 22 ≤ m.v 15 := (fun tmp => c286786 m tmp n3626)
  have n4590 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_right tmp n4592)
  have n4774 : ¬ m.v 15 = m.v 22 := (fun tmp => neg_eq_right tmp n4776)
  have p1935 : m.v 33 = m.v 105 := Classical.byContradiction (fun tmp => c305086 m n2292 n4590 tmp n2980 n584)
  have p1981 : m.v 42 = m.v 105 := Classical.byContradiction (fun tmp => c277330 m n51 n192 n424 n962 n1950 n1965 tmp n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 n3164 n4744 n4759 n4774)
  have p1928 : m.v 33 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_eq_left p1935 tmp)
  have p1975 : m.v 105 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_eq_right p1981 tmp)
  exact neg_trans p1928 p1975 n592

theorem c305317 (m : Model) : ¬ m.v 112 ≤ m.v 15 → ¬ m.v 42 = m.v 114 → ¬ m.v 42 = m.v 112 → m.v 105 ≤ m.v 112 → False := by
  intro n3626 n2211 n2302 p6158
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  have p4577 : m.v 24 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305157 m tmp)
  have p2967 : m.v 105 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305188 m tmp)
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  have p138 : m.v 33 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305164 m tmp)
  have n129 : ¬ m.q 114 = 1 := (fun tmp => c305139 m tmp)
  have p1115 : m.v 114 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p913 p6158 tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c2391 m tmp p1115)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c884 m tmp n425)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c398 m p191 tmp)
  have n2278 : ¬ m.v 31 ≤ m.v 123 := (fun tmp => neg_trans p593 tmp n196)
  have n2286 : ¬ m.v 31 = m.v 123 := (fun tmp => neg_eq_left tmp n2278)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n2188 : ¬ m.v 33 ≤ m.v 123 := (fun tmp => neg_trans p591 tmp n196)
  have n2195 : ¬ m.v 33 = m.v 123 := (fun tmp => neg_eq_left tmp n2188)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have n5220 : ¬ m.v 13 ≤ m.v 33 := (fun tmp => c281795 m tmp n596)
  have n5219 : ¬ m.v 13 = m.v 33 := (fun tmp => neg_eq_left tmp n5220)
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c1240 m p582 tmp)
  have n2263 : ¬ m.v 13 ≤ m.v 285 := (fun tmp => c281817 m tmp n590)
  have n2271 : ¬ m.v 13 = m.v 285 := (fun tmp => neg_eq_left tmp n2263)
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c285552 m tmp p6158)
  have n962 : ¬ m.q 933 = 1 := (fun tmp => c2069 m tmp n974)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2037 m n425 tmp n962)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n3595 : ¬ m.v 12 ≤ m.v 123 := (fun tmp => neg_trans p2967 tmp n970)
  have n3594 : ¬ m.v 12 = m.v 123 := (fun tmp => neg_eq_left tmp n3595)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c883 m tmp n425)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n5205 : ¬ m.v 12 ≤ m.v 42 := (fun tmp => neg_trans p4577 tmp n434)
  have n5204 : ¬ m.v 12 = m.v 42 := (fun tmp => neg_eq_left tmp n5205)
  have n918 : ¬ m.v 102 ≤ m.v 105 := (fun tmp => c285032 m tmp p6158)
  have n906 : ¬ m.q 924 = 1 := (fun tmp => c1941 m tmp n918)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c305114 m tmp n906)
  have n914 : ¬ m.v 105 ≤ m.v 114 := (fun tmp => c1932 m p905 tmp)
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => neg_trans p6158 tmp n914)
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c2393 m tmp n1116)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c390 m p191 tmp)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have n2462 : ¬ m.v 31 ≤ m.v 114 := (fun tmp => c281978 m tmp p1115)
  have n2470 : ¬ m.v 31 = m.v 114 := (fun tmp => neg_eq_left tmp n2462)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c305111 m p6158 tmp)
  have n2173 : ¬ m.v 15 ≤ m.v 285 := (fun tmp => neg_trans p60 tmp n2863)
  have n2180 : ¬ m.v 15 = m.v 285 := (fun tmp => neg_eq_left tmp n2173)
  have n2447 : ¬ m.v 12 ≤ m.v 285 := (fun tmp => neg_trans p4577 tmp n2863)
  have n2455 : ¬ m.v 12 = m.v 285 := (fun tmp => neg_eq_left tmp n2447)
  have n3150 : ¬ m.v 13 ≤ m.v 105 := (fun tmp => c278864 m tmp p6158)
  have n3610 : ¬ m.v 13 ≤ m.v 114 := (fun tmp => neg_trans tmp p913 n3150)
  have n3609 : ¬ m.v 13 = m.v 114 := (fun tmp => neg_eq_left tmp n3610)
  have n3624 : ¬ m.v 15 = m.v 112 := (fun tmp => neg_eq_right tmp n3626)
  have n5236 : ¬ m.v 31 ≤ m.v 15 := (fun tmp => c286817 m tmp n3626)
  have n2479 : ¬ m.v 112 ≤ m.v 33 := (fun tmp => neg_trans tmp p138 n3626)
  have n5234 : ¬ m.v 15 = m.v 31 := (fun tmp => neg_eq_right tmp n5236)
  have n2486 : ¬ m.v 33 = m.v 112 := (fun tmp => neg_eq_right tmp n2479)
  exact c277337 m n129 n192 n583 n1103 n2180 n2195 n2211 n2271 n2286 n2302 n2455 n2470 n2486 n3594 n3609 n3624 n5204 n5219 n5234

theorem c305318 (m : Model) : m.v 15 ≤ m.v 112 → ¬ m.v 15 = m.v 22 → ¬ m.v 42 = m.v 105 → ¬ m.v 42 = m.v 103 → m.v 105 ≤ m.v 112 → False := by
  intro p3625 n4774 n1981 n2072 p6158
  have n1908 : ¬ m.v 22 ≤ m.v 112 := (fun tmp => c280649 m tmp)
  have p375 : m.v 24 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305136 m tmp)
  have p4577 : m.v 24 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305157 m tmp)
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  have p62 : m.v 24 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305156 m tmp)
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  have n61 : ¬ m.v 15 ≤ m.v 24 := (fun tmp => c305171 m tmp)
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  have p2461 : m.v 105 ≤ m.v 22 := Classical.byContradiction (fun tmp => c286323 m p6158 tmp)
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c285552 m tmp p6158)
  have n962 : ¬ m.q 933 = 1 := (fun tmp => c2069 m tmp n974)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2037 m n425 tmp n962)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n2048 : ¬ m.v 22 ≤ m.v 123 := (fun tmp => neg_trans p2461 tmp n970)
  have n2056 : ¬ m.v 22 = m.v 123 := (fun tmp => neg_eq_left tmp n2048)
  have n1958 : ¬ m.v 24 ≤ m.v 123 := (fun tmp => neg_trans p54 tmp n970)
  have n1965 : ¬ m.v 24 = m.v 123 := (fun tmp => neg_eq_left tmp n1958)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c883 m tmp n425)
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c912 m p423 tmp)
  have n4760 : ¬ m.v 13 ≤ m.v 24 := (fun tmp => c280456 m tmp n438)
  have n4759 : ¬ m.v 13 = m.v 24 := (fun tmp => neg_eq_left tmp n4760)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n4745 : ¬ m.v 11 ≤ m.v 42 := (fun tmp => neg_trans p62 tmp n434)
  have n4744 : ¬ m.v 11 = m.v 42 := (fun tmp => neg_eq_left tmp n4745)
  have n432 : ¬ m.v 22 ≤ m.v 204 := (fun tmp => c900 m p423 tmp)
  have n2033 : ¬ m.v 13 ≤ m.v 204 := (fun tmp => c280478 m tmp n432)
  have n2041 : ¬ m.v 13 = m.v 204 := (fun tmp => neg_eq_left tmp n2033)
  have n430 : ¬ m.v 24 ≤ m.v 204 := (fun tmp => c896 m p423 tmp)
  have n1943 : ¬ m.v 15 ≤ m.v 204 := (fun tmp => neg_trans p60 tmp n430)
  have n1950 : ¬ m.v 15 = m.v 204 := (fun tmp => neg_eq_left tmp n1943)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c884 m tmp n425)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c390 m p191 tmp)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c305111 m p6158 tmp)
  have p2864 : m.v 285 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n2863 tmp)
  have p2448 : m.v 285 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p2864 p4577 tmp)
  have n2444 : ¬ m.v 11 = m.v 204 := (fun tmp => c5852 m tmp p2448)
  have p3138 : m.v 285 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p2864 p375 tmp)
  have n3134 : ¬ m.v 11 = m.v 123 := (fun tmp => c7952 m tmp p3138)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have n2460 : ¬ m.v 22 ≤ m.v 105 := (fun tmp => neg_trans tmp p6158 n1908)
  have n2459 : ¬ m.v 22 = m.v 105 := (fun tmp => neg_eq_left tmp n2460)
  have n3150 : ¬ m.v 13 ≤ m.v 105 := (fun tmp => c278864 m tmp p6158)
  have n3149 : ¬ m.v 13 = m.v 105 := (fun tmp => neg_eq_left tmp n3150)
  have p3165 : m.v 15 ≤ m.v 103 := Classical.byContradiction (fun tmp => c279620 m p3625 tmp)
  have n3166 : ¬ m.v 103 ≤ m.v 15 := (fun tmp => c285407 m tmp p3625)
  have n2476 : ¬ m.v 103 ≤ m.v 24 := (fun tmp => neg_trans p3165 tmp n61)
  have n3164 : ¬ m.v 15 = m.v 103 := (fun tmp => neg_eq_right tmp n3166)
  have n2474 : ¬ m.v 24 = m.v 103 := (fun tmp => neg_eq_right tmp n2476)
  exact c277330 m n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 n3164 n4744 n4759 n4774

theorem c305319 (m : Model) : ¬ m.v 103 ≤ m.v 24 → m.v 15 = m.v 31 → ¬ m.v 15 = m.v 22 → ¬ m.v 42 = m.v 105 → ¬ m.v 42 = m.v 103 → ¬ m.v 15 = m.v 102 → ¬ m.v 22 = m.v 123 → ¬ m.v 24 = m.v 123 → ¬ m.v 13 = m.v 24 → ¬ m.v 11 = m.v 42 → ¬ m.v 13 = m.v 204 → ¬ m.v 15 = m.v 204 → ¬ m.q 123 = 1 → ¬ m.v 11 = m.v 204 → ¬ m.v 11 = m.v 123 → ¬ m.q 204 = 1 → ¬ 1 < m.q 1014 → ¬ m.q 933 = 1 → ¬ m.v 22 = m.v 105 → ¬ m.v 13 = m.v 105 → False := by
  intro n2476 p5234 n4774 n1981 n2072 n2980 n2056 n1965 n4759 n4744 n2041 n1950 n192 n2444 n3134 n424 n584 n962 n2459 n3149
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  have p5235 : m.v 15 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_eq_left p5234 tmp)
  have n4592 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => c279956 m tmp p5235)
  have n4590 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_right tmp n4592)
  have p5236 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p5234 tmp)
  have n2474 : ¬ m.v 24 = m.v 103 := (fun tmp => neg_eq_right tmp n2476)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c285517 m tmp n2476)
  have p3164 : m.v 15 = m.v 103 := Classical.byContradiction (fun tmp => c277330 m n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 tmp n4744 n4759 n4774)
  have p1935 : m.v 33 = m.v 105 := Classical.byContradiction (fun tmp => c305086 m n2292 n4590 tmp n2980 n584)
  have p3165 : m.v 15 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_eq_left p3164 tmp)
  have p3166 : m.v 103 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p3164 tmp)
  have p1923 : m.v 31 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p5236 p3165 tmp)
  have p1924 : m.v 103 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p3166 p5235 tmp)
  have p1925 : m.outer 102 := Classical.byContradiction (fun tmp => c4273 m p1935 tmp p1923)
  exact c4272 m p1935 p1925 p1924

theorem c305320 (m : Model) : ¬ m.v 125 ≤ m.v 62 → m.v 112 ≤ m.v 15 → m.q 1014 < 1 → False := by
  intro n2485 p3626 p1102
  have p1307 : m.v 125 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304806 m tmp)
  have p2484 : m.v 62 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_total tmp n2485)
  have n305 : ¬ m.v 143 ≤ m.v 62 := (fun tmp => neg_trans p1307 tmp n2485)
  have p306 : m.v 62 ≤ m.v 143 := Classical.byContradiction (fun tmp => neg_trans p2484 p1307 tmp)
  have n302 : ¬ m.q 143 = 1 := (fun tmp => c628 m tmp n305)
  have n301 : ¬ m.q 143 < 1 := (fun tmp => c626 m tmp p306)
  have p273 : 1 < m.q 143 := Classical.byContradiction (fun tmp => c617 m tmp n301 n302)
  have n311 : ¬ m.v 62 ≤ m.v 17 := (fun tmp => c637 m p273 tmp)
  have n313 : ¬ m.v 62 ≤ m.v 15 := (fun tmp => c641 m p273 tmp)
  have n315 : ¬ m.v 17 ≤ m.v 15 := (fun tmp => c645 m p273 tmp)
  have p312 : m.v 17 ≤ m.v 62 := Classical.byContradiction (fun tmp => neg_total tmp n311)
  have n4209 : ¬ m.v 125 ≤ m.v 15 := (fun tmp => neg_trans p2484 tmp n313)
  have p316 : m.v 15 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_total tmp n315)
  have p230 : m.v 17 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_trans p312 p2484 tmp)
  have n1143 : ¬ m.v 125 ≤ m.v 112 := (fun tmp => neg_trans tmp p3626 n4209)
  have p3718 : m.v 112 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_trans p3626 p316 tmp)
  have p1144 : m.v 112 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_trans p3718 p230 tmp)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2456 m tmp n1143)
  have n1132 : ¬ m.q 1016 < 1 := (fun tmp => c2454 m tmp p1144)
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c305192 m tmp n1133 p1102)
  exact c2429 m n614 n1132 n1133

theorem c305321 (m : Model) : m.v 15 = m.v 31 → ¬ m.v 15 = m.v 22 → m.v 125 ≤ m.v 62 → ¬ m.v 42 = m.v 105 → ¬ m.v 42 = m.v 103 → ¬ m.v 15 = m.v 102 → m.v 105 ≤ m.v 112 → False := by
  intro p5234 n4774 p2485 n1981 n2072 n2980 p6158
  have n1908 : ¬ m.v 22 ≤ m.v 112 := (fun tmp => c280649 m tmp)
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  have p375 : m.v 24 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305136 m tmp)
  have p4577 : m.v 24 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305157 m tmp)
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  have p62 : m.v 24 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305156 m tmp)
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  have n61 : ¬ m.v 15 ≤ m.v 24 := (fun tmp => c305171 m tmp)
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  have p2461 : m.v 105 ≤ m.v 22 := Classical.byContradiction (fun tmp => c286323 m p6158 tmp)
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c285552 m tmp p6158)
  have n962 : ¬ m.q 933 = 1 := (fun tmp => c2069 m tmp n974)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2037 m n425 tmp n962)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n2048 : ¬ m.v 22 ≤ m.v 123 := (fun tmp => neg_trans p2461 tmp n970)
  have n2056 : ¬ m.v 22 = m.v 123 := (fun tmp => neg_eq_left tmp n2048)
  have n1958 : ¬ m.v 24 ≤ m.v 123 := (fun tmp => neg_trans p54 tmp n970)
  have n1965 : ¬ m.v 24 = m.v 123 := (fun tmp => neg_eq_left tmp n1958)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c883 m tmp n425)
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c912 m p423 tmp)
  have n4760 : ¬ m.v 13 ≤ m.v 24 := (fun tmp => c280456 m tmp n438)
  have n4759 : ¬ m.v 13 = m.v 24 := (fun tmp => neg_eq_left tmp n4760)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n4745 : ¬ m.v 11 ≤ m.v 42 := (fun tmp => neg_trans p62 tmp n434)
  have n4744 : ¬ m.v 11 = m.v 42 := (fun tmp => neg_eq_left tmp n4745)
  have n432 : ¬ m.v 22 ≤ m.v 204 := (fun tmp => c900 m p423 tmp)
  have n2033 : ¬ m.v 13 ≤ m.v 204 := (fun tmp => c280478 m tmp n432)
  have n2041 : ¬ m.v 13 = m.v 204 := (fun tmp => neg_eq_left tmp n2033)
  have n430 : ¬ m.v 24 ≤ m.v 204 := (fun tmp => c896 m p423 tmp)
  have n1943 : ¬ m.v 15 ≤ m.v 204 := (fun tmp => neg_trans p60 tmp n430)
  have n1950 : ¬ m.v 15 = m.v 204 := (fun tmp => neg_eq_left tmp n1943)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c884 m tmp n425)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c390 m p191 tmp)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c305111 m p6158 tmp)
  have p2864 : m.v 285 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n2863 tmp)
  have p2448 : m.v 285 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p2864 p4577 tmp)
  have n2444 : ¬ m.v 11 = m.v 204 := (fun tmp => c5852 m tmp p2448)
  have p3138 : m.v 285 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p2864 p375 tmp)
  have n3134 : ¬ m.v 11 = m.v 123 := (fun tmp => c7952 m tmp p3138)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have p1115 : m.v 114 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p913 p6158 tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c2391 m tmp p1115)
  have n2460 : ¬ m.v 22 ≤ m.v 105 := (fun tmp => neg_trans tmp p6158 n1908)
  have n2459 : ¬ m.v 22 = m.v 105 := (fun tmp => neg_eq_left tmp n2460)
  have n3150 : ¬ m.v 13 ≤ m.v 105 := (fun tmp => c278864 m tmp p6158)
  have n3149 : ¬ m.v 13 = m.v 105 := (fun tmp => neg_eq_left tmp n3150)
  have p5235 : m.v 15 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_eq_left p5234 tmp)
  have n4592 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => c279956 m tmp p5235)
  have n4590 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_right tmp n4592)
  have p2476 : m.v 103 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305319 m tmp p5234 n4774 n1981 n2072 n2980 n2056 n1965 n4759 n4744 n2041 n1950 n192 n2444 n3134 n424 n584 n962 n2459 n3149)
  have n3165 : ¬ m.v 15 ≤ m.v 103 := (fun tmp => neg_trans tmp p2476 n61)
  have n3164 : ¬ m.v 15 = m.v 103 := (fun tmp => neg_eq_left tmp n3165)
  have p2474 : m.v 24 = m.v 103 := Classical.byContradiction (fun tmp => c277330 m n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 tmp n3134 n3149 n3164 n4744 n4759 n4774)
  have p2475 : m.v 24 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_eq_left p2474 tmp)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c284995 m tmp p2475)
  have p1935 : m.v 33 = m.v 105 := Classical.byContradiction (fun tmp => c305086 m n2292 n4590 tmp n2980 n584)
  have p1928 : m.v 33 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_eq_left p1935 tmp)
  have p2478 : m.v 33 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p1928 p6158 tmp)
  have p2477 : m.outer 123 := Classical.byContradiction (fun tmp => c5939 m p2474 tmp p2485)
  exact c5932 m p2474 p2477 p2478

theorem c305322 (m : Model) : ¬ m.v 15 = m.v 22 → ¬ m.v 112 ≤ m.v 105 → ¬ m.v 42 = m.v 105 → ¬ m.v 42 = m.v 114 → ¬ m.v 42 = m.v 112 → ¬ m.v 42 = m.v 103 → ¬ m.v 15 = m.v 102 → m.v 105 ≤ m.v 112 → False := by
  intro n4774 n6159 n1981 n2211 n2302 n2072 n2980 p6158
  have n1908 : ¬ m.v 22 ≤ m.v 112 := (fun tmp => c280649 m tmp)
  have p375 : m.v 24 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305136 m tmp)
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  have p62 : m.v 24 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305156 m tmp)
  have p4577 : m.v 24 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305157 m tmp)
  have p2967 : m.v 105 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305188 m tmp)
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  have n129 : ¬ m.q 114 = 1 := (fun tmp => c305139 m tmp)
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  have n2184 : ¬ m.v 21 ≤ m.v 103 := (fun tmp => c280068 m tmp)
  have p1115 : m.v 114 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p913 p6158 tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c2391 m tmp p1115)
  have n918 : ¬ m.v 102 ≤ m.v 105 := (fun tmp => c285032 m tmp p6158)
  have n906 : ¬ m.q 924 = 1 := (fun tmp => c1941 m tmp n918)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c305114 m tmp n906)
  have n914 : ¬ m.v 105 ≤ m.v 114 := (fun tmp => c1932 m p905 tmp)
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => neg_trans p6158 tmp n914)
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c2393 m tmp n1116)
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c2361 m n584 tmp n1103)
  have p3626 : m.v 112 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305317 m tmp n2211 n2302 p6158)
  have p2485 : m.v 125 ≤ m.v 62 := Classical.byContradiction (fun tmp => c305320 m tmp p3626 p1102)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c286325 m p6158 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2067 m tmp p973)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c884 m tmp n425)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c398 m p191 tmp)
  have n2278 : ¬ m.v 31 ≤ m.v 123 := (fun tmp => neg_trans p593 tmp n196)
  have n2286 : ¬ m.v 31 = m.v 123 := (fun tmp => neg_eq_left tmp n2278)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n2188 : ¬ m.v 33 ≤ m.v 123 := (fun tmp => neg_trans p591 tmp n196)
  have n2195 : ¬ m.v 33 = m.v 123 := (fun tmp => neg_eq_left tmp n2188)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have n5220 : ¬ m.v 13 ≤ m.v 33 := (fun tmp => c281795 m tmp n596)
  have n5219 : ¬ m.v 13 = m.v 33 := (fun tmp => neg_eq_left tmp n5220)
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c1240 m p582 tmp)
  have n2263 : ¬ m.v 13 ≤ m.v 285 := (fun tmp => c281817 m tmp n590)
  have n2271 : ¬ m.v 13 = m.v 285 := (fun tmp => neg_eq_left tmp n2263)
  have p2461 : m.v 105 ≤ m.v 22 := Classical.byContradiction (fun tmp => c286323 m p6158 tmp)
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c285552 m tmp p6158)
  have n962 : ¬ m.q 933 = 1 := (fun tmp => c2069 m tmp n974)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2037 m n425 tmp n962)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n2048 : ¬ m.v 22 ≤ m.v 123 := (fun tmp => neg_trans p2461 tmp n970)
  have n2056 : ¬ m.v 22 = m.v 123 := (fun tmp => neg_eq_left tmp n2048)
  have n1958 : ¬ m.v 24 ≤ m.v 123 := (fun tmp => neg_trans p54 tmp n970)
  have n1965 : ¬ m.v 24 = m.v 123 := (fun tmp => neg_eq_left tmp n1958)
  have n3595 : ¬ m.v 12 ≤ m.v 123 := (fun tmp => neg_trans p2967 tmp n970)
  have n3594 : ¬ m.v 12 = m.v 123 := (fun tmp => neg_eq_left tmp n3595)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c883 m tmp n425)
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c912 m p423 tmp)
  have n4760 : ¬ m.v 13 ≤ m.v 24 := (fun tmp => c280456 m tmp n438)
  have n4759 : ¬ m.v 13 = m.v 24 := (fun tmp => neg_eq_left tmp n4760)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n5205 : ¬ m.v 12 ≤ m.v 42 := (fun tmp => neg_trans p4577 tmp n434)
  have n5204 : ¬ m.v 12 = m.v 42 := (fun tmp => neg_eq_left tmp n5205)
  have n4745 : ¬ m.v 11 ≤ m.v 42 := (fun tmp => neg_trans p62 tmp n434)
  have n4744 : ¬ m.v 11 = m.v 42 := (fun tmp => neg_eq_left tmp n4745)
  have n432 : ¬ m.v 22 ≤ m.v 204 := (fun tmp => c900 m p423 tmp)
  have n2033 : ¬ m.v 13 ≤ m.v 204 := (fun tmp => c280478 m tmp n432)
  have n2041 : ¬ m.v 13 = m.v 204 := (fun tmp => neg_eq_left tmp n2033)
  have n430 : ¬ m.v 24 ≤ m.v 204 := (fun tmp => c896 m p423 tmp)
  have n1943 : ¬ m.v 15 ≤ m.v 204 := (fun tmp => neg_trans p60 tmp n430)
  have n1950 : ¬ m.v 15 = m.v 204 := (fun tmp => neg_eq_left tmp n1943)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c390 m p191 tmp)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c305111 m p6158 tmp)
  have p2864 : m.v 285 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n2863 tmp)
  have p2448 : m.v 285 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p2864 p4577 tmp)
  have n2444 : ¬ m.v 11 = m.v 204 := (fun tmp => c5852 m tmp p2448)
  have p3138 : m.v 285 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p2864 p375 tmp)
  have n3134 : ¬ m.v 11 = m.v 123 := (fun tmp => c7952 m tmp p3138)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have n2462 : ¬ m.v 31 ≤ m.v 114 := (fun tmp => c281978 m tmp p1115)
  have n2470 : ¬ m.v 31 = m.v 114 := (fun tmp => neg_eq_left tmp n2462)
  have n2173 : ¬ m.v 15 ≤ m.v 285 := (fun tmp => neg_trans p60 tmp n2863)
  have n2180 : ¬ m.v 15 = m.v 285 := (fun tmp => neg_eq_left tmp n2173)
  have n2447 : ¬ m.v 12 ≤ m.v 285 := (fun tmp => neg_trans p4577 tmp n2863)
  have n2455 : ¬ m.v 12 = m.v 285 := (fun tmp => neg_eq_left tmp n2447)
  have n3150 : ¬ m.v 13 ≤ m.v 105 := (fun tmp => c278864 m tmp p6158)
  have n3610 : ¬ m.v 13 ≤ m.v 114 := (fun tmp => neg_trans tmp p913 n3150)
  have n3609 : ¬ m.v 13 = m.v 114 := (fun tmp => neg_eq_left tmp n3610)
  have n2460 : ¬ m.v 22 ≤ m.v 105 := (fun tmp => neg_trans tmp p6158 n1908)
  have n2459 : ¬ m.v 22 = m.v 105 := (fun tmp => neg_eq_left tmp n2460)
  have n3149 : ¬ m.v 13 = m.v 105 := (fun tmp => neg_eq_left tmp n3150)
  have n3625 : ¬ m.v 15 ≤ m.v 112 := (fun tmp => c305318 m tmp n4774 n1981 n2072 p6158)
  have n3624 : ¬ m.v 15 = m.v 112 := (fun tmp => neg_eq_left tmp n3625)
  have n5234 : ¬ m.v 15 = m.v 31 := (fun tmp => c305321 m tmp n4774 p2485 n1981 n2072 n2980 p6158)
  have p2486 : m.v 33 = m.v 112 := Classical.byContradiction (fun tmp => c277337 m n129 n192 n583 n1103 n2180 n2195 n2211 n2271 n2286 n2302 n2455 n2470 tmp n3594 n3609 n3624 n5204 n5219 n5234)
  have p2479 : m.v 112 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_eq_right p2486 tmp)
  have p2477 : m.outer 123 := Classical.byContradiction (fun tmp => c5949 m p2486 tmp p2485)
  have n2474 : ¬ m.v 24 = m.v 103 := (fun tmp => c5980 m tmp p2486)
  have n1928 : ¬ m.v 33 ≤ m.v 105 := (fun tmp => neg_trans p2479 tmp n6159)
  have n2476 : ¬ m.v 103 ≤ m.v 24 := (fun tmp => c5942 m p2486 p2477 tmp)
  have p3164 : m.v 15 = m.v 103 := Classical.byContradiction (fun tmp => c277330 m n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 tmp n4744 n4759 n4774)
  have n1935 : ¬ m.v 33 = m.v 105 := (fun tmp => neg_eq_left tmp n1928)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c285517 m tmp n2476)
  have p3165 : m.v 15 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_eq_left p3164 tmp)
  have p4590 : m.v 15 = m.v 21 := Classical.byContradiction (fun tmp => c305086 m n2292 tmp n1935 n2980 n584)
  have n4592 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => neg_trans tmp p3165 n2184)
  exact neg_eq_right p4590 n4592

theorem c305323 (m : Model) : ¬ m.v 287 ≤ m.v 143 → m.q 1014 < 1 → False := by
  intro n5245 p1102
  have p1307 : m.v 125 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304806 m tmp)
  have p5244 : m.v 143 ≤ m.v 287 := Classical.byContradiction (fun tmp => neg_total tmp n5245)
  have n1135 : ¬ m.v 287 ≤ m.v 125 := (fun tmp => neg_trans tmp p1307 n5245)
  have p1136 : m.v 125 ≤ m.v 287 := Classical.byContradiction (fun tmp => neg_trans p1307 p5244 tmp)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2440 m tmp n1135)
  have n1132 : ¬ m.q 1016 < 1 := (fun tmp => c2438 m tmp p1136)
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c305192 m tmp n1133 p1102)
  exact c2429 m n614 n1132 n1133

theorem c305324 (m : Model) : ¬ m.q 1025 < 1 → ¬ 1 < m.q 1025 → False := by
  intro n1177 n661
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c305074 m tmp)
  exact c2531 m n661 n1177 n1178

theorem c305325 (m : Model) : ¬ m.q 1742 < 1 → ¬ m.q 1742 = 1 → False := by
  intro n1387 n1388
  have n1089 : ¬ 1 < m.q 1742 := (fun tmp => c4168 m tmp)
  exact c2989 m n1089 n1387 n1388

theorem c305326 (m : Model) : ¬ 1 < m.q 1743 → ¬ m.q 1743 < 1 → False := by
  intro n1104 n1401
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  exact c3019 m n1104 n1401 n1402

theorem c305358 (m : Model) : ¬ m.v 31 = m.v 102 → ¬ m.v 13 = m.v 21 → ¬ m.v 31 = m.v 103 → ¬ m.v 13 = m.v 102 → ¬ m.v 22 = m.v 102 → False := by
  intro n1968 n4498 n1922 n2888 n2198
  have n1892 : ¬ m.v 13 = m.v 193 := (fun tmp => c278981 m tmp)
  have n1938 : ¬ m.v 12 = m.v 193 := (fun tmp => c278461 m tmp)
  have n1953 : ¬ m.v 21 = m.v 112 := (fun tmp => c280101 m tmp)
  have n1907 : ¬ m.v 22 = m.v 112 := (fun tmp => c280650 m tmp)
  have n2168 : ¬ m.v 11 = m.v 193 := (fun tmp => c277934 m tmp)
  have n2183 : ¬ m.v 21 = m.v 103 := (fun tmp => c280069 m tmp)
  have n2858 : ¬ m.v 11 = m.v 112 := (fun tmp => c277790 m tmp)
  have n2873 : ¬ m.v 12 = m.v 103 := (fun tmp => c278300 m tmp)
  have n4468 : ¬ m.v 11 = m.v 31 := (fun tmp => c277639 m tmp)
  have n4483 : ¬ m.v 12 = m.v 22 := (fun tmp => c278158 m tmp)
  exact c277324 m n1892 n1907 n1922 n1938 n1953 n1968 n2168 n2183 n2198 n2858 n2873 n2888 n4468 n4483 n4498

theorem c305359 (m : Model) : ¬ m.v 14 = m.v 21 → ¬ m.v 23 = m.v 102 → ¬ m.v 14 = m.v 102 → ¬ m.v 32 = m.v 104 → ¬ m.v 32 = m.v 102 → False := by
  intro n4544 n2244 n2934 n1934 n2014
  have n1903 : ¬ m.v 14 = m.v 194 := (fun tmp => c279427 m tmp)
  have n1984 : ¬ m.v 12 = m.v 194 := (fun tmp => c278465 m tmp)
  have n1999 : ¬ m.v 21 = m.v 113 := (fun tmp => c280108 m tmp)
  have n1918 : ¬ m.v 23 = m.v 113 := (fun tmp => c281192 m tmp)
  have n2214 : ¬ m.v 11 = m.v 194 := (fun tmp => c277939 m tmp)
  have n2229 : ¬ m.v 21 = m.v 104 := (fun tmp => c280075 m tmp)
  have n2904 : ¬ m.v 11 = m.v 113 := (fun tmp => c277793 m tmp)
  have n2919 : ¬ m.v 12 = m.v 104 := (fun tmp => c278304 m tmp)
  have n4514 : ¬ m.v 11 = m.v 32 := (fun tmp => c277642 m tmp)
  have n4529 : ¬ m.v 12 = m.v 23 := (fun tmp => c278162 m tmp)
  exact c277325 m n1903 n1918 n1934 n1984 n1999 n2014 n2214 n2229 n2244 n2904 n2919 n2934 n4514 n4529 n4544

theorem c305362 (m : Model) : ¬ m.v 24 = m.v 103 → ¬ m.v 15 = m.v 103 → ¬ m.q 933 = 1 → ¬ m.q 123 = 1 → ¬ m.q 204 = 1 → ¬ m.v 15 = m.v 204 → ¬ m.v 13 = m.v 204 → ¬ m.v 22 = m.v 123 → ¬ m.v 24 = m.v 123 → ¬ m.v 11 = m.v 204 → ¬ m.v 22 = m.v 105 → ¬ m.v 42 = m.v 105 → ¬ m.v 11 = m.v 123 → ¬ m.v 13 = m.v 105 → ¬ m.v 15 = m.v 22 → ¬ m.v 11 = m.v 42 → ¬ m.v 13 = m.v 24 → ¬ m.v 42 = m.v 103 → False := by
  intro n2474 n3164 n962 n192 n424 n1950 n2041 n2056 n1965 n2444 n2459 n1981 n3134 n3149 n4774 n4744 n4759 n2072
  have n51 : ¬ m.q 105 = 1 := (fun tmp => c305158 m tmp)
  exact c277330 m n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 n3164 n4744 n4759 n4774

theorem c305367 (m : Model) : ¬ m.v 15 = m.v 31 → ¬ m.v 33 = m.v 112 → ¬ m.q 123 = 1 → ¬ m.v 42 = m.v 112 → ¬ m.v 15 = m.v 112 → ¬ m.v 15 = m.v 285 → ¬ m.v 42 = m.v 114 → ¬ m.q 285 = 1 → ¬ m.v 33 = m.v 123 → ¬ m.v 12 = m.v 285 → ¬ m.v 13 = m.v 285 → ¬ m.v 31 = m.v 123 → ¬ m.v 12 = m.v 123 → ¬ m.v 13 = m.v 114 → ¬ m.v 31 = m.v 114 → ¬ m.v 12 = m.v 42 → ¬ m.v 13 = m.v 33 → ¬ m.q 1014 = 1 → False := by
  intro n5234 n2486 n192 n2302 n3624 n2180 n2211 n583 n2195 n2455 n2271 n2286 n3594 n3609 n2470 n5204 n5219 n1103
  have n129 : ¬ m.q 114 = 1 := (fun tmp => c305139 m tmp)
  exact c277337 m n129 n192 n583 n1103 n2180 n2195 n2211 n2271 n2286 n2302 n2455 n2470 n2486 n3594 n3609 n3624 n5204 n5219 n5234

theorem c305369 (m : Model) : ¬ m.v 14 = m.v 296 → ¬ m.v 12 = m.v 296 → ¬ m.q 116 = 1 → ¬ m.v 17 = m.v 296 → ¬ m.q 296 = 1 → ¬ m.q 134 = 1 → ¬ m.v 53 = m.v 116 → ¬ m.v 53 = m.v 113 → ¬ m.v 32 = m.v 134 → ¬ m.v 35 = m.v 113 → ¬ m.v 35 = m.v 134 → ¬ m.v 32 = m.v 116 → ¬ m.v 12 = m.v 134 → ¬ m.v 14 = m.v 116 → ¬ m.v 17 = m.v 32 → ¬ m.v 12 = m.v 53 → ¬ m.v 14 = m.v 35 → ¬ m.v 17 = m.v 113 → False := by
  intro n2364 n2685 n161 n2228 n660 n271 n2259 n2395 n2379 n2716 n2243 n2700 n3824 n3839 n5464 n5434 n5449 n3854
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c305074 m tmp)
  exact c277342 m n161 n271 n660 n1178 n2228 n2243 n2259 n2364 n2379 n2395 n2685 n2700 n2716 n3824 n3839 n3854 n5434 n5449 n5464

theorem c305378 (m : Model) : ¬ m.v 23 = m.v 31 → ¬ m.v 41 = m.v 193 → ¬ m.v 32 = m.v 193 → ¬ m.v 41 = m.v 194 → ¬ m.v 23 = m.v 193 → ¬ m.q 1742 = 1 → False := by
  intro n6108 n2946 n3130 n2900 n3590 n1388
  have n2869 : ¬ m.v 23 = m.v 284 := (fun tmp => c281291 m tmp)
  have n2884 : ¬ m.v 32 = m.v 203 := (fun tmp => c282598 m tmp)
  have n2915 : ¬ m.v 22 = m.v 284 := (fun tmp => c280792 m tmp)
  have n2930 : ¬ m.v 31 = m.v 203 := (fun tmp => c282043 m tmp)
  have n3099 : ¬ m.v 21 = m.v 284 := (fun tmp => c280270 m tmp)
  have n3114 : ¬ m.v 31 = m.v 194 := (fun tmp => c282019 m tmp)
  have n3559 : ¬ m.v 21 = m.v 203 := (fun tmp => c280173 m tmp)
  have n3574 : ¬ m.v 22 = m.v 194 := (fun tmp => c280685 m tmp)
  have n6078 : ¬ m.v 21 = m.v 41 := (fun tmp => c280014 m tmp)
  have n6093 : ¬ m.v 22 = m.v 32 := (fun tmp => c280561 m tmp)
  exact c277346 m n1388 n2869 n2884 n2900 n2915 n2930 n2946 n3099 n3114 n3130 n3559 n3574 n3590 n6078 n6093 n6108

theorem c305379 (m : Model) : ¬ m.v 42 = m.v 195 → ¬ m.v 42 = m.v 193 → ¬ m.v 24 = m.v 31 → ¬ m.q 285 = 1 → ¬ m.v 33 = m.v 193 → ¬ m.q 204 = 1 → ¬ m.v 22 = m.v 285 → ¬ m.v 31 = m.v 204 → ¬ m.v 24 = m.v 285 → ¬ m.v 21 = m.v 285 → ¬ m.v 33 = m.v 204 → ¬ m.v 31 = m.v 195 → ¬ m.v 22 = m.v 195 → ¬ m.v 21 = m.v 204 → ¬ m.v 21 = m.v 42 → ¬ m.v 22 = m.v 33 → ¬ m.v 24 = m.v 193 → False := by
  intro n2901 n2992 n6154 n583 n3176 n424 n2961 n2976 n2870 n3145 n2885 n3160 n3620 n3605 n6124 n6139 n3636
  have n363 : ¬ m.q 195 = 1 := (fun tmp => c305212 m tmp)
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  exact c277347 m n363 n424 n583 n1402 n2870 n2885 n2901 n2961 n2976 n2992 n3145 n3160 n3176 n3605 n3620 n3636 n6124 n6139 n6154

theorem c305383 (m : Model) : ¬ m.v 51 = m.v 204 → ¬ m.q 1833 = 1 → ¬ m.q 204 = 1 → ¬ m.v 22 = m.v 51 → ¬ m.v 42 = m.v 213 → ¬ m.v 22 = m.v 375 → ¬ m.v 41 = m.v 204 → ¬ m.v 42 = m.v 203 → ¬ m.v 41 = m.v 213 → ¬ m.v 51 = m.v 203 → ¬ m.q 213 = 1 → ¬ m.v 24 = m.v 375 → ¬ m.v 22 = m.v 213 → ¬ m.v 23 = m.v 204 → ¬ m.q 375 = 1 → ¬ m.v 23 = m.v 375 → ¬ m.v 23 = m.v 42 → False := by
  intro n3131 n1528 n424 n6538 n3115 n3284 n3299 n3315 n3161 n3177 n472 n3100 n4019 n4034 n724 n3146 n6553
  have n4050 : ¬ m.v 24 = m.v 203 := (fun tmp => c305286 m tmp)
  exact c305081 m n3315 n3161 n424 n3177 n3131 n724 n1528 n472 n3299 n3100 n3146 n3284 n3115 n4019 n4034 n4050 n6538 n6553

theorem c305394 (m : Model) : ¬ m.v 113 = m.v 193 → ¬ m.v 104 = m.v 112 → ¬ m.v 122 = m.v 194 → ¬ m.q 1742 = 1 → ¬ m.v 122 = m.v 193 → ¬ m.v 104 = m.v 193 → False := by
  intro n4740 n6120 n4510 n1388 n4556 n5200
  have n4479 : ¬ m.v 104 = m.v 284 := (fun tmp => c286217 m tmp)
  have n4494 : ¬ m.v 113 = m.v 203 := (fun tmp => c287629 m tmp)
  have n4525 : ¬ m.v 103 = m.v 284 := (fun tmp => c285710 m tmp)
  have n4540 : ¬ m.v 112 = m.v 203 := (fun tmp => c287027 m tmp)
  have n4709 : ¬ m.v 102 = m.v 284 := (fun tmp => c285219 m tmp)
  have n4724 : ¬ m.v 112 = m.v 194 := (fun tmp => c287007 m tmp)
  have n5169 : ¬ m.v 102 = m.v 203 := (fun tmp => c285151 m tmp)
  have n5184 : ¬ m.v 103 = m.v 194 := (fun tmp => c285636 m tmp)
  have n6089 : ¬ m.v 102 = m.v 122 := (fun tmp => c285073 m tmp)
  have n6104 : ¬ m.v 103 = m.v 113 := (fun tmp => c285570 m tmp)
  exact c277371 m n1388 n4479 n4494 n4510 n4525 n4540 n4556 n4709 n4724 n4740 n5169 n5184 n5200 n6089 n6104 n6120

theorem c305395 (m : Model) : ¬ m.v 105 = m.v 193 → ¬ m.v 114 = m.v 193 → ¬ m.v 103 = m.v 285 → ¬ m.v 105 = m.v 112 → ¬ m.q 924 = 1 → ¬ m.v 114 = m.v 204 → ¬ m.q 933 = 1 → ¬ m.v 123 = m.v 193 → ¬ m.v 112 = m.v 204 → ¬ m.q 1014 = 1 → ¬ m.v 102 = m.v 285 → ¬ m.v 112 = m.v 195 → ¬ m.v 123 = m.v 195 → ¬ m.v 102 = m.v 204 → ¬ m.v 103 = m.v 195 → ¬ m.v 105 = m.v 285 → ¬ m.v 102 = m.v 123 → ¬ m.v 103 = m.v 114 → False := by
  intro n5246 n4786 n4571 n6166 n906 n4495 n962 n4602 n4586 n1103 n4755 n4770 n4511 n5215 n5230 n4480 n6135 n6150
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  exact c277372 m n906 n962 n1103 n1402 n4480 n4495 n4511 n4571 n4586 n4602 n4755 n4770 n4786 n5215 n5230 n5246 n6135 n6150 n6166

theorem c305407 (m : Model) : ¬ m.v 123 = m.v 294 → ¬ m.v 122 = m.v 285 → ¬ m.q 1104 = 1 → ¬ m.q 1014 = 1 → ¬ m.q 1023 = 1 → ¬ m.v 114 = m.v 122 → ¬ m.v 113 = m.v 285 → ¬ m.v 114 = m.v 375 → ¬ m.v 132 = m.v 284 → ¬ m.v 113 = m.v 375 → ¬ m.v 122 = m.v 294 → ¬ m.v 112 = m.v 132 → ¬ m.v 132 = m.v 285 → ¬ m.v 112 = m.v 375 → ¬ m.v 112 = m.v 294 → ¬ m.v 114 = m.v 284 → ¬ m.v 113 = m.v 123 → ¬ m.v 123 = m.v 284 → False := by
  intro n5185 n5369 n1238 n1103 n1148 n7040 n5645 n5170 n5247 n5216 n5231 n7009 n5201 n5354 n5630 n5661 n7024 n5385
  have n1678 : ¬ m.q 2562 = 1 := (fun tmp => c305266 m tmp)
  exact c277381 m n1103 n1148 n1238 n1678 n5170 n5185 n5201 n5216 n5231 n5247 n5354 n5369 n5385 n5630 n5645 n5661 n7009 n7024 n7040

theorem c305408 (m : Model) : ¬ m.v 122 = m.v 287 → ¬ m.v 125 = m.v 296 → ¬ m.q 1106 = 1 → ¬ m.v 116 = m.v 284 → ¬ m.v 116 = m.v 122 → ¬ m.v 113 = m.v 377 → ¬ m.v 122 = m.v 296 → ¬ m.v 134 = m.v 284 → ¬ m.v 134 = m.v 287 → ¬ m.v 112 = m.v 377 → ¬ m.v 125 = m.v 284 → ¬ m.v 112 = m.v 296 → ¬ m.v 116 = m.v 377 → ¬ m.q 1016 = 1 → ¬ m.v 113 = m.v 287 → ¬ m.v 113 = m.v 125 → ¬ m.v 112 = m.v 134 → False := by
  intro n5461 n5187 n1268 n5753 n7132 n5308 n5323 n5339 n5203 n5446 n5477 n5722 n5172 n1133 n5737 n7116 n7101
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c305074 m tmp)
  exact c277383 m n1133 n1178 n1268 n5172 n5187 n5203 n5308 n5323 n5339 n5446 n5461 n5477 n5722 n5737 n5753 n7101 n7116 n7132

theorem c305411 (m : Model) : ¬ m.v 116 = m.v 294 → ¬ m.v 114 = m.v 134 → ¬ m.v 113 = m.v 305 → ¬ m.q 1034 = 1 → ¬ m.v 116 = m.v 132 → ¬ m.v 116 = m.v 467 → ¬ m.v 114 = m.v 467 → ¬ m.v 132 = m.v 305 → ¬ m.v 134 = m.v 305 → ¬ m.q 1023 = 1 → ¬ m.v 143 = m.v 296 → ¬ m.v 134 = m.v 294 → ¬ m.v 143 = m.v 294 → ¬ m.v 113 = m.v 467 → ¬ m.v 113 = m.v 143 → ¬ m.v 132 = m.v 296 → ¬ m.v 114 = m.v 296 → False := by
  intro n5983 n7346 n5952 n1208 n7362 n5356 n5447 n5462 n5371 n1148 n5387 n5570 n5478 n5539 n7331 n5554 n5967
  have n1343 : ¬ m.q 1196 = 1 := (fun tmp => c304778 m tmp)
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c305074 m tmp)
  exact c277388 m n1148 n1178 n1208 n1343 n5356 n5371 n5387 n5447 n5462 n5478 n5539 n5554 n5570 n5952 n5967 n5983 n7331 n7346 n7362

theorem c305412 (m : Model) : ¬ m.v 134 = m.v 295 → ¬ m.v 152 = m.v 295 → ¬ m.v 133 = m.v 296 → ¬ m.v 116 = m.v 476 → ¬ m.q 1043 = 1 → ¬ m.v 113 = m.v 476 → ¬ m.v 115 = m.v 476 → ¬ m.v 133 = m.v 314 → ¬ m.v 134 = m.v 314 → ¬ m.q 1024 = 1 → ¬ m.v 115 = m.v 296 → ¬ m.v 115 = m.v 134 → ¬ m.v 116 = m.v 133 → ¬ m.v 116 = m.v 295 → ¬ m.v 152 = m.v 296 → ¬ m.v 113 = m.v 314 → ¬ m.v 113 = m.v 152 → False := by
  intro n5616 n5479 n5600 n5402 n1223 n5585 n5448 n5463 n5417 n1163 n6013 n7392 n7408 n6029 n5433 n5998 n7377
  have n1358 : ¬ m.q 1205 = 1 := (fun tmp => c304810 m tmp)
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c305074 m tmp)
  exact c277389 m n1163 n1178 n1223 n1358 n5402 n5417 n5433 n5448 n5463 n5479 n5585 n5600 n5616 n5998 n6013 n6029 n7377 n7392 n7408

theorem c305414 (m : Model) : ¬ m.v 134 = m.v 375 → ¬ m.v 122 = m.v 143 → ¬ m.v 122 = m.v 386 → ¬ m.v 123 = m.v 377 → ¬ m.v 132 = m.v 377 → ¬ m.q 1104 = 1 → ¬ m.v 143 = m.v 377 → ¬ m.v 125 = m.v 375 → ¬ m.v 143 = m.v 375 → ¬ m.v 125 = m.v 132 → ¬ m.q 1106 = 1 → ¬ m.v 123 = m.v 134 → ¬ m.v 122 = m.v 467 → False := by
  intro n5846 n7515 n5953 n5968 n5830 n1238 n5663 n5984 n5754 n7546 n1268 n7530 n5815
  have n1343 : ¬ m.q 1196 = 1 := (fun tmp => c304778 m tmp)
  have n5632 : ¬ m.v 125 = m.v 467 := (fun tmp => c304851 m tmp)
  have n5647 : ¬ m.v 134 = m.v 386 := (fun tmp => c304894 m tmp)
  have n1298 : ¬ m.q 1115 = 1 := (fun tmp => c304768 m tmp)
  have n5723 : ¬ m.v 123 = m.v 467 := (fun tmp => c304858 m tmp)
  have n5738 : ¬ m.v 132 = m.v 386 := (fun tmp => c304893 m tmp)
  exact c277392 m n1238 n1268 n1298 n1343 n5632 n5647 n5663 n5723 n5738 n5754 n5815 n5830 n5846 n5953 n5968 n5984 n7515 n7530 n7546

theorem c305415 (m : Model) : ¬ m.v 134 = m.v 376 → ¬ m.v 152 = m.v 376 → ¬ m.q 1105 = 1 → ¬ m.v 152 = m.v 377 → ¬ m.q 1106 = 1 → ¬ m.v 133 = m.v 377 → ¬ m.v 122 = m.v 476 → ¬ m.v 122 = m.v 395 → ¬ m.v 124 = m.v 377 → ¬ m.v 125 = m.v 376 → ¬ m.v 122 = m.v 152 → ¬ m.v 124 = m.v 134 → ¬ m.v 125 = m.v 133 → False := by
  intro n5892 n5755 n1253 n5709 n1268 n5876 n5861 n5999 n6014 n6030 n7561 n7576 n7592
  have n1313 : ¬ m.q 1124 = 1 := (fun tmp => c304787 m tmp)
  have n5678 : ¬ m.v 125 = m.v 476 := (fun tmp => c304852 m tmp)
  have n1358 : ¬ m.q 1205 = 1 := (fun tmp => c304810 m tmp)
  have n5724 : ¬ m.v 124 = m.v 476 := (fun tmp => c304888 m tmp)
  have n5739 : ¬ m.v 133 = m.v 395 := (fun tmp => c304898 m tmp)
  have n5693 : ¬ m.v 134 = m.v 395 := (fun tmp => c304907 m tmp)
  exact c277393 m n1253 n1268 n1313 n1358 n5678 n5693 n5709 n5724 n5739 n5755 n5861 n5876 n5892 n5999 n6014 n6030 n7561 n7576 n7592

theorem c305417 (m : Model) : ¬ m.v 134 = m.v 466 → ¬ m.v 134 = m.v 142 → ¬ m.q 1195 = 1 → ¬ m.v 152 = m.v 467 → ¬ m.v 152 = m.v 466 → ¬ m.v 143 = m.v 466 → False := by
  intro n6077 n7684 n1328 n5939 n5985 n6031
  have n1343 : ¬ m.q 1196 = 1 := (fun tmp => c304778 m tmp)
  have n1373 : ¬ m.q 1286 = 1 := (fun tmp => c304845 m tmp)
  have n1358 : ¬ m.q 1205 = 1 := (fun tmp => c304810 m tmp)
  have n5923 : ¬ m.v 143 = m.v 476 := (fun tmp => c304844 m tmp)
  have n5908 : ¬ m.v 134 = m.v 557 := (fun tmp => c304875 m tmp)
  have n5954 : ¬ m.v 133 = m.v 557 := (fun tmp => c304899 m tmp)
  have n5969 : ¬ m.v 142 = m.v 476 := (fun tmp => c304963 m tmp)
  have n6000 : ¬ m.v 132 = m.v 557 := (fun tmp => c304879 m tmp)
  have n6015 : ¬ m.v 142 = m.v 467 := (fun tmp => c304961 m tmp)
  have n6046 : ¬ m.v 132 = m.v 476 := (fun tmp => c304878 m tmp)
  have n6061 : ¬ m.v 133 = m.v 467 := (fun tmp => c304873 m tmp)
  have n7653 : ¬ m.v 132 = m.v 152 := (fun tmp => c304908 m tmp)
  have n7668 : ¬ m.v 133 = m.v 143 := (fun tmp => c304947 m tmp)
  exact c277395 m n1328 n1343 n1358 n1373 n5908 n5923 n5939 n5954 n5969 n5985 n6000 n6015 n6031 n6046 n6061 n6077 n7653 n7668 n7684

theorem c305420 (m : Model) : ¬ m.v 203 = m.v 287 → ¬ m.v 194 = m.v 206 → ¬ m.q 1754 = 1 → ¬ m.q 1745 = 1 → ¬ m.v 197 = m.v 377 → ¬ m.v 206 = m.v 296 → ¬ m.v 194 = m.v 377 → ¬ m.v 203 = m.v 296 → ¬ m.v 215 = m.v 284 → ¬ m.v 215 = m.v 287 → ¬ m.v 193 = m.v 215 → ¬ m.v 206 = m.v 284 → ¬ m.v 193 = m.v 377 → ¬ m.v 194 = m.v 287 → ¬ m.q 1742 = 1 → ¬ m.v 193 = m.v 296 → ¬ m.v 197 = m.v 203 → ¬ m.v 197 = m.v 284 → False := by
  intro n6381 n7117 n1472 n1430 n6092 n6107 n6228 n6243 n6259 n6123 n7102 n6397 n6366 n6657 n1388 n6642 n7133 n6673
  have n1558 : ¬ m.q 1835 = 1 := (fun tmp => c304514 m tmp)
  exact c277397 m n1388 n1430 n1472 n1558 n6092 n6107 n6123 n6228 n6243 n6259 n6366 n6381 n6397 n6642 n6657 n6673 n7102 n7117 n7133

theorem c305422 (m : Model) : ¬ m.v 204 = m.v 287 → ¬ m.v 195 = m.v 287 → ¬ m.v 206 = m.v 285 → ¬ m.q 1763 = 1 → ¬ m.v 206 = m.v 305 → ¬ m.v 197 = m.v 386 → ¬ m.v 195 = m.v 386 → ¬ m.v 204 = m.v 305 → ¬ m.v 224 = m.v 285 → ¬ m.v 197 = m.v 285 → ¬ m.v 224 = m.v 287 → ¬ m.v 193 = m.v 224 → ¬ m.q 1745 = 1 → ¬ m.v 193 = m.v 386 → ¬ m.v 193 = m.v 305 → ¬ m.v 195 = m.v 206 → ¬ m.v 197 = m.v 204 → False := by
  intro n6473 n6749 n6489 n1500 n6153 n6138 n6229 n6244 n6260 n6765 n6169 n7194 n1430 n6458 n6734 n7209 n7225
  have n1588 : ¬ m.q 1844 = 1 := (fun tmp => c304555 m tmp)
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  exact c277399 m n1402 n1430 n1500 n1588 n6138 n6153 n6169 n6229 n6244 n6260 n6458 n6473 n6489 n6734 n6749 n6765 n7194 n7209 n7225

theorem c305434 (m : Model) : ¬ m.v 296 = m.v 375 → ¬ m.v 287 = m.v 375 → ¬ m.v 287 = m.v 294 → ¬ m.v 305 = m.v 377 → ¬ m.v 305 = m.v 375 → False := by
  intro n7226 n7364 n7548 n7043 n7134
  have n7012 : ¬ m.v 287 = m.v 467 := (fun tmp => c294705 m tmp)
  have n7027 : ¬ m.v 296 = m.v 386 := (fun tmp => c296553 m tmp)
  have n7103 : ¬ m.v 285 = m.v 467 := (fun tmp => c295616 m tmp)
  have n7118 : ¬ m.v 294 = m.v 386 := (fun tmp => c297338 m tmp)
  have n7195 : ¬ m.v 284 = m.v 467 := (fun tmp => c295614 m tmp)
  have n7210 : ¬ m.v 294 = m.v 377 := (fun tmp => c296701 m tmp)
  have n7333 : ¬ m.v 284 = m.v 386 := (fun tmp => c295000 m tmp)
  have n7348 : ¬ m.v 285 = m.v 377 := (fun tmp => c294928 m tmp)
  have n7517 : ¬ m.v 284 = m.v 305 := (fun tmp => c294813 m tmp)
  have n7532 : ¬ m.v 285 = m.v 296 := (fun tmp => c294739 m tmp)
  have n1678 : ¬ m.q 2562 = 1 := (fun tmp => c305266 m tmp)
  exact c277411 m n1678 n7012 n7027 n7043 n7103 n7118 n7134 n7195 n7210 n7226 n7333 n7348 n7364 n7517 n7532 n7548

theorem c305435 (m : Model) : ¬ m.v 296 = m.v 376 → ¬ m.v 314 = m.v 377 → ¬ m.v 287 = m.v 295 → ¬ m.v 314 = m.v 376 → ¬ m.v 287 = m.v 376 → False := by
  intro n7272 n7089 n7594 n7135 n7410
  have n7058 : ¬ m.v 287 = m.v 476 := (fun tmp => c294064 m tmp)
  have n7104 : ¬ m.v 286 = m.v 476 := (fun tmp => c294099 m tmp)
  have n7073 : ¬ m.v 296 = m.v 395 := (fun tmp => c295932 m tmp)
  have n7119 : ¬ m.v 295 = m.v 395 := (fun tmp => c295973 m tmp)
  have n7241 : ¬ m.v 284 = m.v 476 := (fun tmp => c295108 m tmp)
  have n7256 : ¬ m.v 295 = m.v 377 := (fun tmp => c297305 m tmp)
  have n7379 : ¬ m.v 284 = m.v 395 := (fun tmp => c295039 m tmp)
  have n7394 : ¬ m.v 286 = m.v 377 := (fun tmp => c295499 m tmp)
  have n7563 : ¬ m.v 284 = m.v 314 := (fun tmp => c294852 m tmp)
  have n7578 : ¬ m.v 286 = m.v 296 := (fun tmp => c295366 m tmp)
  exact c277412 m n7058 n7073 n7089 n7104 n7119 n7135 n7241 n7256 n7272 n7379 n7394 n7410 n7563 n7578 n7594

theorem c305436 (m : Model) : ¬ m.v 305 = m.v 385 → ¬ m.v 287 = m.v 385 → ¬ m.v 314 = m.v 385 → ¬ m.v 314 = m.v 386 → ¬ m.v 287 = m.v 304 → False := by
  intro n7273 n7456 n7227 n7181 n7640
  have n7150 : ¬ m.v 287 = m.v 557 := (fun tmp => c293533 m tmp)
  have n7196 : ¬ m.v 286 = m.v 557 := (fun tmp => c293564 m tmp)
  have n7165 : ¬ m.v 305 = m.v 395 := (fun tmp => c295847 m tmp)
  have n7211 : ¬ m.v 304 = m.v 395 := (fun tmp => c295890 m tmp)
  have n7242 : ¬ m.v 285 = m.v 557 := (fun tmp => c293536 m tmp)
  have n7257 : ¬ m.v 304 = m.v 386 := (fun tmp => c296510 m tmp)
  have n7425 : ¬ m.v 285 = m.v 395 := (fun tmp => c295041 m tmp)
  have n7440 : ¬ m.v 286 = m.v 386 := (fun tmp => c295540 m tmp)
  have n7609 : ¬ m.v 285 = m.v 314 := (fun tmp => c294854 m tmp)
  have n7624 : ¬ m.v 286 = m.v 305 := (fun tmp => c295412 m tmp)
  exact c277413 m n7150 n7165 n7181 n7196 n7211 n7227 n7242 n7257 n7273 n7425 n7440 n7456 n7609 n7624 n7640

theorem c305437 (m : Model) : ¬ m.v 305 = m.v 466 → ¬ m.v 314 = m.v 467 → ¬ m.v 314 = m.v 466 → ¬ m.v 296 = m.v 466 → ¬ m.v 296 = m.v 304 → False := by
  intro n7411 n7319 n7365 n7457 n7686
  have n7288 : ¬ m.v 296 = m.v 557 := (fun tmp => c293466 m tmp)
  have n7334 : ¬ m.v 295 = m.v 557 := (fun tmp => c293501 m tmp)
  have n7303 : ¬ m.v 305 = m.v 476 := (fun tmp => c293980 m tmp)
  have n7349 : ¬ m.v 304 = m.v 476 := (fun tmp => c294027 m tmp)
  have n7380 : ¬ m.v 294 = m.v 557 := (fun tmp => c293469 m tmp)
  have n7395 : ¬ m.v 304 = m.v 467 := (fun tmp => c294657 m tmp)
  have n7426 : ¬ m.v 294 = m.v 476 := (fun tmp => c293983 m tmp)
  have n7441 : ¬ m.v 295 = m.v 467 := (fun tmp => c294659 m tmp)
  have n7655 : ¬ m.v 294 = m.v 314 := (fun tmp => c296625 m tmp)
  have n7670 : ¬ m.v 295 = m.v 305 := (fun tmp => c297213 m tmp)
  exact c277414 m n7288 n7303 n7319 n7334 n7349 n7365 n7380 n7395 n7411 n7426 n7441 n7457 n7655 n7670 n7686

theorem c305438 (m : Model) : ¬ m.v 395 = m.v 467 → ¬ m.v 386 = m.v 466 → ¬ m.v 377 = m.v 466 → ¬ m.v 377 = m.v 385 → ¬ m.v 395 = m.v 466 → False := by
  intro n7503 n7595 n7641 n7687 n7549
  have n7472 : ¬ m.v 377 = m.v 557 := (fun tmp => c293460 m tmp)
  have n7518 : ¬ m.v 376 = m.v 557 := (fun tmp => c293498 m tmp)
  have n7487 : ¬ m.v 386 = m.v 476 := (fun tmp => c293974 m tmp)
  have n7533 : ¬ m.v 385 = m.v 476 := (fun tmp => c294024 m tmp)
  have n7564 : ¬ m.v 375 = m.v 557 := (fun tmp => c293463 m tmp)
  have n7579 : ¬ m.v 385 = m.v 467 := (fun tmp => c294652 m tmp)
  have n7610 : ¬ m.v 375 = m.v 476 := (fun tmp => c293977 m tmp)
  have n7625 : ¬ m.v 376 = m.v 467 := (fun tmp => c294654 m tmp)
  have n7656 : ¬ m.v 375 = m.v 395 := (fun tmp => c295844 m tmp)
  have n7671 : ¬ m.v 376 = m.v 386 := (fun tmp => c296507 m tmp)
  exact c277415 m n7472 n7487 n7503 n7518 n7533 n7549 n7564 n7579 n7595 n7610 n7625 n7641 n7656 n7671 n7687

theorem c306114 (m : Model) : m.v 13 ≤ m.v 114 → ¬ m.v 13 ≤ m.v 33 → False := by
  intro p3610 n5220
  have p132 : m.v 114 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305160 m tmp)
  exact neg_trans p3610 p132 n5220

theorem c306336 (m : Model) : m.v 11 ≤ m.v 51 → ¬ m.v 15 ≤ m.v 51 → False := by
  intro p4883 n249
  have p64 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305181 m tmp)
  exact neg_trans p64 p4883 n249

theorem c306349 (m : Model) : m.v 11 ≤ m.v 132 → ¬ m.v 15 ≤ m.v 132 → False := by
  intro p3273 n245
  have p64 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305181 m tmp)
  exact neg_trans p64 p3273 n245

theorem c306429 (m : Model) : m.v 31 ≤ m.v 24 → m.v 15 ≤ m.v 31 → False := by
  intro p6156 p5235
  have n61 : ¬ m.v 15 ≤ m.v 24 := (fun tmp => c305171 m tmp)
  exact neg_trans p5235 p6156 n61

theorem c306493 (m : Model) : m.v 15 ≤ m.v 102 → m.v 102 ≤ m.v 24 → False := by
  intro p2981 p2292
  have n61 : ¬ m.v 15 ≤ m.v 24 := (fun tmp => c305171 m tmp)
  exact neg_trans p2981 p2292 n61

theorem c306507 (m : Model) : m.v 15 ≤ m.v 104 → m.v 104 ≤ m.v 41 → False := by
  intro p3303 p1973
  have n5649 : ¬ m.v 15 ≤ m.v 41 := (fun tmp => c305283 m tmp)
  exact neg_trans p3303 p1973 n5649

theorem c307026 (m : Model) : m.v 21 ≤ m.v 15 → m.v 15 ≤ m.v 103 → False := by
  intro p4592 p3165
  have n2184 : ¬ m.v 21 ≤ m.v 103 := (fun tmp => c280068 m tmp)
  exact neg_trans p4592 p3165 n2184

theorem c307028 (m : Model) : m.v 21 ≤ m.v 15 → m.v 15 ≤ m.v 112 → False := by
  intro p4592 p3625
  have n1954 : ¬ m.v 21 ≤ m.v 112 := (fun tmp => c280100 m tmp)
  exact neg_trans p4592 p3625 n1954

theorem c307188 (m : Model) : m.v 21 ≤ m.v 205 → ¬ m.v 21 ≤ m.v 206 → False := by
  intro p3643 n3689
  have p1616 : m.v 205 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304731 m tmp)
  exact neg_trans p3643 p1616 n3689

theorem c307363 (m : Model) : m.v 22 ≤ m.v 195 → ¬ m.v 22 ≤ m.v 33 → False := by
  intro p3612 n6140
  have p365 : m.v 195 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305127 m tmp)
  exact neg_trans p3612 p365 n6140

theorem c307657 (m : Model) : m.v 15 ≤ m.v 103 → ¬ m.v 24 ≤ m.v 103 → False := by
  intro p3165 n2475
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  exact neg_trans p60 p3165 n2475

theorem c307802 (m : Model) : m.v 24 ≤ m.v 104 → m.v 104 ≤ m.v 41 → False := by
  intro p2613 p1973
  have n6569 : ¬ m.v 24 ≤ m.v 41 := (fun tmp => c305274 m tmp)
  exact neg_trans p2613 p1973 n6569

theorem c307854 (m : Model) : m.v 24 ≤ m.v 193 → m.v 193 ≤ m.v 105 → False := by
  intro p3628 p5239
  have n55 : ¬ m.v 24 ≤ m.v 105 := (fun tmp => c305168 m tmp)
  exact neg_trans p3628 p5239 n55

theorem c307858 (m : Model) : m.v 24 ≤ m.v 193 → m.v 193 ≤ m.v 203 → False := by
  intro p3628 p1398
  have n4042 : ¬ m.v 24 ≤ m.v 203 := (fun tmp => c305281 m tmp)
  exact neg_trans p3628 p1398 n4042

theorem c308342 (m : Model) : m.v 31 ≤ m.v 24 → ¬ m.v 31 ≤ m.v 15 → False := by
  intro p6156 n5236
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  exact neg_trans p6156 p60 n5236

theorem c308375 (m : Model) : m.v 31 ≤ m.v 114 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p2462 n596
  have p132 : m.v 114 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305160 m tmp)
  exact neg_trans p2462 p132 n596

theorem c308395 (m : Model) : m.v 31 ≤ m.v 195 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p3152 n596
  have p365 : m.v 195 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305127 m tmp)
  exact neg_trans p3152 p365 n596

theorem c308406 (m : Model) : m.v 31 ≤ m.v 205 → ¬ m.v 31 ≤ m.v 206 → False := by
  intro p3014 n3060
  have p1616 : m.v 205 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304731 m tmp)
  exact neg_trans p3014 p1616 n3060

theorem c308538 (m : Model) : m.v 11 ≤ m.v 42 → ¬ m.v 33 ≤ m.v 42 → False := by
  intro p4745 n592
  have p4562 : m.v 33 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305152 m tmp)
  exact neg_trans p4562 p4745 n592

theorem c308565 (m : Model) : m.v 12 ≤ m.v 42 → ¬ m.v 33 ≤ m.v 42 → False := by
  intro p5205 n592
  have p140 : m.v 33 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305153 m tmp)
  exact neg_trans p140 p5205 n592

theorem c308582 (m : Model) : m.v 12 ≤ m.v 285 → ¬ m.v 33 ≤ m.v 285 → False := by
  intro p2447 n588
  have p140 : m.v 33 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305153 m tmp)
  exact neg_trans p140 p2447 n588

theorem c308605 (m : Model) : m.v 15 ≤ m.v 42 → ¬ m.v 33 ≤ m.v 42 → False := by
  intro p202 n592
  have p138 : m.v 33 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305164 m tmp)
  exact neg_trans p138 p202 n592

theorem c308627 (m : Model) : m.v 15 ≤ m.v 285 → ¬ m.v 33 ≤ m.v 285 → False := by
  intro p2173 n588
  have p138 : m.v 33 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305164 m tmp)
  exact neg_trans p138 p2173 n588

theorem c308647 (m : Model) : m.v 21 ≤ m.v 42 → ¬ m.v 33 ≤ m.v 42 → False := by
  intro p6125 n592
  have p373 : m.v 33 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305133 m tmp)
  exact neg_trans p373 p6125 n592

theorem c308664 (m : Model) : m.v 21 ≤ m.v 285 → ¬ m.v 33 ≤ m.v 285 → False := by
  intro p3137 n588
  have p373 : m.v 33 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305133 m tmp)
  exact neg_trans p373 p3137 n588

theorem c308687 (m : Model) : m.v 24 ≤ m.v 42 → ¬ m.v 33 ≤ m.v 42 → False := by
  intro p434 n592
  have p371 : m.v 33 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305132 m tmp)
  exact neg_trans p371 p434 n592

theorem c308814 (m : Model) : m.v 33 ≤ m.v 284 → ¬ m.v 33 ≤ m.v 285 → False := by
  intro p4044 n588
  have p1690 : m.v 284 ≤ m.v 285 := Classical.byContradiction (fun tmp => c305280 m tmp)
  exact neg_trans p4044 p1690 n588

theorem c309306 (m : Model) : ¬ m.v 42 ≤ m.v 24 → m.v 42 ≤ m.v 33 → False := by
  intro n433 p591
  have p371 : m.v 33 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305132 m tmp)
  exact neg_trans p591 p371 n433

theorem c309358 (m : Model) : m.v 42 ≤ m.v 203 → ¬ m.v 42 ≤ m.v 51 → False := by
  intro p3308 n733
  have p3171 : m.v 203 ≤ m.v 51 := Classical.byContradiction (fun tmp => c305311 m tmp)
  exact neg_trans p3308 p3171 n733

theorem c309420 (m : Model) : m.v 42 ≤ m.v 284 → ¬ m.v 42 ≤ m.v 285 → False := by
  intro p3768 n586
  have p1690 : m.v 284 ≤ m.v 285 := Classical.byContradiction (fun tmp => c305280 m tmp)
  exact neg_trans p3768 p1690 n586

theorem c309823 (m : Model) : m.v 51 ≤ m.v 195 → ¬ m.v 51 ≤ m.v 15 → False := by
  intro p2940 n248
  have p1898 : m.v 195 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305179 m tmp)
  exact neg_trans p2940 p1898 n248

theorem c310730 (m : Model) : ¬ m.v 102 ≤ m.v 15 → m.v 102 ≤ m.v 24 → False := by
  intro n2982 p2292
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  exact neg_trans p2292 p60 n2982

theorem c310843 (m : Model) : ¬ m.v 103 ≤ m.v 15 → m.v 103 ≤ m.v 24 → False := by
  intro n3166 p2476
  have p60 : m.v 24 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305186 m tmp)
  exact neg_trans p2476 p60 n3166

theorem c310863 (m : Model) : m.v 103 ≤ m.v 114 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro p6142 n974
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  exact neg_trans p6142 p913 n974

theorem c311138 (m : Model) : m.v 11 ≤ m.v 123 → ¬ m.v 105 ≤ m.v 123 → False := by
  intro p3135 n970
  have p58 : m.v 105 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305185 m tmp)
  exact neg_trans p58 p3135 n970

theorem c311149 (m : Model) : m.v 11 ≤ m.v 204 → ¬ m.v 105 ≤ m.v 204 → False := by
  intro p2445 n966
  have p58 : m.v 105 ≤ m.v 11 := Classical.byContradiction (fun tmp => c305185 m tmp)
  exact neg_trans p58 p2445 n966

theorem c311170 (m : Model) : m.v 12 ≤ m.v 123 → ¬ m.v 105 ≤ m.v 123 → False := by
  intro p3595 n970
  have p2967 : m.v 105 ≤ m.v 12 := Classical.byContradiction (fun tmp => c305188 m tmp)
  exact neg_trans p2967 p3595 n970

theorem c311202 (m : Model) : m.v 15 ≤ m.v 112 → ¬ m.v 105 ≤ m.v 112 → False := by
  intro p3625 n6158
  have p56 : m.v 105 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305184 m tmp)
  exact neg_trans p56 p3625 n6158

theorem c311215 (m : Model) : m.v 15 ≤ m.v 204 → ¬ m.v 105 ≤ m.v 204 → False := by
  intro p1943 n966
  have p56 : m.v 105 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305184 m tmp)
  exact neg_trans p56 p1943 n966

theorem c311245 (m : Model) : m.v 21 ≤ m.v 204 → ¬ m.v 105 ≤ m.v 204 → False := by
  intro p3597 n966
  have p2277 : m.v 105 ≤ m.v 21 := Classical.byContradiction (fun tmp => c305189 m tmp)
  exact neg_trans p2277 p3597 n966

theorem c311275 (m : Model) : m.v 24 ≤ m.v 123 → ¬ m.v 105 ≤ m.v 123 → False := by
  intro p1958 n970
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  exact neg_trans p54 p1958 n970

theorem c311279 (m : Model) : m.v 24 ≤ m.v 193 → ¬ m.v 105 ≤ m.v 193 → False := by
  intro p3628 n5238
  have p54 : m.v 105 ≤ m.v 24 := Classical.byContradiction (fun tmp => c305182 m tmp)
  exact neg_trans p54 p3628 n5238

theorem c312187 (m : Model) : m.v 33 ≤ m.v 123 → ¬ m.v 114 ≤ m.v 123 → False := by
  intro p2188 n1112
  have p132 : m.v 114 ≤ m.v 33 := Classical.byContradiction (fun tmp => c305160 m tmp)
  exact neg_trans p132 p2188 n1112

theorem c312224 (m : Model) : ¬ m.v 114 ≤ m.v 103 → m.v 105 ≤ m.v 103 → False := by
  intro n6143 p973
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  exact neg_trans p913 p973 n6143

theorem c312242 (m : Model) : m.v 105 ≤ m.v 193 → ¬ m.v 114 ≤ m.v 193 → False := by
  intro p5238 n4778
  have p913 : m.v 114 ≤ m.v 105 := Classical.byContradiction (fun tmp => c305115 m tmp)
  exact neg_trans p913 p5238 n4778

theorem c312340 (m : Model) : m.v 114 ≤ m.v 285 → ¬ m.v 114 ≤ m.v 375 → False := by
  intro p1108 n5163
  have p1682 : m.v 285 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305276 m tmp)
  exact neg_trans p1108 p1682 n5163

theorem c312860 (m : Model) : m.v 125 ≤ m.v 114 → ¬ m.v 123 ≤ m.v 114 → False := by
  intro p7201 n1111
  have p1311 : m.v 123 ≤ m.v 125 := Classical.byContradiction (fun tmp => c304808 m tmp)
  exact neg_trans p1311 p7201 n1111

theorem c312874 (m : Model) : m.v 125 ≤ m.v 284 → ¬ m.v 123 ≤ m.v 284 → False := by
  intro p5470 n5378
  have p1311 : m.v 123 ≤ m.v 125 := Classical.byContradiction (fun tmp => c304808 m tmp)
  exact neg_trans p1311 p5470 n5378

theorem c312883 (m : Model) : m.v 123 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 134 → False := by
  intro p1247 n7522
  have p1356 : m.v 132 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304827 m tmp)
  exact neg_trans p1247 p1356 n7522

theorem c313009 (m : Model) : ¬ m.v 123 ≤ m.v 294 → m.v 123 ≤ m.v 285 → False := by
  intro n5178 p1106
  have p1686 : m.v 285 ≤ m.v 294 := Classical.byContradiction (fun tmp => c305278 m tmp)
  exact neg_trans p1106 p1686 n5178

theorem c313751 (m : Model) : ¬ m.v 132 ≤ m.v 114 → m.v 134 ≤ m.v 114 → False := by
  intro n1156 p7339
  have p1356 : m.v 132 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304827 m tmp)
  exact neg_trans p1356 p7339 n1156

theorem c313755 (m : Model) : ¬ m.v 132 ≤ m.v 123 → m.v 134 ≤ m.v 123 → False := by
  intro n1246 p7523
  have p1356 : m.v 132 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304827 m tmp)
  exact neg_trans p1356 p7523 n1246

theorem c313765 (m : Model) : m.v 134 ≤ m.v 284 → ¬ m.v 132 ≤ m.v 284 → False := by
  intro p5332 n5240
  have p1356 : m.v 132 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304827 m tmp)
  exact neg_trans p1356 p5332 n5240

theorem c313795 (m : Model) : ¬ m.v 132 ≤ m.v 113 → m.v 143 ≤ m.v 113 → False := by
  intro n1158 p7324
  have p1354 : m.v 132 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304826 m tmp)
  exact neg_trans p1354 p7324 n1158

theorem c313799 (m : Model) : ¬ m.v 132 ≤ m.v 122 → m.v 143 ≤ m.v 122 → False := by
  intro n1248 p7508
  have p1354 : m.v 132 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304826 m tmp)
  exact neg_trans p1354 p7508 n1248

theorem c313833 (m : Model) : m.v 152 ≤ m.v 113 → ¬ m.v 132 ≤ m.v 113 → False := by
  intro p7370 n1158
  have p7645 : m.v 132 ≤ m.v 152 := Classical.byContradiction (fun tmp => c304906 m tmp)
  exact neg_trans p7645 p7370 n1158

theorem c313837 (m : Model) : m.v 152 ≤ m.v 122 → ¬ m.v 132 ≤ m.v 122 → False := by
  intro p7554 n1248
  have p7645 : m.v 132 ≤ m.v 152 := Classical.byContradiction (fun tmp => c304906 m tmp)
  exact neg_trans p7645 p7554 n1248

theorem c314031 (m : Model) : m.v 134 ≤ m.v 115 → ¬ m.v 133 ≤ m.v 115 → False := by
  intro p7385 n1171
  have p1371 : m.v 133 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304871 m tmp)
  exact neg_trans p1371 p7385 n1171

theorem c314035 (m : Model) : m.v 134 ≤ m.v 124 → ¬ m.v 133 ≤ m.v 124 → False := by
  intro p7569 n1261
  have p1371 : m.v 133 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304871 m tmp)
  exact neg_trans p1371 p7569 n1261

theorem c314470 (m : Model) : m.v 134 ≤ m.v 294 → ¬ m.v 134 ≤ m.v 375 → False := by
  intro p5564 n5840
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305275 m tmp)
  exact neg_trans p5564 p1680 n5840

theorem c315184 (m : Model) : m.v 143 ≤ m.v 294 → ¬ m.v 143 ≤ m.v 375 → False := by
  intro p5472 n5748
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305275 m tmp)
  exact neg_trans p5472 p1680 n5748

theorem c315208 (m : Model) : m.v 143 ≤ m.v 375 → m.v 375 ≤ m.v 125 → False := by
  intro p5748 p5979
  have n1306 : ¬ m.v 143 ≤ m.v 125 := (fun tmp => c304774 m tmp)
  exact neg_trans p5748 p5979 n1306

theorem c315668 (m : Model) : m.v 152 ≤ m.v 296 → m.v 296 ≤ m.v 143 → False := by
  intro p5428 p5383
  have n1381 : ¬ m.v 152 ≤ m.v 143 := (fun tmp => c304864 m tmp)
  exact neg_trans p5428 p5383 n1381

theorem c315705 (m : Model) : m.v 152 ≤ m.v 377 → m.v 377 ≤ m.v 143 → False := by
  intro p5704 p5659
  have n1381 : ¬ m.v 152 ≤ m.v 143 := (fun tmp => c304864 m tmp)
  exact neg_trans p5704 p5659 n1381

theorem c316058 (m : Model) : ¬ m.v 194 ≤ m.v 375 → m.v 194 ≤ m.v 294 → False := by
  intro n6129 p1450
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305275 m tmp)
  exact neg_trans p1450 p1680 n6129

theorem c316133 (m : Model) : m.v 15 ≤ m.v 51 → ¬ m.v 195 ≤ m.v 51 → False := by
  intro p249 n2941
  have p1898 : m.v 195 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305179 m tmp)
  exact neg_trans p1898 p249 n2941

theorem c316401 (m : Model) : ¬ m.v 195 ≤ m.v 375 → m.v 195 ≤ m.v 294 → False := by
  intro n6083 p1448
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305275 m tmp)
  exact neg_trans p1448 p1680 n6083

theorem c316846 (m : Model) : m.v 206 ≤ m.v 284 → ¬ m.v 203 ≤ m.v 284 → False := by
  intro p6390 n1390
  have p1571 : m.v 203 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304593 m tmp)
  exact neg_trans p1571 p6390 n1390

theorem c316892 (m : Model) : m.v 215 ≤ m.v 284 → ¬ m.v 203 ≤ m.v 284 → False := by
  intro p6252 n1390
  have p1569 : m.v 203 ≤ m.v 215 := Classical.byContradiction (fun tmp => c304592 m tmp)
  exact neg_trans p1569 p6252 n1390

theorem c316966 (m : Model) : m.v 203 ≤ m.v 284 → ¬ m.v 203 ≤ m.v 375 → False := by
  intro p1390 n1535
  have p1684 : m.v 284 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305277 m tmp)
  exact neg_trans p1390 p1684 n1535

theorem c317175 (m : Model) : m.v 206 ≤ m.v 107 → ¬ m.v 204 ≤ m.v 107 → False := by
  intro p993 n5837
  have p1601 : m.v 204 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304659 m tmp)
  exact neg_trans p1601 p993 n5837

theorem c317189 (m : Model) : m.v 206 ≤ m.v 285 → ¬ m.v 204 ≤ m.v 285 → False := by
  intro p6482 n1404
  have p1601 : m.v 204 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304659 m tmp)
  exact neg_trans p1601 p6482 n1404

theorem c317324 (m : Model) : m.v 224 ≤ m.v 285 → ¬ m.v 204 ≤ m.v 285 → False := by
  intro p6254 n1404
  have p1599 : m.v 204 ≤ m.v 224 := Classical.byContradiction (fun tmp => c304658 m tmp)
  exact neg_trans p1599 p6254 n1404

theorem c317366 (m : Model) : ¬ m.v 204 ≤ m.v 375 → m.v 204 ≤ m.v 285 → False := by
  intro n1533 p1404
  have p1682 : m.v 285 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305276 m tmp)
  exact neg_trans p1404 p1682 n1533

theorem c317645 (m : Model) : m.v 206 ≤ m.v 125 → ¬ m.v 205 ≤ m.v 125 → False := by
  intro p991 n5149
  have p1616 : m.v 205 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304731 m tmp)
  exact neg_trans p1616 p991 n5149

theorem c318117 (m : Model) : ¬ m.v 206 ≤ m.v 143 → m.v 206 ≤ m.v 125 → False := by
  intro n4785 p991
  have p1307 : m.v 125 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304806 m tmp)
  exact neg_trans p991 p1307 n4785

theorem c318130 (m : Model) : m.v 206 ≤ m.v 193 → m.v 193 ≤ m.v 205 → False := by
  intro p1439 p1426
  have n1615 : ¬ m.v 206 ≤ m.v 205 := (fun tmp => c304653 m tmp)
  exact neg_trans p1439 p1426 n1615

theorem c318183 (m : Model) : m.v 215 ≤ m.v 193 → ¬ m.v 206 ≤ m.v 193 → False := by
  intro p7096 n1439
  have p1567 : m.v 206 ≤ m.v 215 := Classical.byContradiction (fun tmp => c304591 m tmp)
  exact neg_trans p1567 p7096 n1439

theorem c318223 (m : Model) : ¬ m.v 206 ≤ m.v 193 → m.v 224 ≤ m.v 193 → False := by
  intro n1439 p7188
  have p1597 : m.v 206 ≤ m.v 224 := Classical.byContradiction (fun tmp => c304657 m tmp)
  exact neg_trans p1597 p7188 n1439

theorem c320570 (m : Model) : m.v 224 ≤ m.v 287 → m.v 287 ≤ m.v 215 → False := by
  intro p6164 p6119
  have n1641 : ¬ m.v 224 ≤ m.v 215 := (fun tmp => c304639 m tmp)
  exact neg_trans p6164 p6119 n1641

theorem c321147 (m : Model) : ¬ m.v 284 ≤ m.v 51 → m.v 284 ≤ m.v 203 → False := by
  intro n3631 p1389
  have p3171 : m.v 203 ≤ m.v 51 := Classical.byContradiction (fun tmp => c305311 m tmp)
  exact neg_trans p1389 p3171 n3631

theorem c321266 (m : Model) : m.v 285 ≤ m.v 123 → ¬ m.v 285 ≤ m.v 125 → False := by
  intro p1105 n5563
  have p1311 : m.v 123 ≤ m.v 125 := Classical.byContradiction (fun tmp => c304808 m tmp)
  exact neg_trans p1105 p1311 n5563

theorem c321277 (m : Model) : m.v 193 ≤ m.v 284 → m.v 285 ≤ m.v 193 → False := by
  intro p1394 p1407
  have n1689 : ¬ m.v 285 ≤ m.v 284 := (fun tmp => c305272 m tmp)
  exact neg_trans p1407 p1394 n1689

theorem c321326 (m : Model) : m.v 294 ≤ m.v 112 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5624 n1109
  have p1686 : m.v 285 ≤ m.v 294 := Classical.byContradiction (fun tmp => c305278 m tmp)
  exact neg_trans p1686 p5624 n1109

theorem c321332 (m : Model) : m.v 294 ≤ m.v 123 → ¬ m.v 285 ≤ m.v 123 → False := by
  intro p5179 n1105
  have p1686 : m.v 285 ≤ m.v 294 := Classical.byContradiction (fun tmp => c305278 m tmp)
  exact neg_trans p1686 p5179 n1105

theorem c321362 (m : Model) : m.v 375 ≤ m.v 112 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5348 n1109
  have p1682 : m.v 285 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305276 m tmp)
  exact neg_trans p1682 p5348 n1109

theorem c321364 (m : Model) : ¬ m.v 285 ≤ m.v 114 → m.v 375 ≤ m.v 114 → False := by
  intro n1107 p5164
  have p1682 : m.v 285 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305276 m tmp)
  exact neg_trans p1682 p5164 n1107

theorem c321376 (m : Model) : m.v 375 ≤ m.v 204 → ¬ m.v 285 ≤ m.v 204 → False := by
  intro p1532 n1403
  have p1682 : m.v 285 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305276 m tmp)
  exact neg_trans p1682 p1532 n1403

theorem c321436 (m : Model) : m.v 287 ≤ m.v 203 → ¬ m.v 287 ≤ m.v 206 → False := by
  intro p6375 n1431
  have p1571 : m.v 203 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304593 m tmp)
  exact neg_trans p6375 p1571 n1431

theorem c321443 (m : Model) : m.v 287 ≤ m.v 204 → ¬ m.v 287 ≤ m.v 206 → False := by
  intro p6467 n1431
  have p1601 : m.v 204 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304659 m tmp)
  exact neg_trans p6467 p1601 n1431

theorem c321595 (m : Model) : m.v 375 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5210 n1154
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305275 m tmp)
  exact neg_trans p1680 p5210 n1154

theorem c321609 (m : Model) : m.v 375 ≤ m.v 213 → ¬ m.v 294 ≤ m.v 213 → False := by
  intro p1530 n1445
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => c305275 m tmp)
  exact neg_trans p1680 p1530 n1445

theorem c321665 (m : Model) : ¬ m.v 296 ≤ m.v 152 → m.v 296 ≤ m.v 143 → False := by
  intro n5429 p5383
  have p1382 : m.v 143 ≤ m.v 152 := Classical.byContradiction (fun tmp => c304904 m tmp)
  exact neg_trans p5383 p1382 n5429

theorem c321773 (m : Model) : m.v 305 ≤ m.v 125 → ¬ m.v 305 ≤ m.v 143 → False := by
  intro p5229 n1210
  have p1307 : m.v 125 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304806 m tmp)
  exact neg_trans p5229 p1307 n1210

theorem c321789 (m : Model) : m.v 305 ≤ m.v 204 → ¬ m.v 305 ≤ m.v 206 → False := by
  intro p6239 n6149
  have p1601 : m.v 204 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304659 m tmp)
  exact neg_trans p6239 p1601 n6149

theorem c322000 (m : Model) : m.v 203 ≤ m.v 284 → m.v 375 ≤ m.v 203 → False := by
  intro p1390 p1534
  have n1683 : ¬ m.v 375 ≤ m.v 284 := (fun tmp => c305269 m tmp)
  exact neg_trans p1534 p1390 n1683

theorem c323282 (m : Model) : m.v 395 ≤ m.v 467 → m.v 467 ≤ m.v 152 → False := by
  intro p7498 p5935
  have n1315 : ¬ m.v 395 ≤ m.v 152 := (fun tmp => c304788 m tmp)
  exact neg_trans p7498 p5935 n1315

theorem c323432 (m : Model) : ¬ m.v 466 ≤ m.v 152 → m.v 466 ≤ m.v 134 → False := by
  intro n5981 p6073
  have p1367 : m.v 134 ≤ m.v 152 := Classical.byContradiction (fun tmp => c304869 m tmp)
  exact neg_trans p6073 p1367 n5981

theorem c324540 (m : Model) : m.v 142 ≤ m.v 376 → m.v 143 = m.v 377 → False := by
  intro p5656 p5663
  have p5650 : m.v 41 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305284 m tmp)
  exact c304994 m p5663 p5656 p5650

theorem c324558 (m : Model) : ¬ m.v 114 = m.v 193 → ¬ m.v 105 = m.v 112 → ¬ m.v 112 = m.v 204 → ¬ m.v 112 = m.v 195 → m.v 193 ≤ m.v 123 → ¬ m.v 105 = m.v 193 → ¬ m.q 1014 = 1 → ¬ m.v 123 = m.v 193 → m.v 285 ≤ m.v 123 → False := by
  intro n4786 n6166 n4586 n4770 p4595 n5246 n1103 n4602 p1105
  have n1402 : ¬ m.q 1743 = 1 := (fun tmp => c305110 m tmp)
  exact c305100 m n1402 n4602 p4595 n4586 n1103 n4786 n5246 n6166 n4770 p1105

theorem c324564 (m : Model) : m.v 24 ≤ m.v 285 → ¬ m.q 285 = 1 → False := by
  intro p2863 n583
  have n364 : ¬ 1 < m.q 924 := (fun tmp => c305116 m tmp)
  exact c305112 m n364 p2863 n583

theorem c324571 (m : Model) : m.v 33 = m.v 112 → m.outer 123 → ¬ m.v 15 = m.v 102 → ¬ m.v 15 = m.v 21 → ¬ m.v 112 ≤ m.v 105 → ¬ 1 < m.q 1014 → False := by
  intro p2486 p2477 n2980 n4590 n6159 n584
  have p2479 : m.v 112 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_eq_right p2486 tmp)
  have n2476 : ¬ m.v 103 ≤ m.v 24 := (fun tmp => c5942 m p2486 p2477 tmp)
  have n1928 : ¬ m.v 33 ≤ m.v 105 := (fun tmp => neg_trans p2479 tmp n6159)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c285517 m tmp n2476)
  have n1935 : ¬ m.v 33 = m.v 105 := (fun tmp => neg_eq_left tmp n1928)
  exact c305086 m n2292 n4590 n1935 n2980 n584

theorem c324573 (m : Model) : ¬ m.v 42 = m.v 114 → ¬ m.v 42 = m.v 112 → ¬ m.v 15 = m.v 112 → m.v 105 = m.v 193 → ¬ 1 < m.q 1014 → ¬ m.q 1014 = 1 → False := by
  intro n2211 n2302 n3624 p5246 n584 n1103
  have p5238 : m.v 105 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_eq_left p5246 tmp)
  have p6158 : m.v 105 ≤ m.v 112 := Classical.byContradiction (fun tmp => c286354 m p5238 tmp)
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c2361 m n584 tmp n1103)
  have p5245 : m.v 287 ≤ m.v 143 := Classical.byContradiction (fun tmp => c305323 m tmp p1102)
  have p5237 : m.outer 1014 := Classical.byContradiction (fun tmp => c14349 m p5246 tmp p5245)
  have n5236 : ¬ m.v 31 ≤ m.v 15 := (fun tmp => c14342 m p5246 p5237 tmp)
  have n6156 : ¬ m.v 31 ≤ m.v 24 := (fun tmp => c308342 m tmp n5236)
  have n6154 : ¬ m.v 24 = m.v 31 := (fun tmp => neg_eq_right tmp n6156)
  have n2980 : ¬ m.v 15 = m.v 102 := (fun tmp => c305314 m tmp p6158 n6154)
  have n4592 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => c281837 m tmp n5236)
  have n4590 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_right tmp n4592)
  have n6159 : ¬ m.v 112 ≤ m.v 105 := (fun tmp => c286957 m tmp p5238)
  have n5234 : ¬ m.v 15 = m.v 31 := (fun tmp => c14380 m tmp p5246)
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => c2392 m p1102 tmp)
  have n3610 : ¬ m.v 13 ≤ m.v 114 := (fun tmp => c286724 m tmp n1116)
  have n3609 : ¬ m.v 13 = m.v 114 := (fun tmp => neg_eq_left tmp n3610)
  have n1114 : ¬ m.v 112 ≤ m.v 123 := (fun tmp => c2388 m p1102 tmp)
  have n2278 : ¬ m.v 31 ≤ m.v 123 := (fun tmp => c286829 m tmp n1114)
  have n2286 : ¬ m.v 31 = m.v 123 := (fun tmp => neg_eq_left tmp n2278)
  have n1112 : ¬ m.v 114 ≤ m.v 123 := (fun tmp => c2384 m p1102 tmp)
  have n2188 : ¬ m.v 33 ≤ m.v 123 := (fun tmp => c312187 m tmp n1112)
  have n2195 : ¬ m.v 33 = m.v 123 := (fun tmp => neg_eq_left tmp n2188)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2041 m tmp n584)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n3595 : ¬ m.v 12 ≤ m.v 123 := (fun tmp => c311170 m tmp n970)
  have n3594 : ¬ m.v 12 = m.v 123 := (fun tmp => neg_eq_left tmp n3595)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have n2462 : ¬ m.v 31 ≤ m.v 114 := (fun tmp => c308375 m tmp n596)
  have n2470 : ¬ m.v 31 = m.v 114 := (fun tmp => neg_eq_left tmp n2462)
  have n5220 : ¬ m.v 13 ≤ m.v 33 := (fun tmp => c281795 m tmp n596)
  have n5219 : ¬ m.v 13 = m.v 33 := (fun tmp => neg_eq_left tmp n5220)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 42 := (fun tmp => c308605 m tmp n592)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c411 m tmp n202)
  have n5205 : ¬ m.v 12 ≤ m.v 42 := (fun tmp => c308565 m tmp n592)
  have n5204 : ¬ m.v 12 = m.v 42 := (fun tmp => neg_eq_left tmp n5205)
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c1240 m p582 tmp)
  have n2263 : ¬ m.v 13 ≤ m.v 285 := (fun tmp => c281817 m tmp n590)
  have n2271 : ¬ m.v 13 = m.v 285 := (fun tmp => neg_eq_left tmp n2263)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n2173 : ¬ m.v 15 ≤ m.v 285 := (fun tmp => c308627 m tmp n588)
  have n2180 : ¬ m.v 15 = m.v 285 := (fun tmp => neg_eq_left tmp n2173)
  have n2447 : ¬ m.v 12 ≤ m.v 285 := (fun tmp => c308582 m tmp n588)
  have n2455 : ¬ m.v 12 = m.v 285 := (fun tmp => neg_eq_left tmp n2447)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have p3626 : m.v 112 ≤ m.v 15 := Classical.byContradiction (fun tmp => c305317 m tmp n2211 n2302 p6158)
  have p2485 : m.v 125 ≤ m.v 62 := Classical.byContradiction (fun tmp => c305320 m tmp p3626 p1102)
  have p2486 : m.v 33 = m.v 112 := Classical.byContradiction (fun tmp => c305367 m n5234 tmp n192 n2302 n3624 n2180 n2211 n583 n2195 n2455 n2271 n2286 n3594 n3609 n2470 n5204 n5219 n1103)
  have p2477 : m.outer 123 := Classical.byContradiction (fun tmp => c5949 m p2486 tmp p2485)
  exact c324571 m p2486 p2477 n2980 n4590 n6159 n584

theorem c324575 (m : Model) : m.v 112 ≤ m.v 42 → ¬ m.v 24 = m.v 31 → ¬ m.v 24 = m.v 193 → ¬ m.v 22 = m.v 195 → ¬ m.v 31 = m.v 204 → ¬ m.v 112 ≤ m.v 195 → ¬ m.v 21 = m.v 204 → ¬ m.v 31 = m.v 195 → ¬ m.v 22 = m.v 33 → ¬ m.v 21 = m.v 42 → ¬ m.v 22 = m.v 285 → ¬ m.v 21 = m.v 285 → ¬ m.q 204 = 1 → m.v 42 ≤ m.v 33 → ¬ m.q 285 = 1 → False := by
  intro p2295 n6154 n3636 n3620 n2976 n4762 n3605 n3160 n6139 n6124 n2961 n3145 n424 p591 n583
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c324564 m tmp n583)
  have n2870 : ¬ m.v 24 = m.v 285 := (fun tmp => neg_eq_left tmp n2863)
  have n2885 : ¬ m.v 33 = m.v 204 := (fun tmp => c305191 m tmp n583)
  have n2984 : ¬ m.v 42 ≤ m.v 193 := (fun tmp => c286869 m p2295 tmp)
  have n2894 : ¬ m.v 42 ≤ m.v 195 := (fun tmp => neg_trans p2295 tmp n4762)
  have n2992 : ¬ m.v 42 = m.v 193 := (fun tmp => neg_eq_left tmp n2984)
  have n3168 : ¬ m.v 33 ≤ m.v 193 := (fun tmp => neg_trans p591 tmp n2984)
  have n2901 : ¬ m.v 42 = m.v 195 := (fun tmp => neg_eq_left tmp n2894)
  have n3176 : ¬ m.v 33 = m.v 193 := (fun tmp => neg_eq_left tmp n3168)
  exact c305379 m n2901 n2992 n6154 n583 n3176 n424 n2961 n2976 n2870 n3145 n2885 n3160 n3620 n3605 n6124 n6139 n3636

theorem c324576 (m : Model) : m.v 42 ≤ m.v 195 → ¬ m.v 42 = m.v 103 → ¬ m.v 42 = m.v 112 → ¬ m.v 15 = m.v 102 → ¬ m.v 15 = m.v 22 → ¬ m.v 112 ≤ m.v 105 → m.v 105 ≤ m.v 112 → m.q 924 < 1 → False := by
  intro p2894 n2072 n2302 n2980 n4774 n6159 p6158 p905
  have n910 : ¬ m.v 105 ≤ m.v 195 := (fun tmp => c1924 m p905 tmp)
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c1920 m p905 tmp)
  have n2205 : ¬ m.v 114 ≤ m.v 42 := (fun tmp => neg_trans tmp p2894 n908)
  have n1975 : ¬ m.v 105 ≤ m.v 42 := (fun tmp => neg_trans tmp p2894 n910)
  have n2211 : ¬ m.v 42 = m.v 114 := (fun tmp => neg_eq_right tmp n2205)
  have n1981 : ¬ m.v 42 = m.v 105 := (fun tmp => neg_eq_right tmp n1975)
  exact c305322 m n4774 n6159 n1981 n2211 n2302 n2072 n2980 p6158


end RectangularCircumradii.Signed.Nine
