import NineR7

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c324602 (m : Model) : m.v 24 = m.v 31 → ¬ m.v 15 = m.v 112 → m.v 32 = m.v 104 → m.v 284 ≤ m.v 213 → m.v 125 ≤ m.v 62 → ¬ m.v 42 = m.v 114 → ¬ m.v 42 = m.v 112 → ¬ 1 < m.q 1014 → ¬ m.q 1014 = 1 → False := by
  intro p6154 n3624 p1934 p6161 p2485 n2211 n2302 n584 n1103
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c2361 m n584 tmp n1103)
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
  have p6156 : m.v 31 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_eq_right p6154 tmp)
  have n6158 : ¬ m.v 105 ≤ m.v 112 := (fun tmp => c305307 m p6154 p6161 tmp)
  have n5235 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c306429 m p6156 tmp)
  have p6159 : m.v 112 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n6158 tmp)
  have n5234 : ¬ m.v 15 = m.v 31 := (fun tmp => neg_eq_left tmp n5235)
  have p2486 : m.v 33 = m.v 112 := Classical.byContradiction (fun tmp => c305367 m n5234 tmp n192 n2302 n3624 n2180 n2211 n583 n2195 n2455 n2271 n2286 n3594 n3609 n2470 n5204 n5219 n1103)
  have p2478 : m.v 33 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_eq_left p2486 tmp)
  have p2477 : m.outer 123 := Classical.byContradiction (fun tmp => c5949 m p2486 tmp p2485)
  have n2476 : ¬ m.v 103 ≤ m.v 24 := (fun tmp => c5942 m p2486 p2477 tmp)
  have p1928 : m.v 33 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_trans p2478 p6159 tmp)
  have p2475 : m.v 24 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n2476)
  have n1925 : ¬ m.outer 102 := (fun tmp => c4264 m p1934 tmp p1928)
  have p1923 : m.v 31 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p6156 p2475 tmp)
  exact c4263 m p1934 n1925 p1923

theorem c324603 (m : Model) : m.v 42 ≤ m.v 195 → m.v 193 ≤ m.v 42 → m.v 285 ≤ m.v 42 → False := by
  intro p2894 p2985 p585
  have p1405 : m.v 285 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_trans p585 p2894 tmp)
  have p1414 : m.v 193 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_trans p2985 p2894 tmp)
  have n1104 : ¬ 1 < m.q 1743 := (fun tmp => c3031 m tmp p1405)
  have n1401 : ¬ m.q 1743 < 1 := (fun tmp => c3048 m tmp p1414)
  exact c305326 m n1104 n1401

theorem c324604 (m : Model) : ¬ m.v 14 = m.v 21 → ¬ m.v 14 = m.v 102 → m.v 41 ≤ m.v 193 → m.v 41 ≤ m.v 42 → ¬ m.v 42 = m.v 114 → ¬ m.v 15 = m.v 21 → ¬ m.v 42 = m.v 112 → ¬ 1 < m.q 1016 → ¬ 1 < m.q 1014 → ¬ m.q 1014 = 1 → False := by
  intro n4544 n2934 p2938 p737 n2211 n4590 n2302 n614 n584 n1103
  have n1398 : ¬ m.v 193 ≤ m.v 203 := (fun tmp => c283546 m p2938 tmp)
  have n1388 : ¬ m.q 1742 = 1 := (fun tmp => c3013 m tmp n1398)
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c305325 m tmp n1388)
  have n1390 : ¬ m.v 203 ≤ m.v 284 := (fun tmp => c2996 m p1387 tmp)
  have p1389 : m.v 284 ≤ m.v 203 := Classical.byContradiction (fun tmp => neg_total n1390 tmp)
  have p6161 : m.v 284 ≤ m.v 213 := Classical.byContradiction (fun tmp => c305306 m tmp p1389)
  have n2249 : ¬ m.v 112 ≤ m.v 41 := (fun tmp => c286867 m tmp p2938)
  have n2256 : ¬ m.v 41 = m.v 112 := (fun tmp => neg_eq_right tmp n2249)
  have n2019 : ¬ m.v 103 ≤ m.v 41 := (fun tmp => c285499 m tmp p2938)
  have n2026 : ¬ m.v 41 = m.v 103 := (fun tmp => neg_eq_right tmp n2019)
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c1294 m tmp n614)
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c958 m tmp n458)
  have p223 : m.q 125 < 1 := Classical.byContradiction (fun tmp => c459 m tmp n225)
  have n228 : ¬ m.v 44 ≤ m.v 125 := (fun tmp => c464 m p223 tmp)
  have p227 : m.v 125 ≤ m.v 44 := Classical.byContradiction (fun tmp => neg_total n228 tmp)
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c1554 m tmp p737)
  have p646 : 1 < m.q 376 := Classical.byContradiction (fun tmp => c1531 m n723 tmp)
  have p678 : 1 < m.q 385 := Classical.byContradiction (fun tmp => c1564 m p646 tmp)
  have p694 : 1 < m.q 386 := Classical.byContradiction (fun tmp => c1632 m p678 tmp)
  have n794 : ¬ m.v 62 ≤ m.v 44 := (fun tmp => c1679 m p694 tmp)
  have p795 : m.v 44 ≤ m.v 62 := Classical.byContradiction (fun tmp => neg_total tmp n794)
  have p2485 : m.v 125 ≤ m.v 62 := Classical.byContradiction (fun tmp => neg_trans p227 p795 tmp)
  have p662 : 1 < m.q 377 := Classical.byContradiction (fun tmp => c1566 m p646 tmp)
  have n762 : ¬ m.v 53 ≤ m.v 44 := (fun tmp => c1611 m p662 tmp)
  have p763 : m.v 44 ≤ m.v 53 := Classical.byContradiction (fun tmp => neg_total tmp n762)
  have p2439 : m.v 125 ≤ m.v 53 := Classical.byContradiction (fun tmp => neg_trans p227 p763 tmp)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2041 m tmp n584)
  have n964 : ¬ m.v 123 ≤ m.v 204 := (fun tmp => c2048 m p961 tmp)
  have p963 : m.v 204 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n964 tmp)
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c1529 m n723 tmp)
  have n1246 : ¬ m.v 132 ≤ m.v 123 := (fun tmp => c2685 m p725 tmp)
  have p1247 : m.v 123 ≤ m.v 132 := Classical.byContradiction (fun tmp => neg_total tmp n1246)
  have p4735 : m.v 204 ≤ m.v 132 := Classical.byContradiction (fun tmp => neg_trans p963 p1247 tmp)
  have n2992 : ¬ m.v 42 = m.v 193 := (fun tmp => c324599 m tmp n2211 n4590 n2302 n614 n584 n1103)
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c2109 m tmp n614)
  have n992 : ¬ m.v 125 ≤ m.v 206 := (fun tmp => c2114 m p989 tmp)
  have p991 : m.v 206 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_total n992 tmp)
  have p4785 : m.v 206 ≤ m.v 143 := Classical.byContradiction (fun tmp => c318117 m tmp p991)
  have n5238 : ¬ m.v 105 ≤ m.v 193 := (fun tmp => c324582 m tmp n2302 p4785 n584 n1103)
  have n3628 : ¬ m.v 24 ≤ m.v 193 := (fun tmp => c311279 m tmp n5238)
  have n3636 : ¬ m.v 24 = m.v 193 := (fun tmp => neg_eq_left tmp n3628)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have n6140 : ¬ m.v 22 ≤ m.v 33 := (fun tmp => c281880 m tmp n596)
  have n3612 : ¬ m.v 22 ≤ m.v 195 := (fun tmp => c307363 m tmp n6140)
  have n3620 : ¬ m.v 22 = m.v 195 := (fun tmp => neg_eq_left tmp n3612)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1226 m tmp n584)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c885 m tmp n426)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c892 m p423 tmp)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have n2968 : ¬ m.v 31 ≤ m.v 204 := (fun tmp => neg_trans p593 tmp n428)
  have n2976 : ¬ m.v 31 = m.v 204 := (fun tmp => neg_eq_left tmp n2968)
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c2361 m n584 tmp n1103)
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => c2392 m p1102 tmp)
  have n3610 : ¬ m.v 13 ≤ m.v 114 := (fun tmp => c286724 m tmp n1116)
  have n3609 : ¬ m.v 13 = m.v 114 := (fun tmp => neg_eq_left tmp n3610)
  have n1114 : ¬ m.v 112 ≤ m.v 123 := (fun tmp => c2388 m p1102 tmp)
  have n2278 : ¬ m.v 31 ≤ m.v 123 := (fun tmp => c286829 m tmp n1114)
  have n2286 : ¬ m.v 31 = m.v 123 := (fun tmp => neg_eq_left tmp n2278)
  have n1112 : ¬ m.v 114 ≤ m.v 123 := (fun tmp => c2384 m p1102 tmp)
  have n2188 : ¬ m.v 33 ≤ m.v 123 := (fun tmp => c312187 m tmp n1112)
  have n2195 : ¬ m.v 33 = m.v 123 := (fun tmp => neg_eq_left tmp n2188)
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c2060 m p961 tmp)
  have n3595 : ¬ m.v 12 ≤ m.v 123 := (fun tmp => c311170 m tmp n970)
  have n3594 : ¬ m.v 12 = m.v 123 := (fun tmp => neg_eq_left tmp n3595)
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c2052 m p961 tmp)
  have n3597 : ¬ m.v 21 ≤ m.v 204 := (fun tmp => c311245 m tmp n966)
  have n3605 : ¬ m.v 21 = m.v 204 := (fun tmp => neg_eq_left tmp n3597)
  have n2462 : ¬ m.v 31 ≤ m.v 114 := (fun tmp => c308375 m tmp n596)
  have n2470 : ¬ m.v 31 = m.v 114 := (fun tmp => neg_eq_left tmp n2462)
  have n3152 : ¬ m.v 31 ≤ m.v 195 := (fun tmp => c308395 m tmp n596)
  have n3160 : ¬ m.v 31 = m.v 195 := (fun tmp => neg_eq_left tmp n3152)
  have n6139 : ¬ m.v 22 = m.v 33 := (fun tmp => neg_eq_left tmp n6140)
  have n5220 : ¬ m.v 13 ≤ m.v 33 := (fun tmp => c281795 m tmp n596)
  have n5219 : ¬ m.v 13 = m.v 33 := (fun tmp => neg_eq_left tmp n5220)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 42 := (fun tmp => c308605 m tmp n592)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c411 m tmp n202)
  have n5205 : ¬ m.v 12 ≤ m.v 42 := (fun tmp => c308565 m tmp n592)
  have n5204 : ¬ m.v 12 = m.v 42 := (fun tmp => neg_eq_left tmp n5205)
  have n6125 : ¬ m.v 21 ≤ m.v 42 := (fun tmp => c308647 m tmp n592)
  have n6124 : ¬ m.v 21 = m.v 42 := (fun tmp => neg_eq_left tmp n6125)
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c1240 m p582 tmp)
  have n2953 : ¬ m.v 22 ≤ m.v 285 := (fun tmp => c281902 m tmp n590)
  have n2961 : ¬ m.v 22 = m.v 285 := (fun tmp => neg_eq_left tmp n2953)
  have n2263 : ¬ m.v 13 ≤ m.v 285 := (fun tmp => c281817 m tmp n590)
  have n2271 : ¬ m.v 13 = m.v 285 := (fun tmp => neg_eq_left tmp n2263)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n2173 : ¬ m.v 15 ≤ m.v 285 := (fun tmp => c308627 m tmp n588)
  have n2180 : ¬ m.v 15 = m.v 285 := (fun tmp => neg_eq_left tmp n2173)
  have n2447 : ¬ m.v 12 ≤ m.v 285 := (fun tmp => c308582 m tmp n588)
  have n2455 : ¬ m.v 12 = m.v 285 := (fun tmp => neg_eq_left tmp n2447)
  have n3137 : ¬ m.v 21 ≤ m.v 285 := (fun tmp => c308664 m tmp n588)
  have n3145 : ¬ m.v 21 = m.v 285 := (fun tmp => neg_eq_left tmp n3137)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c324564 m tmp n583)
  have n2870 : ¬ m.v 24 = m.v 285 := (fun tmp => neg_eq_left tmp n2863)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n586 : ¬ m.v 42 ≤ m.v 285 := (fun tmp => c1232 m p582 tmp)
  have p585 : m.v 285 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n586 tmp)
  have n2885 : ¬ m.v 33 = m.v 204 := (fun tmp => c305191 m tmp n583)
  have n2984 : ¬ m.v 42 ≤ m.v 193 := (fun tmp => c324601 m tmp n4544 n2934 p2938 p737 n2211 n4590 n2302 n614 n584 n1103)
  have p2985 : m.v 193 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n2984 tmp)
  have n3168 : ¬ m.v 33 ≤ m.v 193 := (fun tmp => neg_trans p591 tmp n2984)
  have n3176 : ¬ m.v 33 = m.v 193 := (fun tmp => neg_eq_left tmp n3168)
  have n2894 : ¬ m.v 42 ≤ m.v 195 := (fun tmp => c324603 m tmp p2985 p585)
  have n2901 : ¬ m.v 42 = m.v 195 := (fun tmp => neg_eq_left tmp n2894)
  have p6154 : m.v 24 = m.v 31 := Classical.byContradiction (fun tmp => c305379 m n2901 n2992 tmp n583 n3176 n424 n2961 n2976 n2870 n3145 n2885 n3160 n3620 n3605 n6124 n6139 n3636)
  have p6156 : m.v 31 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_eq_right p6154 tmp)
  have n6158 : ¬ m.v 105 ≤ m.v 112 := (fun tmp => c305307 m p6154 p6161 tmp)
  have n5235 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c306429 m p6156 tmp)
  have p6159 : m.v 112 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n6158 tmp)
  have n3625 : ¬ m.v 15 ≤ m.v 112 := (fun tmp => c311202 m tmp n6158)
  have n3624 : ¬ m.v 15 = m.v 112 := (fun tmp => neg_eq_left tmp n3625)
  have n5234 : ¬ m.v 15 = m.v 31 := (fun tmp => neg_eq_left tmp n5235)
  have n1934 : ¬ m.v 32 = m.v 104 := (fun tmp => c324602 m p6154 n3624 tmp p6161 p2485 n2211 n2302 n584 n1103)
  have p2486 : m.v 33 = m.v 112 := Classical.byContradiction (fun tmp => c305367 m n5234 tmp n192 n2302 n3624 n2180 n2211 n583 n2195 n2455 n2271 n2286 n3594 n3609 n2470 n5204 n5219 n1103)
  have p2246 : m.v 102 ≤ m.v 23 := Classical.byContradiction (fun tmp => c305264 m tmp n4544 n2934 n1934)
  have n2429 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => c305263 m tmp n4544 n2934 n1934)
  have p2478 : m.v 33 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_eq_left p2486 tmp)
  have p2477 : m.outer 123 := Classical.byContradiction (fun tmp => c5949 m p2486 tmp p2485)
  have n2476 : ¬ m.v 103 ≤ m.v 24 := (fun tmp => c5942 m p2486 p2477 tmp)
  have p1980 : m.v 41 = m.v 104 := Classical.byContradiction (fun tmp => c324593 m tmp n2429 p2246 p2439 p4735 n2256 n2026 p2938)
  have p2294 : m.v 42 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p591 p2478 tmp)
  have p2475 : m.v 24 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n2476)
  have p1974 : m.v 42 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_trans p2294 p6159 tmp)
  have p2291 : m.v 24 ≤ m.v 102 := Classical.byContradiction (fun tmp => c281432 m p2475 tmp)
  have n1971 : ¬ m.outer 103 := (fun tmp => c4404 m p1980 tmp p1974)
  have p1969 : m.v 31 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p6156 p2291 tmp)
  exact c4403 m p1980 n1971 p1969

theorem c324605 (m : Model) : m.v 14 = m.v 21 → m.v 41 ≤ m.v 193 → 1 < m.q 377 → m.v 193 ≤ m.v 105 → ¬ 1 < m.q 1016 → m.v 195 ≤ m.v 105 → False := by
  intro p4544 p2938 p662 p5239 n614 p909
  have n2249 : ¬ m.v 112 ≤ m.v 41 := (fun tmp => c286867 m tmp p2938)
  have n2256 : ¬ m.v 41 = m.v 112 := (fun tmp => neg_eq_right tmp n2249)
  have n2019 : ¬ m.v 103 ≤ m.v 41 := (fun tmp => c285499 m tmp p2938)
  have n2026 : ¬ m.v 41 = m.v 103 := (fun tmp => neg_eq_right tmp n2019)
  have p4548 : m.v 122 ≤ m.v 193 := Classical.byContradiction (fun tmp => c288455 m p2938 tmp)
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c1294 m tmp n614)
  have p455 : m.q 206 < 1 := Classical.byContradiction (fun tmp => c957 m tmp n458)
  have n466 : ¬ m.v 26 ≤ m.v 44 := (fun tmp => c974 m p455 tmp)
  have p465 : m.v 44 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_total n466 tmp)
  have n766 : ¬ m.v 44 ≤ m.v 41 := (fun tmp => c1619 m p662 tmp)
  have p767 : m.v 41 ≤ m.v 44 := Classical.byContradiction (fun tmp => neg_total tmp n766)
  have p6662 : m.v 41 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_trans p767 p465 tmp)
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c1293 m tmp n614)
  have n622 : ¬ m.v 35 ≤ m.v 44 := (fun tmp => c1310 m p612 tmp)
  have p621 : m.v 44 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_total n622 tmp)
  have p7122 : m.v 41 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_trans p767 p621 tmp)
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c958 m tmp n458)
  have p223 : m.q 125 < 1 := Classical.byContradiction (fun tmp => c459 m tmp n225)
  have n234 : ¬ m.v 17 ≤ m.v 44 := (fun tmp => c476 m p223 tmp)
  have p233 : m.v 44 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_total n234 tmp)
  have n5741 : ¬ m.v 17 ≤ m.v 41 := (fun tmp => neg_trans p233 tmp n766)
  have n7121 : ¬ m.v 35 ≤ m.v 41 := (fun tmp => neg_trans p621 tmp n766)
  have n764 : ¬ m.v 53 ≤ m.v 41 := (fun tmp => c1615 m p662 tmp)
  have p765 : m.v 41 ≤ m.v 53 := Classical.byContradiction (fun tmp => neg_total tmp n764)
  have n163 : ¬ 1 < m.q 125 := (fun tmp => c460 m tmp n225)
  have p160 : m.q 116 < 1 := Classical.byContradiction (fun tmp => c329 m tmp n163)
  have n171 : ¬ m.v 17 ≤ m.v 35 := (fun tmp => c344 m p160 tmp)
  have p170 : m.v 35 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_total n171 tmp)
  have p392 : m.q 197 < 1 := Classical.byContradiction (fun tmp => c819 m tmp n225)
  have n396 : ¬ m.v 35 ≤ m.v 197 := (fun tmp => c822 m p392 tmp)
  have p395 : m.v 197 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_total n396 tmp)
  have p1902 : m.v 197 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_trans p395 p170 tmp)
  have n84 : ¬ 1 < m.q 116 := (fun tmp => c330 m tmp n163)
  have p82 : m.q 107 < 1 := Classical.byContradiction (fun tmp => c163 m tmp n84)
  have n92 : ¬ m.v 17 ≤ m.v 26 := (fun tmp => c178 m p82 tmp)
  have n165 : ¬ m.v 35 ≤ m.v 116 := (fun tmp => c332 m p160 tmp)
  have p164 : m.v 116 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_total n165 tmp)
  have n457 : ¬ 1 < m.q 935 := (fun tmp => c2110 m tmp n614)
  have p933 : m.q 926 < 1 := Classical.byContradiction (fun tmp => c1979 m tmp n457)
  have n938 : ¬ m.v 107 ≤ m.v 197 := (fun tmp => c1986 m p933 tmp)
  have p937 : m.v 197 ≤ m.v 107 := Classical.byContradiction (fun tmp => neg_total n938 tmp)
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c2109 m tmp n614)
  have n1002 : ¬ m.v 103 ≤ m.v 107 := (fun tmp => c2134 m p989 tmp)
  have p1001 : m.v 107 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n1002 tmp)
  have p3059 : m.v 107 ≤ m.v 12 := Classical.byContradiction (fun tmp => c286546 m p1001 tmp)
  have p2124 : m.v 197 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p937 p3059 tmp)
  have n402 : ¬ m.v 26 ≤ m.v 35 := (fun tmp => c834 m p392 tmp)
  have p401 : m.v 35 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_total n402 tmp)
  have n398 : ¬ m.v 26 ≤ m.v 197 := (fun tmp => c826 m p392 tmp)
  have p397 : m.v 197 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_total n398 tmp)
  have n470 : ¬ m.v 22 ≤ m.v 26 := (fun tmp => c982 m p455 tmp)
  have p469 : m.v 26 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n470 tmp)
  have p405 : m.v 26 ≤ m.v 21 := Classical.byContradiction (fun tmp => c281620 m p469 tmp)
  have p4669 : m.v 26 ≤ m.v 12 := Classical.byContradiction (fun tmp => c281618 m p469 tmp)
  have n944 : ¬ m.v 102 ≤ m.v 116 := (fun tmp => c1998 m p933 tmp)
  have n2138 : ¬ m.v 21 ≤ m.v 116 := (fun tmp => c284967 m tmp n944)
  have n940 : ¬ m.v 102 ≤ m.v 197 := (fun tmp => c1990 m p933 tmp)
  have p939 : m.v 197 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total n940 tmp)
  have n936 : ¬ m.v 116 ≤ m.v 197 := (fun tmp => c1982 m p933 tmp)
  have p935 : m.v 197 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_total n936 tmp)
  have n626 : ¬ m.v 31 ≤ m.v 35 := (fun tmp => c1318 m p612 tmp)
  have n404 : ¬ m.v 21 ≤ m.v 35 := (fun tmp => c281845 m tmp n626)
  have n393 : ¬ m.q 197 = 1 := (fun tmp => c839 m tmp n404)
  have n173 : ¬ m.v 12 ≤ m.v 35 := (fun tmp => c281761 m tmp n626)
  have n161 : ¬ m.q 116 = 1 := (fun tmp => c349 m tmp n173)
  have p625 : m.v 35 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n626 tmp)
  have p403 : m.v 35 ≤ m.v 21 := Classical.byContradiction (fun tmp => c283051 m p625 tmp)
  have p172 : m.v 35 ≤ m.v 12 := Classical.byContradiction (fun tmp => c283049 m p625 tmp)
  have p4546 : m.v 21 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p4544 tmp)
  have n4547 : ¬ m.outer 923 := (fun tmp => c12232 m p4544 tmp p4548)
  have n4729 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c279951 m p4546 tmp)
  have n5450 : ¬ m.v 14 ≤ m.v 35 := (fun tmp => neg_trans p4546 tmp n404)
  have p5451 : m.v 35 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p403 p4546 tmp)
  have n3840 : ¬ m.v 14 ≤ m.v 116 := (fun tmp => neg_trans p4546 tmp n2138)
  have n4551 : ¬ m.v 195 ≤ m.v 132 := (fun tmp => c12235 m p4544 n4547 tmp)
  have n4555 : ¬ m.v 197 ≤ m.v 134 := (fun tmp => c12239 m p4544 n4547 tmp)
  have n5449 : ¬ m.v 14 = m.v 35 := (fun tmp => neg_eq_left tmp n5450)
  have n3839 : ¬ m.v 14 = m.v 116 := (fun tmp => neg_eq_left tmp n3840)
  have p4550 : m.v 132 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_total tmp n4551)
  have n1012 : ¬ m.v 105 ≤ m.v 132 := (fun tmp => neg_trans p909 tmp n4551)
  have p4554 : m.v 134 ≤ m.v 197 := Classical.byContradiction (fun tmp => neg_total tmp n4555)
  have n1040 : ¬ m.v 107 ≤ m.v 134 := (fun tmp => neg_trans p937 tmp n4555)
  have n2238 : ¬ m.v 35 ≤ m.v 134 := (fun tmp => neg_trans p395 tmp n4555)
  have n3825 : ¬ m.v 12 ≤ m.v 134 := (fun tmp => neg_trans p2124 tmp n4555)
  have n277 : ¬ m.v 17 ≤ m.v 134 := (fun tmp => neg_trans p1902 tmp n4555)
  have p1011 : m.v 132 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_trans p4550 p909 tmp)
  have n1004 : ¬ m.q 942 = 1 := (fun tmp => c2159 m tmp n1012)
  have p1039 : m.v 134 ≤ m.v 107 := Classical.byContradiction (fun tmp => neg_trans p4554 p937 tmp)
  have p1186 : m.v 134 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_trans p4554 p935 tmp)
  have p2239 : m.v 134 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_trans p4554 p395 tmp)
  have p6358 : m.v 134 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p4554 p939 tmp)
  have n1032 : ¬ m.q 944 = 1 := (fun tmp => c2225 m tmp n1040)
  have n2243 : ¬ m.v 35 = m.v 134 := (fun tmp => neg_eq_left tmp n2238)
  have n3824 : ¬ m.v 12 = m.v 134 := (fun tmp => neg_eq_left tmp n3825)
  have n271 : ¬ m.q 134 = 1 := (fun tmp => c567 m tmp n277)
  have n473 : ¬ 1 < m.q 942 := (fun tmp => c2157 m tmp p1011)
  have n505 : ¬ 1 < m.q 944 := (fun tmp => c2223 m tmp p1039)
  have n661 : ¬ 1 < m.q 1025 := (fun tmp => c2553 m tmp p1186)
  have n6354 : ¬ m.v 21 = m.v 53 := (fun tmp => c17752 m tmp p6358)
  have p1003 : m.q 942 < 1 := Classical.byContradiction (fun tmp => c2137 m n473 tmp n1004)
  have p503 : m.q 215 < 1 := Classical.byContradiction (fun tmp => c1059 m tmp n505)
  have p1031 : m.q 944 < 1 := Classical.byContradiction (fun tmp => c2203 m n505 tmp n1032)
  have p659 : m.q 296 < 1 := Classical.byContradiction (fun tmp => c1395 m tmp n661)
  have p1177 : m.q 1025 < 1 := Classical.byContradiction (fun tmp => c305324 m tmp n661)
  have n1016 : ¬ m.v 104 ≤ m.v 105 := (fun tmp => c2166 m p1003 tmp)
  have n504 : ¬ m.q 215 = 1 := (fun tmp => c1058 m p503 tmp)
  have n508 : ¬ m.v 53 ≤ m.v 215 := (fun tmp => c1066 m p503 tmp)
  have n510 : ¬ m.v 26 ≤ m.v 215 := (fun tmp => c1070 m p503 tmp)
  have n514 : ¬ m.v 26 ≤ m.v 53 := (fun tmp => c1078 m p503 tmp)
  have n518 : ¬ m.v 23 ≤ m.v 26 := (fun tmp => c1086 m p503 tmp)
  have n1034 : ¬ m.v 134 ≤ m.v 215 := (fun tmp => c2212 m p1031 tmp)
  have n660 : ¬ m.q 296 = 1 := (fun tmp => c1394 m p659 tmp)
  have n664 : ¬ m.v 53 ≤ m.v 296 := (fun tmp => c1402 m p659 tmp)
  have n666 : ¬ m.v 35 ≤ m.v 296 := (fun tmp => c1406 m p659 tmp)
  have n668 : ¬ m.v 32 ≤ m.v 296 := (fun tmp => c1410 m p659 tmp)
  have n672 : ¬ m.v 32 ≤ m.v 53 := (fun tmp => c1418 m p659 tmp)
  have n674 : ¬ m.v 32 ≤ m.v 35 := (fun tmp => c1422 m p659 tmp)
  have n1191 : ¬ m.v 113 ≤ m.v 116 := (fun tmp => c2562 m p1177 tmp)
  have n5192 : ¬ m.v 104 ≤ m.v 193 := (fun tmp => neg_trans tmp p5239 n1016)
  have p507 : m.v 215 ≤ m.v 53 := Classical.byContradiction (fun tmp => neg_total n508 tmp)
  have n3827 : ¬ m.v 21 ≤ m.v 215 := (fun tmp => neg_trans p405 tmp n510)
  have p513 : m.v 53 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have n5435 : ¬ m.v 12 ≤ m.v 53 := (fun tmp => neg_trans p4669 tmp n514)
  have n3842 : ¬ m.v 23 ≤ m.v 197 := (fun tmp => neg_trans tmp p397 n518)
  have n6370 : ¬ m.v 23 ≤ m.v 35 := (fun tmp => neg_trans tmp p401 n518)
  have n1480 : ¬ m.v 197 ≤ m.v 215 := (fun tmp => neg_trans p4554 tmp n1034)
  have n2928 : ¬ m.v 35 ≤ m.v 215 := (fun tmp => neg_trans p2239 tmp n1034)
  have n2913 : ¬ m.v 26 ≤ m.v 296 := (fun tmp => neg_trans p513 tmp n664)
  have n2677 : ¬ m.v 12 ≤ m.v 296 := (fun tmp => neg_trans p172 tmp n666)
  have n3367 : ¬ m.v 21 ≤ m.v 296 := (fun tmp => neg_trans p403 tmp n666)
  have n2223 : ¬ m.v 17 ≤ m.v 296 := (fun tmp => neg_trans p170 tmp n666)
  have n2357 : ¬ m.v 14 ≤ m.v 296 := (fun tmp => neg_trans p5451 tmp n666)
  have n3047 : ¬ m.v 23 ≤ m.v 296 := (fun tmp => c282464 m tmp n668)
  have n2692 : ¬ m.v 32 ≤ m.v 116 := (fun tmp => neg_trans tmp p164 n674)
  have n3382 : ¬ m.v 32 ≤ m.v 197 := (fun tmp => neg_trans tmp p395 n674)
  have n2372 : ¬ m.v 32 ≤ m.v 134 := (fun tmp => neg_trans tmp p2239 n674)
  have p1190 : m.v 116 ≤ m.v 113 := Classical.byContradiction (fun tmp => neg_total n1191 tmp)
  have n1973 : ¬ m.v 104 ≤ m.v 41 := (fun tmp => neg_trans tmp p2938 n5192)
  have n3062 : ¬ m.v 32 ≤ m.v 215 := (fun tmp => neg_trans tmp p507 n672)
  have n3835 : ¬ m.v 21 = m.v 215 := (fun tmp => neg_eq_left tmp n3827)
  have n5434 : ¬ m.v 12 = m.v 53 := (fun tmp => neg_eq_left tmp n5435)
  have n3850 : ¬ m.v 23 = m.v 197 := (fun tmp => neg_eq_left tmp n3842)
  have n6369 : ¬ m.v 23 = m.v 35 := (fun tmp => neg_eq_left tmp n6370)
  have n1472 : ¬ m.q 1754 = 1 := (fun tmp => c3201 m tmp n1480)
  have n2933 : ¬ m.v 35 = m.v 215 := (fun tmp => neg_eq_left tmp n2928)
  have n2918 : ¬ m.v 26 = m.v 296 := (fun tmp => neg_eq_left tmp n2913)
  have n2685 : ¬ m.v 12 = m.v 296 := (fun tmp => neg_eq_left tmp n2677)
  have n3375 : ¬ m.v 21 = m.v 296 := (fun tmp => neg_eq_left tmp n3367)
  have n2228 : ¬ m.v 17 = m.v 296 := (fun tmp => neg_eq_left tmp n2223)
  have n2364 : ¬ m.v 14 = m.v 296 := (fun tmp => neg_eq_left tmp n2357)
  have n3054 : ¬ m.v 23 = m.v 296 := (fun tmp => neg_eq_left tmp n3047)
  have n2700 : ¬ m.v 32 = m.v 116 := (fun tmp => neg_eq_left tmp n2692)
  have n3390 : ¬ m.v 32 = m.v 197 := (fun tmp => neg_eq_left tmp n3382)
  have n2379 : ¬ m.v 32 = m.v 134 := (fun tmp => neg_eq_left tmp n2372)
  have p4993 : m.v 197 ≤ m.v 113 := Classical.byContradiction (fun tmp => neg_trans p935 p1190 tmp)
  have n1980 : ¬ m.v 41 = m.v 104 := (fun tmp => neg_eq_right tmp n1973)
  have n3069 : ¬ m.v 32 = m.v 215 := (fun tmp => neg_eq_left tmp n3062)
  have p2210 : m.v 41 = m.v 113 := Classical.byContradiction (fun tmp => c305091 m n4729 n2256 n2026 tmp n1980)
  have p2203 : m.v 113 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_eq_right p2210 tmp)
  have n2892 : ¬ m.v 41 ≤ m.v 194 := (fun tmp => c287433 m p2203 tmp)
  have n2388 : ¬ m.v 53 ≤ m.v 113 := (fun tmp => neg_trans tmp p2203 n764)
  have n2708 : ¬ m.v 35 ≤ m.v 113 := (fun tmp => neg_trans tmp p2203 n7121)
  have n3855 : ¬ m.v 17 ≤ m.v 113 := (fun tmp => neg_trans tmp p2203 n5741)
  have n3078 : ¬ m.v 53 ≤ m.v 194 := (fun tmp => neg_trans p765 tmp n2892)
  have n3398 : ¬ m.v 35 ≤ m.v 194 := (fun tmp => neg_trans p7122 tmp n2892)
  have n3858 : ¬ m.v 26 ≤ m.v 194 := (fun tmp => neg_trans p6662 tmp n2892)
  have n2395 : ¬ m.v 53 = m.v 113 := (fun tmp => neg_eq_left tmp n2388)
  have n2944 : ¬ m.v 53 ≤ m.v 197 := (fun tmp => neg_trans tmp p4993 n2388)
  have n2254 : ¬ m.v 53 ≤ m.v 116 := (fun tmp => neg_trans tmp p1190 n2388)
  have n2716 : ¬ m.v 35 = m.v 113 := (fun tmp => neg_eq_left tmp n2708)
  have n3854 : ¬ m.v 17 = m.v 113 := (fun tmp => neg_eq_left tmp n3855)
  have n3085 : ¬ m.v 53 = m.v 194 := (fun tmp => neg_eq_left tmp n3078)
  have n3406 : ¬ m.v 35 = m.v 194 := (fun tmp => neg_eq_left tmp n3398)
  have n3866 : ¬ m.v 26 = m.v 194 := (fun tmp => neg_eq_left tmp n3858)
  have n2949 : ¬ m.v 53 = m.v 197 := (fun tmp => neg_eq_left tmp n2944)
  have n2259 : ¬ m.v 53 = m.v 116 := (fun tmp => neg_eq_left tmp n2254)
  have p5464 : m.v 17 = m.v 32 := Classical.byContradiction (fun tmp => c305369 m n2364 n2685 n161 n2228 n660 n271 n2259 n2395 n2379 n2716 n2243 n2700 n3824 n3839 tmp n5434 n5449 n3854)
  have p6384 : m.v 26 = m.v 32 := Classical.byContradiction (fun tmp => c277352 m n393 n504 n660 n1472 n2918 n2933 n2949 n3054 n3069 n3085 n3375 n3390 n3406 n3835 n3850 n3866 n6354 n6369 tmp)
  have p5465 : m.v 17 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_eq_left p5464 tmp)
  have p6386 : m.v 32 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_eq_right p6384 tmp)
  exact neg_trans p5465 p6386 n92

theorem c324606 (m : Model) : m.v 41 ≤ m.v 193 → m.v 41 ≤ m.v 42 → ¬ m.v 42 = m.v 114 → ¬ m.v 15 = m.v 21 → ¬ m.v 42 = m.v 112 → ¬ 1 < m.q 1016 → ¬ 1 < m.q 1014 → ¬ m.q 1014 = 1 → False := by
  intro p2938 p737 n2211 n4590 n2302 n614 n584 n1103
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c1554 m tmp p737)
  have p646 : 1 < m.q 376 := Classical.byContradiction (fun tmp => c1531 m n723 tmp)
  have p662 : 1 < m.q 377 := Classical.byContradiction (fun tmp => c1566 m p646 tmp)
  have p733 : m.v 42 ≤ m.v 51 := Classical.byContradiction (fun tmp => c324596 m tmp n723)
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c2109 m tmp n614)
  have n992 : ¬ m.v 125 ≤ m.v 206 := (fun tmp => c2114 m p989 tmp)
  have p991 : m.v 206 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_total n992 tmp)
  have p4785 : m.v 206 ≤ m.v 143 := Classical.byContradiction (fun tmp => c318117 m tmp p991)
  have n5238 : ¬ m.v 105 ≤ m.v 193 := (fun tmp => c324582 m tmp n2302 p4785 n584 n1103)
  have p5239 : m.v 193 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n5238 tmp)
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c1294 m tmp n614)
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c958 m tmp n458)
  have n163 : ¬ 1 < m.q 125 := (fun tmp => c460 m tmp n225)
  have n84 : ¬ 1 < m.q 116 := (fun tmp => c330 m tmp n163)
  have p144 : m.q 115 < 1 := Classical.byContradiction (fun tmp => c297 m tmp n84)
  have n155 : ¬ m.v 16 ≤ m.v 34 := (fun tmp => c312 m p144 tmp)
  have p154 : m.v 34 ≤ m.v 16 := Classical.byContradiction (fun tmp => neg_total n155 tmp)
  have n162 : ¬ 1 < m.q 197 := (fun tmp => c820 m tmp n225)
  have p377 : m.q 196 < 1 := Classical.byContradiction (fun tmp => c787 m tmp n162)
  have n381 : ¬ m.v 34 ≤ m.v 196 := (fun tmp => c790 m p377 tmp)
  have p380 : m.v 196 ≤ m.v 34 := Classical.byContradiction (fun tmp => neg_total n381 tmp)
  have p1900 : m.v 196 ≤ m.v 16 := Classical.byContradiction (fun tmp => neg_trans p380 p154 tmp)
  have p160 : m.q 116 < 1 := Classical.byContradiction (fun tmp => c329 m tmp n163)
  have n165 : ¬ m.v 35 ≤ m.v 116 := (fun tmp => c332 m p160 tmp)
  have p164 : m.v 116 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_total n165 tmp)
  have p392 : m.q 197 < 1 := Classical.byContradiction (fun tmp => c819 m tmp n225)
  have n402 : ¬ m.v 26 ≤ m.v 35 := (fun tmp => c834 m p392 tmp)
  have p401 : m.v 35 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_total n402 tmp)
  have p1917 : m.v 116 ≤ m.v 26 := Classical.byContradiction (fun tmp => neg_trans p164 p401 tmp)
  have n1920 : ¬ m.v 25 = m.v 115 := (fun tmp => c4233 m tmp p1917)
  have n171 : ¬ m.v 17 ≤ m.v 35 := (fun tmp => c344 m p160 tmp)
  have p170 : m.v 35 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_total n171 tmp)
  have n396 : ¬ m.v 35 ≤ m.v 197 := (fun tmp => c822 m p392 tmp)
  have p395 : m.v 197 ≤ m.v 35 := Classical.byContradiction (fun tmp => neg_total n396 tmp)
  have p1902 : m.v 197 ≤ m.v 17 := Classical.byContradiction (fun tmp => neg_trans p395 p170 tmp)
  have n1905 : ¬ m.v 16 = m.v 196 := (fun tmp => c4193 m tmp p1902)
  have n1000 : ¬ m.v 103 ≤ m.v 125 := (fun tmp => c2130 m p989 tmp)
  have p999 : m.v 125 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n1000 tmp)
  have p231 : m.v 125 ≤ m.v 13 := Classical.byContradiction (fun tmp => c289092 m p999 tmp)
  have p5149 : m.v 205 ≤ m.v 125 := Classical.byContradiction (fun tmp => c317645 m p991 tmp)
  have p2080 : m.v 205 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p5149 p231 tmp)
  have n2076 : ¬ m.v 12 = m.v 196 := (fun tmp => c4732 m tmp p2080)
  have n457 : ¬ 1 < m.q 935 := (fun tmp => c2110 m tmp n614)
  have p975 : m.q 934 < 1 := Classical.byContradiction (fun tmp => c2079 m tmp n457)
  have n978 : ¬ m.v 124 ≤ m.v 205 := (fun tmp => c2082 m p975 tmp)
  have p977 : m.v 205 ≤ m.v 124 := Classical.byContradiction (fun tmp => neg_total n978 tmp)
  have p1117 : m.q 1015 < 1 := Classical.byContradiction (fun tmp => c2403 m tmp n614)
  have n1129 : ¬ m.v 112 ≤ m.v 124 := (fun tmp => c2422 m p1117 tmp)
  have p1128 : m.v 124 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_total n1129 tmp)
  have p4625 : m.v 205 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_trans p977 p1128 tmp)
  have n4621 : ¬ m.v 12 = m.v 25 := (fun tmp => c12472 m tmp p4625)
  have n1125 : ¬ m.v 112 ≤ m.v 286 := (fun tmp => c2414 m p1117 tmp)
  have p1124 : m.v 286 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_total n1125 tmp)
  have p2310 : m.v 286 ≤ m.v 13 := Classical.byContradiction (fun tmp => c294525 m p1124 tmp)
  have n2306 : ¬ m.v 11 = m.v 196 := (fun tmp => c5432 m tmp p2310)
  have n988 : ¬ m.v 103 ≤ m.v 106 := (fun tmp => c2102 m p975 tmp)
  have n2322 : ¬ m.v 21 ≤ m.v 106 := (fun tmp => c285426 m tmp n988)
  have n2321 : ¬ m.v 21 = m.v 106 := (fun tmp => neg_eq_left tmp n2322)
  have n3012 : ¬ m.v 12 ≤ m.v 106 := (fun tmp => c285349 m tmp n988)
  have n3011 : ¬ m.v 12 = m.v 106 := (fun tmp => neg_eq_left tmp n3012)
  have n75 : ¬ m.v 11 ≤ m.v 106 := (fun tmp => c285313 m tmp n988)
  have n67 : ¬ m.q 106 = 1 := (fun tmp => c145 m tmp n75)
  have p597 : m.q 286 < 1 := Classical.byContradiction (fun tmp => c1263 m tmp n458)
  have n611 : ¬ m.v 31 ≤ m.v 34 := (fun tmp => c1286 m p597 tmp)
  have n4607 : ¬ m.v 11 ≤ m.v 34 := (fun tmp => c281730 m tmp n611)
  have n4606 : ¬ m.v 11 = m.v 34 := (fun tmp => neg_eq_left tmp n4607)
  have n378 : ¬ m.q 196 = 1 := (fun tmp => c782 m p377 tmp)
  have n1131 : ¬ m.v 112 ≤ m.v 115 := (fun tmp => c2426 m p1117 tmp)
  have n2092 : ¬ m.v 21 ≤ m.v 115 := (fun tmp => c286768 m tmp n1131)
  have n2091 : ¬ m.v 21 = m.v 115 := (fun tmp => neg_eq_left tmp n2092)
  have n153 : ¬ m.v 12 ≤ m.v 115 := (fun tmp => c286689 m tmp n1131)
  have n145 : ¬ m.q 115 = 1 := (fun tmp => c309 m tmp n153)
  have n2997 : ¬ m.v 11 ≤ m.v 115 := (fun tmp => c286659 m tmp n1131)
  have n2996 : ¬ m.v 11 = m.v 115 := (fun tmp => neg_eq_left tmp n2997)
  have n394 : ¬ 1 < m.q 926 := (fun tmp => c1980 m tmp n457)
  have p919 : m.q 925 < 1 := Classical.byContradiction (fun tmp => c1949 m tmp n394)
  have n920 : ¬ m.q 925 = 1 := (fun tmp => c1946 m p919 tmp)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2041 m tmp n584)
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c2068 m p961 tmp)
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n974 tmp)
  have p6143 : m.v 114 ≤ m.v 103 := Classical.byContradiction (fun tmp => c312224 m tmp p973)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2042 m tmp n584)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c1915 m tmp n425)
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c1920 m p905 tmp)
  have p907 : m.v 195 ≤ m.v 114 := Classical.byContradiction (fun tmp => neg_total n908 tmp)
  have p5223 : m.v 195 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p907 p6143 tmp)
  have n910 : ¬ m.v 105 ≤ m.v 195 := (fun tmp => c1924 m p905 tmp)
  have p909 : m.v 195 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n910 tmp)
  have n4544 : ¬ m.v 14 = m.v 21 := (fun tmp => c324605 m tmp p2938 p662 p5239 n614 p909)
  have p2934 : m.v 14 = m.v 102 := Classical.byContradiction (fun tmp => c324604 m n4544 tmp p2938 p737 n2211 n4590 n2302 n614 n584 n1103)
  have p2935 : m.v 14 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_eq_left p2934 tmp)
  have n2937 : ¬ m.outer 194 := (fun tmp => c7332 m p2934 tmp p2938)
  have n2941 : ¬ m.v 195 ≤ m.v 51 := (fun tmp => c324592 m p2934 tmp p2938)
  have p4545 : m.v 14 ≤ m.v 21 := Classical.byContradiction (fun tmp => c279347 m p2935 tmp)
  have n2246 : ¬ m.v 102 ≤ m.v 23 := (fun tmp => c279348 m p2935 tmp)
  have n2016 : ¬ m.v 102 ≤ m.v 32 := (fun tmp => c279349 m p2935 tmp)
  have p2245 : m.v 23 ≤ m.v 102 := Classical.byContradiction (fun tmp => c281019 m p2935 tmp)
  have p2015 : m.v 32 ≤ m.v 102 := Classical.byContradiction (fun tmp => c282340 m p2935 tmp)
  have n2943 : ¬ m.v 196 ≤ m.v 52 := (fun tmp => c7337 m p2934 n2937 tmp)
  have p2940 : m.v 51 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_total tmp n2941)
  have n249 : ¬ m.v 15 ≤ m.v 51 := (fun tmp => c316133 m tmp n2941)
  have n2021 : ¬ m.v 105 ≤ m.v 51 := (fun tmp => neg_trans p909 tmp n2941)
  have n2895 : ¬ m.v 195 ≤ m.v 42 := (fun tmp => neg_trans tmp p733 n2941)
  have n2244 : ¬ m.v 23 = m.v 102 := (fun tmp => neg_eq_right tmp n2246)
  have n2014 : ¬ m.v 32 = m.v 102 := (fun tmp => neg_eq_right tmp n2016)
  have p2942 : m.v 52 ≤ m.v 196 := Classical.byContradiction (fun tmp => neg_total tmp n2943)
  have n654 : ¬ m.v 34 ≤ m.v 52 := (fun tmp => neg_trans p380 tmp n2943)
  have n265 : ¬ m.v 16 ≤ m.v 52 := (fun tmp => neg_trans p1900 tmp n2943)
  have p248 : m.v 51 ≤ m.v 15 := Classical.byContradiction (fun tmp => c309823 m p2940 tmp)
  have n240 : ¬ m.q 132 = 1 := (fun tmp => c509 m tmp n249)
  have n1975 : ¬ m.v 105 ≤ m.v 42 := (fun tmp => neg_trans tmp p733 n2021)
  have n2065 : ¬ m.v 103 ≤ m.v 42 := (fun tmp => neg_trans p5223 tmp n2895)
  have p653 : m.v 52 ≤ m.v 34 := Classical.byContradiction (fun tmp => neg_trans p2942 p380 tmp)
  have p264 : m.v 52 ≤ m.v 16 := Classical.byContradiction (fun tmp => neg_trans p2942 p1900 tmp)
  have n644 : ¬ m.q 295 = 1 := (fun tmp => c1381 m tmp n654)
  have n255 : ¬ m.q 133 = 1 := (fun tmp => c543 m tmp n265)
  have n194 : ¬ 1 < m.q 132 := (fun tmp => c507 m tmp p248)
  have n1981 : ¬ m.v 42 = m.v 105 := (fun tmp => neg_eq_right tmp n1975)
  have n2072 : ¬ m.v 42 = m.v 103 := (fun tmp => neg_eq_right tmp n2065)
  have n490 : ¬ 1 < m.q 295 := (fun tmp => c1379 m tmp p653)
  have n210 : ¬ 1 < m.q 133 := (fun tmp => c541 m tmp p264)
  have p254 : m.q 133 < 1 := Classical.byContradiction (fun tmp => c519 m n210 tmp n255)
  have p239 : m.q 132 < 1 := Classical.byContradiction (fun tmp => c487 m n194 tmp n240)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c324583 m tmp n1981 n2072 n2211 n2302 n584 n1103)
  have p487 : m.q 214 < 1 := Classical.byContradiction (fun tmp => c1025 m tmp n490)
  have p643 : m.q 295 < 1 := Classical.byContradiction (fun tmp => c1355 m n490 tmp n644)
  have n269 : ¬ m.v 14 ≤ m.v 16 := (fun tmp => c550 m p254 tmp)
  have n253 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c516 m p239 tmp)
  have n1936 : ¬ m.v 34 = m.v 106 := (fun tmp => c305243 m tmp n4544 n4590 n2014 n2292 n2244 n253 n584)
  have n502 : ¬ m.v 23 ≤ m.v 25 := (fun tmp => c1052 m p487 tmp)
  have n658 : ¬ m.v 32 ≤ m.v 34 := (fun tmp => c1388 m p643 tmp)
  have n3028 : ¬ m.v 102 ≤ m.v 16 := (fun tmp => neg_trans p2935 tmp n269)
  have n4638 : ¬ m.v 21 ≤ m.v 16 := (fun tmp => neg_trans p4545 tmp n269)
  have n2338 : ¬ m.v 102 ≤ m.v 25 := (fun tmp => neg_trans p2245 tmp n502)
  have n2108 : ¬ m.v 102 ≤ m.v 34 := (fun tmp => neg_trans p2015 tmp n658)
  have n3026 : ¬ m.v 16 = m.v 102 := (fun tmp => neg_eq_right tmp n3028)
  have n4636 : ¬ m.v 16 = m.v 21 := (fun tmp => neg_eq_right tmp n4638)
  have n2336 : ¬ m.v 25 = m.v 102 := (fun tmp => neg_eq_right tmp n2338)
  have n2106 : ¬ m.v 34 = m.v 102 := (fun tmp => neg_eq_right tmp n2108)
  exact c277327 m n67 n145 n378 n920 n1905 n1920 n1936 n2076 n2091 n2106 n2306 n2321 n2336 n2996 n3011 n3026 n4606 n4621 n4636

theorem c324609 (m : Model) : m.v 14 ≤ m.v 102 → ¬ m.v 14 = m.v 102 → ¬ m.v 23 ≤ m.v 24 → ¬ 1 < m.q 1014 → False := by
  intro p2935 n2934 n486 n584
  have p4545 : m.v 14 ≤ m.v 21 := Classical.byContradiction (fun tmp => c279347 m p2935 tmp)
  have n2246 : ¬ m.v 102 ≤ m.v 23 := (fun tmp => c279348 m p2935 tmp)
  have n2016 : ¬ m.v 102 ≤ m.v 32 := (fun tmp => c279349 m p2935 tmp)
  have n4546 : ¬ m.v 21 ≤ m.v 14 := (fun tmp => c279953 m tmp p2935)
  have p2245 : m.v 23 ≤ m.v 102 := Classical.byContradiction (fun tmp => c281019 m p2935 tmp)
  have n2244 : ¬ m.v 23 = m.v 102 := (fun tmp => neg_eq_right tmp n2246)
  have n2014 : ¬ m.v 32 = m.v 102 := (fun tmp => neg_eq_right tmp n2016)
  have n4544 : ¬ m.v 14 = m.v 21 := (fun tmp => neg_eq_right tmp n4546)
  have p1935 : m.v 33 = m.v 105 := Classical.byContradiction (fun tmp => c305301 m n486 p2935 n584 p4545 tmp p2245)
  have p1934 : m.v 32 = m.v 104 := Classical.byContradiction (fun tmp => c305359 m n4544 n2244 n2934 tmp n2014)
  exact c4304 m p1934 p1935

theorem c324610 (m : Model) : m.q 1833 = 1 → ¬ m.v 33 = m.v 284 → False := by
  intro p1528 n4051
  have p1532 : m.v 375 ≤ m.v 204 := Classical.byContradiction (fun tmp => c3320 m p1528 tmp)
  have p1104 : 1 < m.q 1743 := Classical.byContradiction (fun tmp => c324591 m p1528 tmp n4051)
  have p1403 : m.v 285 ≤ m.v 204 := Classical.byContradiction (fun tmp => c321376 m p1532 tmp)
  exact c3027 m p1104 p1403

theorem c324611 (m : Model) : ¬ m.v 41 ≤ m.v 42 → ¬ 1 < m.q 1014 → False := by
  intro n737 n584
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n4044 : ¬ m.v 33 ≤ m.v 284 := (fun tmp => c308814 m tmp n588)
  have n4051 : ¬ m.v 33 = m.v 284 := (fun tmp => neg_eq_left tmp n4044)
  have n1528 : ¬ m.q 1833 = 1 := (fun tmp => c324610 m tmp n4051)
  have p1239 : 1 < m.q 1833 := Classical.byContradiction (fun tmp => c305209 m n1528 tmp)
  have n1532 : ¬ m.v 375 ≤ m.v 204 := (fun tmp => c3317 m p1239 tmp)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1226 m tmp n584)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c885 m tmp n426)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c892 m p423 tmp)
  have p427 : m.v 204 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n428 tmp)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have p595 : m.v 33 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n596 tmp)
  have p6141 : m.v 33 ≤ m.v 22 := Classical.byContradiction (fun tmp => c282763 m p595 tmp)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have p435 : m.v 42 ≤ m.v 22 := Classical.byContradiction (fun tmp => c283680 m p593 tmp)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have p433 : m.v 42 ≤ m.v 24 := Classical.byContradiction (fun tmp => c309306 m tmp p591)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have n724 : ¬ m.q 375 = 1 := (fun tmp => c1555 m tmp n737)
  have p736 : m.v 42 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_total n737 tmp)
  have n6554 : ¬ m.v 23 ≤ m.v 42 := (fun tmp => c283388 m tmp n737)
  have n3292 : ¬ m.v 41 ≤ m.v 204 := (fun tmp => neg_trans tmp p427 n737)
  have n630 : ¬ 1 < m.q 375 := (fun tmp => c1553 m tmp p736)
  have p6555 : m.v 42 ≤ m.v 23 := Classical.byContradiction (fun tmp => c283695 m p736 tmp)
  have n6553 : ¬ m.v 23 = m.v 42 := (fun tmp => neg_eq_left tmp n6554)
  have n4026 : ¬ m.v 23 ≤ m.v 204 := (fun tmp => neg_trans tmp p427 n6554)
  have n3299 : ¬ m.v 41 = m.v 204 := (fun tmp => neg_eq_left tmp n3292)
  have p627 : m.q 294 < 1 := Classical.byContradiction (fun tmp => c1327 m tmp n630)
  have n474 : ¬ 1 < m.q 294 := (fun tmp => c1328 m tmp n630)
  have p723 : m.q 375 < 1 := Classical.byContradiction (fun tmp => c1525 m n630 tmp n724)
  have n4034 : ¬ m.v 23 = m.v 204 := (fun tmp => neg_eq_left tmp n4026)
  have n634 : ¬ m.v 33 ≤ m.v 294 := (fun tmp => c1336 m p627 tmp)
  have n638 : ¬ m.v 33 ≤ m.v 51 := (fun tmp => c1344 m p627 tmp)
  have p471 : m.q 213 < 1 := Classical.byContradiction (fun tmp => c991 m tmp n474)
  have n727 : ¬ m.v 51 ≤ m.v 375 := (fun tmp => c1534 m p723 tmp)
  have n729 : ¬ m.v 42 ≤ m.v 375 := (fun tmp => c1538 m p723 tmp)
  have n733 : ¬ m.v 42 ≤ m.v 51 := (fun tmp => c1546 m p723 tmp)
  have n735 : ¬ m.v 41 ≤ m.v 51 := (fun tmp => c1550 m p723 tmp)
  have p633 : m.v 294 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n634 tmp)
  have n6539 : ¬ m.v 22 ≤ m.v 51 := (fun tmp => neg_trans p6141 tmp n638)
  have n472 : ¬ m.q 213 = 1 := (fun tmp => c988 m p471 tmp)
  have n476 : ¬ m.v 51 ≤ m.v 213 := (fun tmp => c996 m p471 tmp)
  have p726 : m.v 375 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_total n727 tmp)
  have n3277 : ¬ m.v 22 ≤ m.v 375 := (fun tmp => neg_trans p435 tmp n729)
  have n3093 : ¬ m.v 24 ≤ m.v 375 := (fun tmp => neg_trans p433 tmp n729)
  have n3139 : ¬ m.v 23 ≤ m.v 375 := (fun tmp => neg_trans p6555 tmp n729)
  have p732 : m.v 51 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n733 tmp)
  have n3308 : ¬ m.v 42 ≤ m.v 203 := (fun tmp => c309358 m tmp n733)
  have p734 : m.v 51 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_total n735 tmp)
  have p4014 : m.v 294 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p633 p595 tmp)
  have n6538 : ¬ m.v 22 = m.v 51 := (fun tmp => neg_eq_left tmp n6539)
  have n3284 : ¬ m.v 22 = m.v 375 := (fun tmp => neg_eq_left tmp n3277)
  have n3100 : ¬ m.v 24 = m.v 375 := (fun tmp => neg_eq_left tmp n3093)
  have n3146 : ¬ m.v 23 = m.v 375 := (fun tmp => neg_eq_left tmp n3139)
  have n3108 : ¬ m.v 42 ≤ m.v 213 := (fun tmp => neg_trans p732 tmp n476)
  have n3315 : ¬ m.v 42 = m.v 203 := (fun tmp => neg_eq_left tmp n3308)
  have n3154 : ¬ m.v 41 ≤ m.v 213 := (fun tmp => neg_trans p734 tmp n476)
  have n4019 : ¬ m.v 22 = m.v 213 := (fun tmp => c10619 m tmp p4014)
  have n3115 : ¬ m.v 42 = m.v 213 := (fun tmp => neg_eq_left tmp n3108)
  have n3161 : ¬ m.v 41 = m.v 213 := (fun tmp => neg_eq_left tmp n3154)
  have p3131 : m.v 51 = m.v 204 := Classical.byContradiction (fun tmp => c324590 m n1528 tmp n3161 n3115 n4019 n3146 n3100 n3284 n6538 p726 n472 n4034 n3299 n6553 n724 n3315 n424)
  have p3124 : m.v 51 ≤ m.v 204 := Classical.byContradiction (fun tmp => neg_eq_left p3131 tmp)
  exact neg_trans p726 p3124 n1532

theorem c324612 (m : Model) : ¬ m.v 285 ≤ m.v 193 → ¬ m.v 42 = m.v 195 → ¬ m.v 24 = m.v 193 → ¬ 1 < m.q 1014 → ¬ m.q 1014 = 1 → False := by
  intro n1407 n2901 n3636 n584 n1103
  have n5246 : ¬ m.v 105 = m.v 193 := (fun tmp => c324578 m tmp n584 n1103)
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c2361 m n584 tmp n1103)
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => c2392 m p1102 tmp)
  have p1115 : m.v 114 ≤ m.v 112 := Classical.byContradiction (fun tmp => neg_total n1116 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2042 m tmp n584)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c1915 m tmp n425)
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c1920 m p905 tmp)
  have n4762 : ¬ m.v 112 ≤ m.v 195 := (fun tmp => neg_trans p1115 tmp n908)
  have n4770 : ¬ m.v 112 = m.v 195 := (fun tmp => neg_eq_left tmp n4762)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c1252 m p582 tmp)
  have n6140 : ¬ m.v 22 ≤ m.v 33 := (fun tmp => c281880 m tmp n596)
  have n3612 : ¬ m.v 22 ≤ m.v 195 := (fun tmp => c307363 m tmp n6140)
  have n3620 : ¬ m.v 22 = m.v 195 := (fun tmp => neg_eq_left tmp n3612)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1226 m tmp n584)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c885 m tmp n426)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c892 m p423 tmp)
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c1248 m p582 tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have n2968 : ¬ m.v 31 ≤ m.v 204 := (fun tmp => neg_trans p593 tmp n428)
  have n2976 : ¬ m.v 31 = m.v 204 := (fun tmp => neg_eq_left tmp n2968)
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c2041 m tmp n584)
  have n964 : ¬ m.v 123 ≤ m.v 204 := (fun tmp => c2048 m p961 tmp)
  have p963 : m.v 204 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n964 tmp)
  have n1114 : ¬ m.v 112 ≤ m.v 123 := (fun tmp => c2388 m p1102 tmp)
  have n4578 : ¬ m.v 112 ≤ m.v 204 := (fun tmp => neg_trans tmp p963 n1114)
  have n4586 : ¬ m.v 112 = m.v 204 := (fun tmp => neg_eq_left tmp n4578)
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c2052 m p961 tmp)
  have n3597 : ¬ m.v 21 ≤ m.v 204 := (fun tmp => c311245 m tmp n966)
  have n3605 : ¬ m.v 21 = m.v 204 := (fun tmp => neg_eq_left tmp n3597)
  have n3152 : ¬ m.v 31 ≤ m.v 195 := (fun tmp => c308395 m tmp n596)
  have n3160 : ¬ m.v 31 = m.v 195 := (fun tmp => neg_eq_left tmp n3152)
  have n6139 : ¬ m.v 22 = m.v 33 := (fun tmp => neg_eq_left tmp n6140)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have n6125 : ¬ m.v 21 ≤ m.v 42 := (fun tmp => c308647 m tmp n592)
  have n6124 : ¬ m.v 21 = m.v 42 := (fun tmp => neg_eq_left tmp n6125)
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c1240 m p582 tmp)
  have n2953 : ¬ m.v 22 ≤ m.v 285 := (fun tmp => c281902 m tmp n590)
  have n2961 : ¬ m.v 22 = m.v 285 := (fun tmp => neg_eq_left tmp n2953)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n3137 : ¬ m.v 21 ≤ m.v 285 := (fun tmp => c308664 m tmp n588)
  have n3145 : ¬ m.v 21 = m.v 285 := (fun tmp => neg_eq_left tmp n3137)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1224 m p582 tmp)
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c324564 m tmp n583)
  have n2870 : ¬ m.v 24 = m.v 285 := (fun tmp => neg_eq_left tmp n2863)
  have n1108 : ¬ m.v 114 ≤ m.v 285 := (fun tmp => c2376 m p1102 tmp)
  have p1107 : m.v 285 ≤ m.v 114 := Classical.byContradiction (fun tmp => neg_total n1108 tmp)
  have n1106 : ¬ m.v 123 ≤ m.v 285 := (fun tmp => c2372 m p1102 tmp)
  have p1105 : m.v 285 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n1106 tmp)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c882 m p423 tmp)
  have p587 : m.v 285 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n588 tmp)
  have n586 : ¬ m.v 42 ≤ m.v 285 := (fun tmp => c1232 m p582 tmp)
  have p585 : m.v 285 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n586 tmp)
  have n2885 : ¬ m.v 33 = m.v 204 := (fun tmp => c305191 m tmp n583)
  have p1408 : m.v 193 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1407)
  have n4778 : ¬ m.v 114 ≤ m.v 193 := (fun tmp => neg_trans p1107 tmp n1407)
  have n2984 : ¬ m.v 42 ≤ m.v 193 := (fun tmp => neg_trans p585 tmp n1407)
  have n3168 : ¬ m.v 33 ≤ m.v 193 := (fun tmp => neg_trans p587 tmp n1407)
  have n4594 : ¬ m.v 123 ≤ m.v 193 := (fun tmp => neg_trans p1105 tmp n1407)
  have p4595 : m.v 193 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_trans p1408 p1105 tmp)
  have n4786 : ¬ m.v 114 = m.v 193 := (fun tmp => neg_eq_left tmp n4778)
  have n2992 : ¬ m.v 42 = m.v 193 := (fun tmp => neg_eq_left tmp n2984)
  have n3176 : ¬ m.v 33 = m.v 193 := (fun tmp => neg_eq_left tmp n3168)
  have n4602 : ¬ m.v 123 = m.v 193 := (fun tmp => neg_eq_left tmp n4594)
  have p6166 : m.v 105 = m.v 112 := Classical.byContradiction (fun tmp => c324558 m n4786 tmp n4586 n4770 p4595 n5246 n1103 n4602 p1105)
  have p6154 : m.v 24 = m.v 31 := Classical.byContradiction (fun tmp => c305379 m n2901 n2992 tmp n583 n3176 n424 n2961 n2976 n2870 n3145 n2885 n3160 n3620 n3605 n6124 n6139 n3636)
  exact c17180 m p6154 p6166

theorem c324614 (m : Model) : m.v 33 = m.v 193 → ¬ m.v 42 = m.v 103 → ¬ 1 < m.q 1014 → False := by
  intro p3176 n2072 n584
  have n3166 : ¬ m.v 103 ≤ m.v 15 := (fun tmp => c305312 m p3176 tmp)
  have p2980 : m.v 15 = m.v 102 := Classical.byContradiction (fun tmp => c324579 m p3176 n2072 tmp n584)
  have n2982 : ¬ m.v 102 ≤ m.v 15 := (fun tmp => c285513 m tmp n3166)
  exact neg_eq_right p2980 n2982

theorem c324615 (m : Model) : m.v 42 = m.v 193 → ¬ m.v 104 ≤ m.v 193 → ¬ m.v 14 ≤ m.v 24 → ¬ m.v 23 ≤ m.v 24 → ¬ m.v 41 = m.v 112 → ¬ m.v 41 = m.v 103 → m.v 195 ≤ m.v 51 → ¬ m.v 41 = m.v 113 → ¬ m.v 15 = m.v 21 → m.v 193 ≤ m.v 105 → ¬ 1 < m.q 1016 → ¬ 1 < m.q 1014 → False := by
  intro p2992 n5192 n4898 n486 n2256 n2026 p2941 n2210 n4590 p5239 n614 n584
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c1294 m tmp n614)
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c958 m tmp n458)
  have p223 : m.q 125 < 1 := Classical.byContradiction (fun tmp => c459 m tmp n225)
  have n228 : ¬ m.v 44 ≤ m.v 125 := (fun tmp => c464 m p223 tmp)
  have p227 : m.v 125 ≤ m.v 44 := Classical.byContradiction (fun tmp => neg_total n228 tmp)
  have p737 : m.v 41 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324611 m tmp n584)
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c1554 m tmp p737)
  have p646 : 1 < m.q 376 := Classical.byContradiction (fun tmp => c1531 m n723 tmp)
  have p662 : 1 < m.q 377 := Classical.byContradiction (fun tmp => c1566 m p646 tmp)
  have n762 : ¬ m.v 53 ≤ m.v 44 := (fun tmp => c1611 m p662 tmp)
  have p763 : m.v 44 ≤ m.v 53 := Classical.byContradiction (fun tmp => neg_total tmp n762)
  have p2439 : m.v 125 ≤ m.v 53 := Classical.byContradiction (fun tmp => neg_trans p227 p763 tmp)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1226 m tmp n584)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c886 m tmp n426)
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c391 m tmp n193)
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c398 m p191 tmp)
  have p195 : m.v 123 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have p733 : m.v 42 ≤ m.v 51 := Classical.byContradiction (fun tmp => c324596 m tmp n723)
  have p2435 : m.v 123 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_trans p195 p733 tmp)
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c2042 m tmp n584)
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c1915 m tmp n425)
  have n910 : ¬ m.v 105 ≤ m.v 195 := (fun tmp => c1924 m p905 tmp)
  have p909 : m.v 195 ≤ m.v 105 := Classical.byContradiction (fun tmp => neg_total n910 tmp)
  have p2984 : m.v 42 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_eq_left p2992 tmp)
  have n2980 : ¬ m.v 15 = m.v 102 := (fun tmp => c7520 m tmp p2992)
  have p2938 : m.v 41 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_trans p737 p2984 tmp)
  have n4544 : ¬ m.v 14 = m.v 21 := (fun tmp => c324605 m tmp p2938 p662 p5239 n614 p909)
  have n2934 : ¬ m.v 14 = m.v 102 := (fun tmp => c324592 m tmp p2941 p2938)
  have n1973 : ¬ m.v 104 ≤ m.v 41 := (fun tmp => neg_trans tmp p2938 n5192)
  have n3119 : ¬ m.v 14 ≤ m.v 103 := (fun tmp => c305093 m tmp n4544 n4590 n2980 n4898 n584)
  have n1980 : ¬ m.v 41 = m.v 104 := (fun tmp => neg_eq_right tmp n1973)
  have n2292 : ¬ m.v 102 ≤ m.v 24 := (fun tmp => c305099 m tmp n3119 n2210 n2256 n1980 n2026 n486 p2435)
  have n2246 : ¬ m.v 102 ≤ m.v 23 := (fun tmp => c305238 m tmp n2026 n2256 n1980 n2210 p2439)
  have p1935 : m.v 33 = m.v 105 := Classical.byContradiction (fun tmp => c305086 m n2292 n4590 tmp n2980 n584)
  have p1934 : m.v 32 = m.v 104 := Classical.byContradiction (fun tmp => c305264 m n2246 n4544 n2934 tmp)
  exact c4304 m p1934 p1935

theorem c324627 (m : Model) : m.v 32 = m.v 193 → m.v 103 ≤ m.v 14 → m.v 204 ≤ m.v 51 → False := by
  intro p3130 p3120 p3125
  have n3121 : ¬ m.outer 203 := (fun tmp => c7902 m p3130 tmp p3120)
  exact c7905 m p3130 n3121 p3125

theorem c324630 (m : Model) : m.q 1014 = 1 → 1 < m.q 1104 → False := by
  intro p1103 p725
  have n1250 : ¬ m.v 123 ≤ m.v 122 := (fun tmp => c2693 m p725 tmp)
  have n5378 : ¬ m.v 123 ≤ m.v 284 := (fun tmp => c288864 m tmp n1250)
  have n5470 : ¬ m.v 125 ≤ m.v 284 := (fun tmp => c312874 m tmp n5378)
  have n5477 : ¬ m.v 125 = m.v 284 := (fun tmp => neg_eq_left tmp n5470)
  have n1248 : ¬ m.v 132 ≤ m.v 122 := (fun tmp => c2689 m p725 tmp)
  have n5240 : ¬ m.v 132 ≤ m.v 284 := (fun tmp => c289313 m tmp n1248)
  have n5332 : ¬ m.v 134 ≤ m.v 284 := (fun tmp => c313765 m tmp n5240)
  have n5339 : ¬ m.v 134 = m.v 284 := (fun tmp => neg_eq_left tmp n5332)
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c2672 m p725 tmp)
  have n1265 : ¬ m.v 124 ≤ m.v 122 := (fun tmp => c2727 m p740 tmp)
  have n5424 : ¬ m.v 124 ≤ m.v 284 := (fun tmp => c289011 m tmp n1265)
  have n5431 : ¬ m.v 124 = m.v 284 := (fun tmp => neg_eq_left tmp n5424)
  have n1263 : ¬ m.v 133 ≤ m.v 122 := (fun tmp => c2723 m p740 tmp)
  have n5286 : ¬ m.v 133 ≤ m.v 284 := (fun tmp => c289462 m tmp n1263)
  have n5293 : ¬ m.v 133 = m.v 284 := (fun tmp => neg_eq_left tmp n5286)
  have p770 : 1 < m.q 1114 := Classical.byContradiction (fun tmp => c2704 m p740 tmp)
  have n1295 : ¬ m.v 124 ≤ m.v 123 := (fun tmp => c2793 m p770 tmp)
  have n1261 : ¬ m.v 133 ≤ m.v 124 := (fun tmp => c2719 m p740 tmp)
  have p1262 : m.v 124 ≤ m.v 133 := Classical.byContradiction (fun tmp => neg_total tmp n1261)
  have n7477 : ¬ m.v 133 ≤ m.v 123 := (fun tmp => neg_trans p1262 tmp n1295)
  have p1296 : m.v 123 ≤ m.v 124 := Classical.byContradiction (fun tmp => neg_total tmp n1295)
  have p755 : 1 < m.q 1106 := Classical.byContradiction (fun tmp => c2706 m p740 tmp)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c2733 m p755 tmp)
  have n1246 : ¬ m.v 132 ≤ m.v 123 := (fun tmp => c2685 m p725 tmp)
  have n7523 : ¬ m.v 134 ≤ m.v 123 := (fun tmp => c313755 m n1246 tmp)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c2699 m p740 tmp)
  have n1102 : ¬ m.q 1014 < 1 := (fun tmp => c2364 m tmp p1103)
  have p1106 : m.v 123 ≤ m.v 285 := Classical.byContradiction (fun tmp => c2373 m p1103 tmp)
  have p1105 : m.v 285 ≤ m.v 123 := Classical.byContradiction (fun tmp => c2374 m p1103 tmp)
  have p1108 : m.v 114 ≤ m.v 285 := Classical.byContradiction (fun tmp => c2377 m p1103 tmp)
  have p1110 : m.v 112 ≤ m.v 285 := Classical.byContradiction (fun tmp => c2381 m p1103 tmp)
  have p1114 : m.v 112 ≤ m.v 123 := Classical.byContradiction (fun tmp => c2389 m p1103 tmp)
  have p629 : 1 < m.q 1023 := Classical.byContradiction (fun tmp => c2367 m n1102 tmp)
  have p599 : 1 < m.q 1015 := Classical.byContradiction (fun tmp => c2369 m n1102 tmp)
  have p5500 : m.v 123 ≤ m.v 286 := Classical.byContradiction (fun tmp => c288869 m p1106 tmp)
  have p5546 : m.v 123 ≤ m.v 287 := Classical.byContradiction (fun tmp => c288870 m p1106 tmp)
  have p5178 : m.v 123 ≤ m.v 294 := Classical.byContradiction (fun tmp => c313009 m tmp p1106)
  have n5363 : ¬ m.v 285 ≤ m.v 122 := (fun tmp => neg_trans p1106 tmp n1250)
  have p5563 : m.v 285 ≤ m.v 125 := Classical.byContradiction (fun tmp => c321266 m p1105 tmp)
  have p5517 : m.v 285 ≤ m.v 124 := Classical.byContradiction (fun tmp => neg_trans p1105 p1296 tmp)
  have p5163 : m.v 114 ≤ m.v 375 := Classical.byContradiction (fun tmp => c312340 m p1108 tmp)
  have n5639 : ¬ m.v 285 ≤ m.v 113 := (fun tmp => c287044 m p1110 tmp)
  have n1139 : ¬ m.v 287 ≤ m.v 112 := (fun tmp => c295217 m tmp p1110)
  have n5670 : ¬ m.v 295 ≤ m.v 112 := (fun tmp => c296344 m tmp p1110)
  have n5716 : ¬ m.v 296 ≤ m.v 112 := (fun tmp => c297015 m tmp p1110)
  have n5394 : ¬ m.v 376 ≤ m.v 112 := (fun tmp => c299582 m tmp p1110)
  have n5440 : ¬ m.v 377 ≤ m.v 112 := (fun tmp => c300191 m tmp p1110)
  have n7017 : ¬ m.v 123 ≤ m.v 113 := (fun tmp => c286976 m p1114 tmp)
  have n7048 : ¬ m.v 133 ≤ m.v 112 := (fun tmp => neg_trans tmp p1114 n7477)
  have n7094 : ¬ m.v 134 ≤ m.v 112 := (fun tmp => neg_trans tmp p1114 n7523)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have n1118 : ¬ m.q 1015 = 1 := (fun tmp => c2397 m p599 tmp)
  have p614 : 1 < m.q 1016 := Classical.byContradiction (fun tmp => c2404 m p599 tmp)
  have n1130 : ¬ m.v 115 ≤ m.v 112 := (fun tmp => c2425 m p599 tmp)
  have n5685 : ¬ m.v 286 ≤ m.v 113 := (fun tmp => neg_trans p5500 tmp n7017)
  have n5409 : ¬ m.v 286 ≤ m.v 122 := (fun tmp => neg_trans p5500 tmp n1250)
  have n5455 : ¬ m.v 287 ≤ m.v 122 := (fun tmp => neg_trans p5546 tmp n1250)
  have n5731 : ¬ m.v 287 ≤ m.v 113 := (fun tmp => neg_trans p5546 tmp n7017)
  have n5186 : ¬ m.v 124 = m.v 295 := (fun tmp => c14172 m tmp p5178)
  have n5187 : ¬ m.v 125 = m.v 296 := (fun tmp => c14178 m tmp p5178)
  have n5271 : ¬ m.v 295 ≤ m.v 122 := (fun tmp => c294049 m tmp n5363)
  have n5317 : ¬ m.v 296 ≤ m.v 122 := (fun tmp => c294084 m tmp n5363)
  have n5171 : ¬ m.v 115 = m.v 376 := (fun tmp => c14132 m tmp p5163)
  have n5172 : ¬ m.v 116 = m.v 377 := (fun tmp => c14138 m tmp p5163)
  have n5256 : ¬ m.v 376 ≤ m.v 113 := (fun tmp => c294223 m tmp n5639)
  have n5302 : ¬ m.v 377 ≤ m.v 113 := (fun tmp => c294254 m tmp n5639)
  have n7063 : ¬ m.v 124 ≤ m.v 113 := (fun tmp => neg_trans p5517 tmp n5639)
  have n7109 : ¬ m.v 125 ≤ m.v 113 := (fun tmp => neg_trans p5563 tmp n5639)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2448 m tmp n1139)
  have n5676 : ¬ m.v 112 = m.v 295 := (fun tmp => neg_eq_right tmp n5670)
  have n5722 : ¬ m.v 112 = m.v 296 := (fun tmp => neg_eq_right tmp n5716)
  have n5400 : ¬ m.v 112 = m.v 376 := (fun tmp => neg_eq_right tmp n5394)
  have n5446 : ¬ m.v 112 = m.v 377 := (fun tmp => neg_eq_right tmp n5440)
  have n7055 : ¬ m.v 112 = m.v 133 := (fun tmp => neg_eq_right tmp n7048)
  have n7101 : ¬ m.v 112 = m.v 134 := (fun tmp => neg_eq_right tmp n7094)
  have n1163 : ¬ m.q 1024 = 1 := (fun tmp => c2497 m p645 tmp)
  have n1145 : ¬ m.v 116 ≤ m.v 112 := (fun tmp => c2457 m p614 tmp)
  have n7078 : ¬ m.v 115 ≤ m.v 122 := (fun tmp => c287946 m tmp n1130)
  have n5700 : ¬ m.v 115 ≤ m.v 284 := (fun tmp => c287976 m tmp n1130)
  have n5691 : ¬ m.v 113 = m.v 286 := (fun tmp => neg_eq_right tmp n5685)
  have n5415 : ¬ m.v 122 = m.v 286 := (fun tmp => neg_eq_right tmp n5409)
  have n5461 : ¬ m.v 122 = m.v 287 := (fun tmp => neg_eq_right tmp n5455)
  have n5737 : ¬ m.v 113 = m.v 287 := (fun tmp => neg_eq_right tmp n5731)
  have n5277 : ¬ m.v 122 = m.v 295 := (fun tmp => neg_eq_right tmp n5271)
  have n5323 : ¬ m.v 122 = m.v 296 := (fun tmp => neg_eq_right tmp n5317)
  have n5262 : ¬ m.v 113 = m.v 376 := (fun tmp => neg_eq_right tmp n5256)
  have n5308 : ¬ m.v 113 = m.v 377 := (fun tmp => neg_eq_right tmp n5302)
  have n7070 : ¬ m.v 113 = m.v 124 := (fun tmp => neg_eq_right tmp n7063)
  have n7116 : ¬ m.v 113 = m.v 125 := (fun tmp => neg_eq_right tmp n7109)
  have n7124 : ¬ m.v 116 ≤ m.v 122 := (fun tmp => c288096 m tmp n1145)
  have n5746 : ¬ m.v 116 ≤ m.v 284 := (fun tmp => c288126 m tmp n1145)
  have n7086 : ¬ m.v 115 = m.v 122 := (fun tmp => neg_eq_left tmp n7078)
  have n5707 : ¬ m.v 115 = m.v 284 := (fun tmp => neg_eq_left tmp n5700)
  have n7132 : ¬ m.v 116 = m.v 122 := (fun tmp => neg_eq_left tmp n7124)
  have n5753 : ¬ m.v 116 = m.v 284 := (fun tmp => neg_eq_left tmp n5746)
  have p5202 : m.v 133 = m.v 286 := Classical.byContradiction (fun tmp => c277382 m n1118 n1163 n1253 n5171 n5186 tmp n5262 n5277 n5293 n5400 n5415 n5431 n5676 n5691 n5707 n7055 n7070 n7086)
  have p5203 : m.v 134 = m.v 287 := Classical.byContradiction (fun tmp => c305408 m n5461 n5187 n1268 n5753 n7132 n5308 n5323 n5339 tmp n5446 n5477 n5722 n5172 n1133 n5737 n7116 n7101)
  exact c14249 m p5202 p5203

theorem c324631 (m : Model) : ¬ 1 < m.q 1014 → m.q 1742 = 1 → False := by
  intro n584 p1388
  have p1390 : m.v 203 ≤ m.v 284 := Classical.byContradiction (fun tmp => c2997 m p1388 tmp)
  have p1535 : m.v 203 ≤ m.v 375 := Classical.byContradiction (fun tmp => c316966 m p1390 tmp)
  have n1387 : ¬ m.q 1742 < 1 := (fun tmp => c2992 m tmp p1388)
  have p1104 : 1 < m.q 1743 := Classical.byContradiction (fun tmp => c2993 m n1387 tmp)
  have p1149 : 1 < m.q 1752 := Classical.byContradiction (fun tmp => c3024 m p1104 tmp)
  have p1239 : 1 < m.q 1833 := Classical.byContradiction (fun tmp => c3118 m p1149 tmp)
  have n1530 : ¬ m.v 375 ≤ m.v 213 := (fun tmp => c3313 m p1239 tmp)
  have p1531 : m.v 213 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_total tmp n1530)
  have n1534 : ¬ m.v 375 ≤ m.v 203 := (fun tmp => c322000 m p1390 tmp)
  have n1528 : ¬ m.q 1833 = 1 := (fun tmp => c3324 m tmp n1534)
  have n1403 : ¬ m.v 285 ≤ m.v 204 := (fun tmp => c3027 m p1104 tmp)
  have p1404 : m.v 204 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1403)
  have p1533 : m.v 204 ≤ m.v 375 := Classical.byContradiction (fun tmp => c317366 m tmp p1404)
  have p737 : m.v 41 ≤ m.v 42 := Classical.byContradiction (fun tmp => c304926 m tmp p1531 p1533 p1535 n1528)
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c1554 m tmp p737)
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c1529 m n723 tmp)
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c324630 m tmp p725)
  have n1405 : ¬ m.v 285 ≤ m.v 195 := (fun tmp => c3031 m p1104 tmp)
  have p1406 : m.v 195 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1405)
  have p1398 : m.v 193 ≤ m.v 203 := Classical.byContradiction (fun tmp => c3013 m p1388 tmp)
  have n3628 : ¬ m.v 24 ≤ m.v 193 := (fun tmp => c307858 m tmp p1398)
  have n3636 : ¬ m.v 24 = m.v 193 := (fun tmp => neg_eq_left tmp n3628)
  have p1394 : m.v 193 ≤ m.v 284 := Classical.byContradiction (fun tmp => c3005 m p1388 tmp)
  have n1407 : ¬ m.v 285 ≤ m.v 193 := (fun tmp => c321277 m p1394 tmp)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1225 m tmp n584)
  have p2901 : m.v 42 = m.v 195 := Classical.byContradiction (fun tmp => c324612 m n1407 tmp n3636 n584 n1103)
  have n586 : ¬ m.v 42 ≤ m.v 285 := (fun tmp => c1232 m p582 tmp)
  have p2894 : m.v 42 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_eq_left p2901 tmp)
  exact neg_trans p2894 p1406 n586

theorem c324632 (m : Model) : m.q 1742 = 1 → False := by
  intro p1388
  have n1387 : ¬ m.q 1742 < 1 := (fun tmp => c2992 m tmp p1388)
  have p1390 : m.v 203 ≤ m.v 284 := Classical.byContradiction (fun tmp => c2997 m p1388 tmp)
  have p1104 : 1 < m.q 1743 := Classical.byContradiction (fun tmp => c2993 m n1387 tmp)
  have p1535 : m.v 203 ≤ m.v 375 := Classical.byContradiction (fun tmp => c316966 m p1390 tmp)
  have n1534 : ¬ m.v 375 ≤ m.v 203 := (fun tmp => c322000 m p1390 tmp)
  have p1149 : 1 < m.q 1752 := Classical.byContradiction (fun tmp => c3024 m p1104 tmp)
  have n1403 : ¬ m.v 285 ≤ m.v 204 := (fun tmp => c3027 m p1104 tmp)
  have n1528 : ¬ m.q 1833 = 1 := (fun tmp => c3324 m tmp n1534)
  have p1239 : 1 < m.q 1833 := Classical.byContradiction (fun tmp => c3118 m p1149 tmp)
  have p1404 : m.v 204 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1403)
  have n1530 : ¬ m.v 375 ≤ m.v 213 := (fun tmp => c3313 m p1239 tmp)
  have p1533 : m.v 204 ≤ m.v 375 := Classical.byContradiction (fun tmp => c317366 m tmp p1404)
  have p1531 : m.v 213 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_total tmp n1530)
  have p737 : m.v 41 ≤ m.v 42 := Classical.byContradiction (fun tmp => c304926 m tmp p1531 p1533 p1535 n1528)
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c1554 m tmp p737)
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c1529 m n723 tmp)
  have n1238 : ¬ m.q 1104 = 1 := (fun tmp => c2667 m p725 tmp)
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c2672 m p725 tmp)
  have n1246 : ¬ m.v 132 ≤ m.v 123 := (fun tmp => c2685 m p725 tmp)
  have n1248 : ¬ m.v 132 ≤ m.v 122 := (fun tmp => c2689 m p725 tmp)
  have n1250 : ¬ m.v 123 ≤ m.v 122 := (fun tmp => c2693 m p725 tmp)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c2699 m p740 tmp)
  have p770 : 1 < m.q 1114 := Classical.byContradiction (fun tmp => c2704 m p740 tmp)
  have n1261 : ¬ m.v 133 ≤ m.v 124 := (fun tmp => c2719 m p740 tmp)
  have n1263 : ¬ m.v 133 ≤ m.v 122 := (fun tmp => c2723 m p740 tmp)
  have n1265 : ¬ m.v 124 ≤ m.v 122 := (fun tmp => c2727 m p740 tmp)
  have p1247 : m.v 123 ≤ m.v 132 := Classical.byContradiction (fun tmp => neg_total tmp n1246)
  have p1249 : m.v 122 ≤ m.v 132 := Classical.byContradiction (fun tmp => neg_total tmp n1248)
  have n5240 : ¬ m.v 132 ≤ m.v 284 := (fun tmp => c289313 m tmp n1248)
  have p1251 : m.v 122 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total tmp n1250)
  have n5378 : ¬ m.v 123 ≤ m.v 284 := (fun tmp => c288864 m tmp n1250)
  have n1295 : ¬ m.v 124 ≤ m.v 123 := (fun tmp => c2793 m p770 tmp)
  have p1262 : m.v 124 ≤ m.v 133 := Classical.byContradiction (fun tmp => neg_total tmp n1261)
  have n5286 : ¬ m.v 133 ≤ m.v 284 := (fun tmp => c289462 m tmp n1263)
  have p1266 : m.v 122 ≤ m.v 124 := Classical.byContradiction (fun tmp => neg_total tmp n1265)
  have n5424 : ¬ m.v 124 ≤ m.v 284 := (fun tmp => c289011 m tmp n1265)
  have n5247 : ¬ m.v 132 = m.v 284 := (fun tmp => neg_eq_left tmp n5240)
  have n5385 : ¬ m.v 123 = m.v 284 := (fun tmp => neg_eq_left tmp n5378)
  have p1296 : m.v 123 ≤ m.v 124 := Classical.byContradiction (fun tmp => neg_total tmp n1295)
  have p7476 : m.v 123 ≤ m.v 133 := Classical.byContradiction (fun tmp => neg_trans p1296 p1262 tmp)
  have n5293 : ¬ m.v 133 = m.v 284 := (fun tmp => neg_eq_left tmp n5286)
  have n5431 : ¬ m.v 124 = m.v 284 := (fun tmp => neg_eq_left tmp n5424)
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c324630 m tmp p725)
  have p584 : 1 < m.q 1014 := Classical.byContradiction (fun tmp => c324631 m tmp p1388)
  have p629 : 1 < m.q 1023 := Classical.byContradiction (fun tmp => c2368 m p584 tmp)
  have p599 : 1 < m.q 1015 := Classical.byContradiction (fun tmp => c2370 m p584 tmp)
  have n1105 : ¬ m.v 285 ≤ m.v 123 := (fun tmp => c2371 m p584 tmp)
  have n1107 : ¬ m.v 285 ≤ m.v 114 := (fun tmp => c2375 m p584 tmp)
  have n1109 : ¬ m.v 285 ≤ m.v 112 := (fun tmp => c2379 m p584 tmp)
  have n1113 : ¬ m.v 123 ≤ m.v 112 := (fun tmp => c2387 m p584 tmp)
  have n1115 : ¬ m.v 114 ≤ m.v 112 := (fun tmp => c2391 m p584 tmp)
  have n1148 : ¬ m.q 1023 = 1 := (fun tmp => c2463 m p629 tmp)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have n1150 : ¬ m.v 294 ≤ m.v 132 := (fun tmp => c2471 m p629 tmp)
  have n1154 : ¬ m.v 294 ≤ m.v 113 := (fun tmp => c2479 m p629 tmp)
  have n1118 : ¬ m.q 1015 = 1 := (fun tmp => c2397 m p599 tmp)
  have n1120 : ¬ m.v 286 ≤ m.v 124 := (fun tmp => c2405 m p599 tmp)
  have n1122 : ¬ m.v 286 ≤ m.v 115 := (fun tmp => c2409 m p599 tmp)
  have n1124 : ¬ m.v 286 ≤ m.v 112 := (fun tmp => c2413 m p599 tmp)
  have n1128 : ¬ m.v 124 ≤ m.v 112 := (fun tmp => c2421 m p599 tmp)
  have n1130 : ¬ m.v 115 ≤ m.v 112 := (fun tmp => c2425 m p599 tmp)
  have n5179 : ¬ m.v 294 ≤ m.v 123 := (fun tmp => c321332 m tmp n1105)
  have n5363 : ¬ m.v 285 ≤ m.v 122 := (fun tmp => neg_trans tmp p1251 n1105)
  have n5164 : ¬ m.v 375 ≤ m.v 114 := (fun tmp => c321364 m n1107 tmp)
  have n5639 : ¬ m.v 285 ≤ m.v 113 := (fun tmp => c293877 m tmp n1109)
  have n5670 : ¬ m.v 295 ≤ m.v 112 := (fun tmp => c294044 m tmp n1109)
  have n5394 : ¬ m.v 376 ≤ m.v 112 := (fun tmp => c294222 m tmp n1109)
  have n5348 : ¬ m.v 375 ≤ m.v 112 := (fun tmp => c321362 m tmp n1109)
  have n5624 : ¬ m.v 294 ≤ m.v 112 := (fun tmp => c321326 m tmp n1109)
  have n7017 : ¬ m.v 123 ≤ m.v 113 := (fun tmp => c288820 m tmp n1113)
  have n7048 : ¬ m.v 133 ≤ m.v 112 := (fun tmp => neg_trans p7476 tmp n1113)
  have n7002 : ¬ m.v 132 ≤ m.v 112 := (fun tmp => neg_trans p1247 tmp n1113)
  have n7032 : ¬ m.v 114 ≤ m.v 122 := (fun tmp => c287799 m tmp n1115)
  have n5654 : ¬ m.v 114 ≤ m.v 284 := (fun tmp => c287829 m tmp n1115)
  have n1163 : ¬ m.q 1024 = 1 := (fun tmp => c2497 m p645 tmp)
  have n5225 : ¬ m.v 294 ≤ m.v 122 := (fun tmp => neg_trans tmp p1249 n1150)
  have n5256 : ¬ m.v 376 ≤ m.v 113 := (fun tmp => c296017 m tmp n1154)
  have n5210 : ¬ m.v 375 ≤ m.v 113 := (fun tmp => c321595 m tmp n1154)
  have n5181 : ¬ m.v 295 ≤ m.v 124 := (fun tmp => c294687 m tmp n1120)
  have n5409 : ¬ m.v 286 ≤ m.v 122 := (fun tmp => neg_trans tmp p1266 n1120)
  have n5166 : ¬ m.v 376 ≤ m.v 115 := (fun tmp => c294876 m tmp n1122)
  have n5685 : ¬ m.v 286 ≤ m.v 113 := (fun tmp => c294539 m tmp n1124)
  have n7063 : ¬ m.v 124 ≤ m.v 113 := (fun tmp => c288967 m tmp n1128)
  have n7078 : ¬ m.v 115 ≤ m.v 122 := (fun tmp => c287946 m tmp n1130)
  have n5700 : ¬ m.v 115 ≤ m.v 284 := (fun tmp => c287976 m tmp n1130)
  have n5185 : ¬ m.v 123 = m.v 294 := (fun tmp => neg_eq_right tmp n5179)
  have n5369 : ¬ m.v 122 = m.v 285 := (fun tmp => neg_eq_right tmp n5363)
  have n5271 : ¬ m.v 295 ≤ m.v 122 := (fun tmp => c294049 m tmp n5363)
  have n5170 : ¬ m.v 114 = m.v 375 := (fun tmp => neg_eq_right tmp n5164)
  have n5645 : ¬ m.v 113 = m.v 285 := (fun tmp => neg_eq_right tmp n5639)
  have n5676 : ¬ m.v 112 = m.v 295 := (fun tmp => neg_eq_right tmp n5670)
  have n5400 : ¬ m.v 112 = m.v 376 := (fun tmp => neg_eq_right tmp n5394)
  have n5354 : ¬ m.v 112 = m.v 375 := (fun tmp => neg_eq_right tmp n5348)
  have n5630 : ¬ m.v 112 = m.v 294 := (fun tmp => neg_eq_right tmp n5624)
  have n7024 : ¬ m.v 113 = m.v 123 := (fun tmp => neg_eq_right tmp n7017)
  have n7055 : ¬ m.v 112 = m.v 133 := (fun tmp => neg_eq_right tmp n7048)
  have n7009 : ¬ m.v 112 = m.v 132 := (fun tmp => neg_eq_right tmp n7002)
  have n7040 : ¬ m.v 114 = m.v 122 := (fun tmp => neg_eq_left tmp n7032)
  have n5661 : ¬ m.v 114 = m.v 284 := (fun tmp => neg_eq_left tmp n5654)
  have n5231 : ¬ m.v 122 = m.v 294 := (fun tmp => neg_eq_right tmp n5225)
  have n5262 : ¬ m.v 113 = m.v 376 := (fun tmp => neg_eq_right tmp n5256)
  have n5216 : ¬ m.v 113 = m.v 375 := (fun tmp => neg_eq_right tmp n5210)
  have n5186 : ¬ m.v 124 = m.v 295 := (fun tmp => neg_eq_right tmp n5181)
  have n5415 : ¬ m.v 122 = m.v 286 := (fun tmp => neg_eq_right tmp n5409)
  have n5171 : ¬ m.v 115 = m.v 376 := (fun tmp => neg_eq_right tmp n5166)
  have n5691 : ¬ m.v 113 = m.v 286 := (fun tmp => neg_eq_right tmp n5685)
  have n7070 : ¬ m.v 113 = m.v 124 := (fun tmp => neg_eq_right tmp n7063)
  have n7086 : ¬ m.v 115 = m.v 122 := (fun tmp => neg_eq_left tmp n7078)
  have n5707 : ¬ m.v 115 = m.v 284 := (fun tmp => neg_eq_left tmp n5700)
  have n5277 : ¬ m.v 122 = m.v 295 := (fun tmp => neg_eq_right tmp n5271)
  have p5201 : m.v 132 = m.v 285 := Classical.byContradiction (fun tmp => c305407 m n5185 n5369 n1238 n1103 n1148 n7040 n5645 n5170 n5247 n5216 n5231 n7009 tmp n5354 n5630 n5661 n7024 n5385)
  have p5202 : m.v 133 = m.v 286 := Classical.byContradiction (fun tmp => c277382 m n1118 n1163 n1253 n5171 n5186 tmp n5262 n5277 n5293 n5400 n5415 n5431 n5676 n5691 n5707 n7055 n7070 n7086)
  exact c14247 m p5201 p5202

theorem c324633 (m : Model) : ¬ m.q 1742 < 1 → False := by
  intro n1387
  have n1388 : ¬ m.q 1742 = 1 := (fun tmp => c324632 m tmp)
  exact c305325 m n1387 n1388

theorem c324634 (m : Model) : m.v 203 ≤ m.v 284 → False := by
  intro p1390
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c324633 m tmp)
  exact c2996 m p1387 p1390

theorem c324635 (m : Model) : m.v 194 ≤ m.v 284 → False := by
  intro p1392
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c324633 m tmp)
  exact c3000 m p1387 p1392

theorem c324636 (m : Model) : m.v 193 ≤ m.v 284 → False := by
  intro p1394
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c324633 m tmp)
  exact c3004 m p1387 p1394

theorem c324637 (m : Model) : m.v 194 ≤ m.v 203 → False := by
  intro p1396
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c324633 m tmp)
  exact c3008 m p1387 p1396

theorem c324638 (m : Model) : m.v 193 ≤ m.v 203 → False := by
  intro p1398
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c324633 m tmp)
  exact c3012 m p1387 p1398

theorem c324639 (m : Model) : m.v 193 ≤ m.v 194 → False := by
  intro p1400
  have p1387 : m.q 1742 < 1 := Classical.byContradiction (fun tmp => c324633 m tmp)
  exact c3016 m p1387 p1400

theorem c324640 (m : Model) : ¬ m.v 284 ≤ m.v 203 → False := by
  intro n1389
  have n1390 : ¬ m.v 203 ≤ m.v 284 := (fun tmp => c324634 m tmp)
  exact neg_total n1390 n1389

theorem c324643 (m : Model) : m.v 215 ≤ m.v 284 → False := by
  intro p6252
  have n1390 : ¬ m.v 203 ≤ m.v 284 := (fun tmp => c324634 m tmp)
  exact c316892 m p6252 n1390

theorem c324644 (m : Model) : m.v 206 ≤ m.v 284 → False := by
  intro p6390
  have n1390 : ¬ m.v 203 ≤ m.v 284 := (fun tmp => c324634 m tmp)
  exact c316846 m p6390 n1390

theorem c324646 (m : Model) : ¬ m.v 284 ≤ m.v 194 → False := by
  intro n1391
  have n1392 : ¬ m.v 194 ≤ m.v 284 := (fun tmp => c324635 m tmp)
  exact neg_total n1392 n1391

theorem c324647 (m : Model) : ¬ m.v 284 ≤ m.v 193 → False := by
  intro n1393
  have n1394 : ¬ m.v 193 ≤ m.v 284 := (fun tmp => c324636 m tmp)
  exact neg_total n1394 n1393

theorem c324648 (m : Model) : ¬ m.v 203 ≤ m.v 194 → False := by
  intro n1395
  have n1396 : ¬ m.v 194 ≤ m.v 203 := (fun tmp => c324637 m tmp)
  exact neg_total n1396 n1395

theorem c324649 (m : Model) : ¬ m.v 203 ≤ m.v 193 → False := by
  intro n1397
  have n1398 : ¬ m.v 193 ≤ m.v 203 := (fun tmp => c324638 m tmp)
  exact neg_total n1398 n1397

theorem c324650 (m : Model) : ¬ m.v 194 ≤ m.v 193 → False := by
  intro n1399
  have n1400 : ¬ m.v 193 ≤ m.v 194 := (fun tmp => c324639 m tmp)
  exact neg_total n1400 n1399

theorem c324656 (m : Model) : ¬ m.v 284 ≤ m.v 51 → False := by
  intro n3631
  have p1389 : m.v 284 ≤ m.v 203 := Classical.byContradiction (fun tmp => c324640 m tmp)
  exact c321147 m n3631 p1389

theorem c324659 (m : Model) : m.v 215 = m.v 284 → False := by
  intro p6259
  have n6252 : ¬ m.v 215 ≤ m.v 284 := (fun tmp => c324643 m tmp)
  exact neg_eq_left p6259 n6252

theorem c324660 (m : Model) : m.v 206 = m.v 284 → False := by
  intro p6397
  have n6390 : ¬ m.v 206 ≤ m.v 284 := (fun tmp => c324644 m tmp)
  exact neg_eq_left p6397 n6390

theorem c324662 (m : Model) : 1 < m.q 1014 → False := by
  intro p584
  have p629 : 1 < m.q 1023 := Classical.byContradiction (fun tmp => c2368 m p584 tmp)
  have p599 : 1 < m.q 1015 := Classical.byContradiction (fun tmp => c2370 m p584 tmp)
  have n1105 : ¬ m.v 285 ≤ m.v 123 := (fun tmp => c2371 m p584 tmp)
  have n1107 : ¬ m.v 285 ≤ m.v 114 := (fun tmp => c2375 m p584 tmp)
  have n1109 : ¬ m.v 285 ≤ m.v 112 := (fun tmp => c2379 m p584 tmp)
  have n1111 : ¬ m.v 123 ≤ m.v 114 := (fun tmp => c2383 m p584 tmp)
  have n1113 : ¬ m.v 123 ≤ m.v 112 := (fun tmp => c2387 m p584 tmp)
  have n1115 : ¬ m.v 114 ≤ m.v 112 := (fun tmp => c2391 m p584 tmp)
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c2468 m p629 tmp)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have n1154 : ¬ m.v 294 ≤ m.v 113 := (fun tmp => c2479 m p629 tmp)
  have n1156 : ¬ m.v 132 ≤ m.v 114 := (fun tmp => c2483 m p629 tmp)
  have n1158 : ¬ m.v 132 ≤ m.v 113 := (fun tmp => c2487 m p629 tmp)
  have n1160 : ¬ m.v 114 ≤ m.v 113 := (fun tmp => c2491 m p629 tmp)
  have n1118 : ¬ m.q 1015 = 1 := (fun tmp => c2397 m p599 tmp)
  have p614 : 1 < m.q 1016 := Classical.byContradiction (fun tmp => c2404 m p599 tmp)
  have n1120 : ¬ m.v 286 ≤ m.v 124 := (fun tmp => c2405 m p599 tmp)
  have n1122 : ¬ m.v 286 ≤ m.v 115 := (fun tmp => c2409 m p599 tmp)
  have n1124 : ¬ m.v 286 ≤ m.v 112 := (fun tmp => c2413 m p599 tmp)
  have n1128 : ¬ m.v 124 ≤ m.v 112 := (fun tmp => c2421 m p599 tmp)
  have n1130 : ¬ m.v 115 ≤ m.v 112 := (fun tmp => c2425 m p599 tmp)
  have p1106 : m.v 123 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1105)
  have p1108 : m.v 114 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1107)
  have n5823 : ¬ m.v 287 ≤ m.v 114 := (fun tmp => c294004 m tmp n1107)
  have n5363 : ¬ m.v 285 ≤ m.v 122 := (fun tmp => c293886 m tmp n1109)
  have n5670 : ¬ m.v 295 ≤ m.v 112 := (fun tmp => c294044 m tmp n1109)
  have n5716 : ¬ m.v 296 ≤ m.v 112 := (fun tmp => c294079 m tmp n1109)
  have n5394 : ¬ m.v 376 ≤ m.v 112 := (fun tmp => c294222 m tmp n1109)
  have n5440 : ¬ m.v 377 ≤ m.v 112 := (fun tmp => c294253 m tmp n1109)
  have n7201 : ¬ m.v 125 ≤ m.v 114 := (fun tmp => c312860 m tmp n1111)
  have n5378 : ¬ m.v 123 ≤ m.v 284 := (fun tmp => c288862 m tmp n1113)
  have p1116 : m.v 112 ≤ m.v 114 := Classical.byContradiction (fun tmp => neg_total tmp n1115)
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c2672 m p725 tmp)
  have n1163 : ¬ m.q 1024 = 1 := (fun tmp => c2497 m p645 tmp)
  have n1173 : ¬ m.v 133 ≤ m.v 113 := (fun tmp => c2523 m p645 tmp)
  have n5256 : ¬ m.v 376 ≤ m.v 113 := (fun tmp => c296017 m tmp n1154)
  have n5302 : ¬ m.v 377 ≤ m.v 113 := (fun tmp => c296048 m tmp n1154)
  have n7339 : ¬ m.v 134 ≤ m.v 114 := (fun tmp => c313751 m n1156 tmp)
  have n5240 : ¬ m.v 132 ≤ m.v 284 := (fun tmp => c289312 m tmp n1158)
  have p1161 : m.v 113 ≤ m.v 114 := Classical.byContradiction (fun tmp => neg_total tmp n1160)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2431 m p614 tmp)
  have n1145 : ¬ m.v 116 ≤ m.v 112 := (fun tmp => c2457 m p614 tmp)
  have n5181 : ¬ m.v 295 ≤ m.v 124 := (fun tmp => c294687 m tmp n1120)
  have n5166 : ¬ m.v 376 ≤ m.v 115 := (fun tmp => c294876 m tmp n1122)
  have n5685 : ¬ m.v 286 ≤ m.v 113 := (fun tmp => c294539 m tmp n1124)
  have n5409 : ¬ m.v 286 ≤ m.v 122 := (fun tmp => c294555 m tmp n1124)
  have p1129 : m.v 112 ≤ m.v 124 := Classical.byContradiction (fun tmp => neg_total tmp n1128)
  have n7063 : ¬ m.v 124 ≤ m.v 113 := (fun tmp => c288967 m tmp n1128)
  have n5424 : ¬ m.v 124 ≤ m.v 284 := (fun tmp => c289009 m tmp n1128)
  have n7078 : ¬ m.v 115 ≤ m.v 122 := (fun tmp => c287946 m tmp n1130)
  have n5700 : ¬ m.v 115 ≤ m.v 284 := (fun tmp => c287976 m tmp n1130)
  have p5178 : m.v 123 ≤ m.v 294 := Classical.byContradiction (fun tmp => c313009 m tmp p1106)
  have p5163 : m.v 114 ≤ m.v 375 := Classical.byContradiction (fun tmp => c312340 m p1108 tmp)
  have n5731 : ¬ m.v 287 ≤ m.v 113 := (fun tmp => neg_trans tmp p1161 n5823)
  have n5455 : ¬ m.v 287 ≤ m.v 122 := (fun tmp => c294007 m tmp n5363)
  have n5271 : ¬ m.v 295 ≤ m.v 122 := (fun tmp => c294049 m tmp n5363)
  have n5317 : ¬ m.v 296 ≤ m.v 122 := (fun tmp => c294084 m tmp n5363)
  have n1274 : ¬ m.v 377 ≤ m.v 122 := (fun tmp => c294256 m tmp n5363)
  have n5676 : ¬ m.v 112 = m.v 295 := (fun tmp => neg_eq_right tmp n5670)
  have n5722 : ¬ m.v 112 = m.v 296 := (fun tmp => neg_eq_right tmp n5716)
  have n5400 : ¬ m.v 112 = m.v 376 := (fun tmp => neg_eq_right tmp n5394)
  have n5446 : ¬ m.v 112 = m.v 377 := (fun tmp => neg_eq_right tmp n5440)
  have n7109 : ¬ m.v 125 ≤ m.v 113 := (fun tmp => neg_trans tmp p1161 n7201)
  have n5470 : ¬ m.v 125 ≤ m.v 284 := (fun tmp => c312874 m tmp n5378)
  have n7094 : ¬ m.v 134 ≤ m.v 112 := (fun tmp => neg_trans tmp p1116 n7339)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c2699 m p740 tmp)
  have n1261 : ¬ m.v 133 ≤ m.v 124 := (fun tmp => c2719 m p740 tmp)
  have n5286 : ¬ m.v 133 ≤ m.v 284 := (fun tmp => c289461 m tmp n1173)
  have n5262 : ¬ m.v 113 = m.v 376 := (fun tmp => neg_eq_right tmp n5256)
  have n5308 : ¬ m.v 113 = m.v 377 := (fun tmp => neg_eq_right tmp n5302)
  have n5332 : ¬ m.v 134 ≤ m.v 284 := (fun tmp => c313765 m tmp n5240)
  have n7124 : ¬ m.v 116 ≤ m.v 122 := (fun tmp => c288096 m tmp n1145)
  have n5746 : ¬ m.v 116 ≤ m.v 284 := (fun tmp => c288126 m tmp n1145)
  have n5186 : ¬ m.v 124 = m.v 295 := (fun tmp => neg_eq_right tmp n5181)
  have n5171 : ¬ m.v 115 = m.v 376 := (fun tmp => neg_eq_right tmp n5166)
  have n5691 : ¬ m.v 113 = m.v 286 := (fun tmp => neg_eq_right tmp n5685)
  have n5415 : ¬ m.v 122 = m.v 286 := (fun tmp => neg_eq_right tmp n5409)
  have n7048 : ¬ m.v 133 ≤ m.v 112 := (fun tmp => neg_trans tmp p1129 n1261)
  have n7070 : ¬ m.v 113 = m.v 124 := (fun tmp => neg_eq_right tmp n7063)
  have n5431 : ¬ m.v 124 = m.v 284 := (fun tmp => neg_eq_left tmp n5424)
  have n7086 : ¬ m.v 115 = m.v 122 := (fun tmp => neg_eq_left tmp n7078)
  have n5707 : ¬ m.v 115 = m.v 284 := (fun tmp => neg_eq_left tmp n5700)
  have n5187 : ¬ m.v 125 = m.v 296 := (fun tmp => c14178 m tmp p5178)
  have n5172 : ¬ m.v 116 = m.v 377 := (fun tmp => c14138 m tmp p5163)
  have n5737 : ¬ m.v 113 = m.v 287 := (fun tmp => neg_eq_right tmp n5731)
  have n5461 : ¬ m.v 122 = m.v 287 := (fun tmp => neg_eq_right tmp n5455)
  have n5277 : ¬ m.v 122 = m.v 295 := (fun tmp => neg_eq_right tmp n5271)
  have n5323 : ¬ m.v 122 = m.v 296 := (fun tmp => neg_eq_right tmp n5317)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c2750 m tmp n1274)
  have n7116 : ¬ m.v 113 = m.v 125 := (fun tmp => neg_eq_right tmp n7109)
  have n5477 : ¬ m.v 125 = m.v 284 := (fun tmp => neg_eq_left tmp n5470)
  have n7101 : ¬ m.v 112 = m.v 134 := (fun tmp => neg_eq_right tmp n7094)
  have n5293 : ¬ m.v 133 = m.v 284 := (fun tmp => neg_eq_left tmp n5286)
  have n5339 : ¬ m.v 134 = m.v 284 := (fun tmp => neg_eq_left tmp n5332)
  have n7132 : ¬ m.v 116 = m.v 122 := (fun tmp => neg_eq_left tmp n7124)
  have n5753 : ¬ m.v 116 = m.v 284 := (fun tmp => neg_eq_left tmp n5746)
  have n7055 : ¬ m.v 112 = m.v 133 := (fun tmp => neg_eq_right tmp n7048)
  have p5202 : m.v 133 = m.v 286 := Classical.byContradiction (fun tmp => c277382 m n1118 n1163 n1253 n5171 n5186 tmp n5262 n5277 n5293 n5400 n5415 n5431 n5676 n5691 n5707 n7055 n7070 n7086)
  have p5203 : m.v 134 = m.v 287 := Classical.byContradiction (fun tmp => c305408 m n5461 n5187 n1268 n5753 n7132 n5308 n5323 n5339 tmp n5446 n5477 n5722 n5172 n1133 n5737 n7116 n7101)
  exact c14249 m p5202 p5203

theorem c324663 (m : Model) : ¬ m.q 285 < 1 → False := by
  intro n582
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  exact c1225 m n582 n584

theorem c324664 (m : Model) : 1 < m.q 285 → False := by
  intro p426
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  exact c1226 m p426 n584

theorem c324665 (m : Model) : ¬ m.q 933 < 1 → False := by
  intro n961
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  exact c2041 m n961 n584

theorem c324666 (m : Model) : 1 < m.q 933 → False := by
  intro p425
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  exact c2042 m p425 n584

theorem c324667 (m : Model) : ¬ m.v 41 ≤ m.v 42 → False := by
  intro n737
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  exact c324611 m n737 n584

theorem c324668 (m : Model) : m.q 285 = 1 → False := by
  intro p583
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1224 m p582 p583

theorem c324669 (m : Model) : m.v 42 ≤ m.v 285 → False := by
  intro p586
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1232 m p582 p586

theorem c324670 (m : Model) : m.v 33 ≤ m.v 285 → False := by
  intro p588
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1236 m p582 p588

theorem c324671 (m : Model) : m.v 31 ≤ m.v 285 → False := by
  intro p590
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1240 m p582 p590

theorem c324672 (m : Model) : m.v 33 ≤ m.v 42 → False := by
  intro p592
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1244 m p582 p592

theorem c324673 (m : Model) : m.v 31 ≤ m.v 42 → False := by
  intro p594
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1248 m p582 p594

theorem c324674 (m : Model) : m.v 31 ≤ m.v 33 → False := by
  intro p596
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c324663 m tmp)
  exact c1252 m p582 p596

theorem c324675 (m : Model) : ¬ m.q 204 < 1 → False := by
  intro n423
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c324664 m tmp)
  exact c885 m n423 n426

theorem c324676 (m : Model) : 1 < m.q 204 → False := by
  intro p193
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c324664 m tmp)
  exact c886 m p193 n426

theorem c324677 (m : Model) : m.q 933 = 1 → False := by
  intro p962
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2040 m p961 p962

theorem c324678 (m : Model) : m.v 123 ≤ m.v 204 → False := by
  intro p964
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2048 m p961 p964

theorem c324679 (m : Model) : m.v 105 ≤ m.v 204 → False := by
  intro p966
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2052 m p961 p966

theorem c324680 (m : Model) : m.v 103 ≤ m.v 204 → False := by
  intro p968
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2056 m p961 p968

theorem c324681 (m : Model) : m.v 105 ≤ m.v 123 → False := by
  intro p970
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2060 m p961 p970

theorem c324682 (m : Model) : m.v 103 ≤ m.v 123 → False := by
  intro p972
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2064 m p961 p972

theorem c324683 (m : Model) : m.v 103 ≤ m.v 105 → False := by
  intro p974
  have p961 : m.q 933 < 1 := Classical.byContradiction (fun tmp => c324665 m tmp)
  exact c2068 m p961 p974

theorem c324684 (m : Model) : ¬ m.q 924 < 1 → False := by
  intro n905
  have n425 : ¬ 1 < m.q 933 := (fun tmp => c324666 m tmp)
  exact c1915 m n905 n425

theorem c324685 (m : Model) : m.q 375 < 1 → False := by
  intro p723
  have p737 : m.v 41 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324667 m tmp)
  exact c1554 m p723 p737

theorem c324692 (m : Model) : m.v 33 = m.v 204 → False := by
  intro p2885
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c324668 m tmp)
  exact c305191 m p2885 n583

theorem c324693 (m : Model) : m.v 24 ≤ m.v 285 → False := by
  intro p2863
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c324668 m tmp)
  exact c324564 m p2863 n583

theorem c324694 (m : Model) : ¬ m.v 285 ≤ m.v 42 → False := by
  intro n585
  have n586 : ¬ m.v 42 ≤ m.v 285 := (fun tmp => c324669 m tmp)
  exact neg_total n586 n585

theorem c324696 (m : Model) : m.v 21 ≤ m.v 285 → False := by
  intro p3137
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c324670 m tmp)
  exact c308664 m p3137 n588

theorem c324697 (m : Model) : m.v 12 ≤ m.v 285 → False := by
  intro p2447
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c324670 m tmp)
  exact c308582 m p2447 n588

theorem c324698 (m : Model) : m.v 15 ≤ m.v 285 → False := by
  intro p2173
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c324670 m tmp)
  exact c308627 m p2173 n588

theorem c324701 (m : Model) : m.v 13 ≤ m.v 285 → False := by
  intro p2263
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c324671 m tmp)
  exact c281817 m p2263 n590

theorem c324702 (m : Model) : m.v 22 ≤ m.v 285 → False := by
  intro p2953
  have n590 : ¬ m.v 31 ≤ m.v 285 := (fun tmp => c324671 m tmp)
  exact c281902 m p2953 n590

theorem c324703 (m : Model) : ¬ m.v 42 ≤ m.v 33 → False := by
  intro n591
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c324672 m tmp)
  exact neg_total n592 n591

theorem c324704 (m : Model) : m.v 24 ≤ m.v 42 → False := by
  intro p434
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c324672 m tmp)
  exact c308687 m p434 n592

theorem c324705 (m : Model) : m.v 21 ≤ m.v 42 → False := by
  intro p6125
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c324672 m tmp)
  exact c308647 m p6125 n592

theorem c324706 (m : Model) : m.v 11 ≤ m.v 42 → False := by
  intro p4745
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c324672 m tmp)
  exact c308538 m p4745 n592

theorem c324707 (m : Model) : m.v 12 ≤ m.v 42 → False := by
  intro p5205
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c324672 m tmp)
  exact c308565 m p5205 n592

theorem c324708 (m : Model) : m.v 15 ≤ m.v 42 → False := by
  intro p202
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c324672 m tmp)
  exact c308605 m p202 n592

theorem c324710 (m : Model) : ¬ m.v 42 ≤ m.v 31 → False := by
  intro n593
  have n594 : ¬ m.v 31 ≤ m.v 42 := (fun tmp => c324673 m tmp)
  exact neg_total n594 n593

theorem c324714 (m : Model) : m.v 13 ≤ m.v 33 → False := by
  intro p5220
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c324674 m tmp)
  exact c281795 m p5220 n596

theorem c324715 (m : Model) : m.v 22 ≤ m.v 33 → False := by
  intro p6140
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c324674 m tmp)
  exact c281880 m p6140 n596

theorem c324716 (m : Model) : m.v 31 ≤ m.v 195 → False := by
  intro p3152
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c324674 m tmp)
  exact c308395 m p3152 n596

theorem c324717 (m : Model) : m.v 31 ≤ m.v 114 → False := by
  intro p2462
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => c324674 m tmp)
  exact c308375 m p2462 n596

theorem c324718 (m : Model) : m.q 204 = 1 → False := by
  intro p424
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c324675 m tmp)
  exact c882 m p423 p424

theorem c324719 (m : Model) : m.v 42 ≤ m.v 204 → False := by
  intro p428
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c324675 m tmp)
  exact c892 m p423 p428

theorem c324722 (m : Model) : m.v 22 ≤ m.v 24 → False := by
  intro p438
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c324675 m tmp)
  exact c912 m p423 p438

theorem c324723 (m : Model) : ¬ m.q 123 < 1 → False := by
  intro n191
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c324676 m tmp)
  exact c391 m n191 n193

theorem c324725 (m : Model) : ¬ m.v 204 ≤ m.v 123 → False := by
  intro n963
  have n964 : ¬ m.v 123 ≤ m.v 204 := (fun tmp => c324678 m tmp)
  exact neg_total n964 n963

theorem c324729 (m : Model) : m.v 11 ≤ m.v 204 → False := by
  intro p2445
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c324679 m tmp)
  exact c311149 m p2445 n966

theorem c324730 (m : Model) : m.v 21 ≤ m.v 204 → False := by
  intro p3597
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c324679 m tmp)
  exact c311245 m p3597 n966

theorem c324731 (m : Model) : m.v 15 ≤ m.v 204 → False := by
  intro p1943
  have n966 : ¬ m.v 105 ≤ m.v 204 := (fun tmp => c324679 m tmp)
  exact c311215 m p1943 n966

theorem c324733 (m : Model) : m.v 13 ≤ m.v 204 → False := by
  intro p2033
  have n968 : ¬ m.v 103 ≤ m.v 204 := (fun tmp => c324680 m tmp)
  exact c285393 m p2033 n968

theorem c324736 (m : Model) : m.v 11 ≤ m.v 123 → False := by
  intro p3135
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c324681 m tmp)
  exact c311138 m p3135 n970

theorem c324737 (m : Model) : m.v 12 ≤ m.v 123 → False := by
  intro p3595
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c324681 m tmp)
  exact c311170 m p3595 n970

theorem c324738 (m : Model) : m.v 24 ≤ m.v 123 → False := by
  intro p1958
  have n970 : ¬ m.v 105 ≤ m.v 123 := (fun tmp => c324681 m tmp)
  exact c311275 m p1958 n970

theorem c324742 (m : Model) : m.v 22 ≤ m.v 123 → False := by
  intro p2048
  have n972 : ¬ m.v 103 ≤ m.v 123 := (fun tmp => c324682 m tmp)
  exact c285459 m p2048 n972

theorem c324744 (m : Model) : ¬ m.v 105 ≤ m.v 103 → False := by
  intro n973
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c324683 m tmp)
  exact neg_total n974 n973

theorem c324745 (m : Model) : m.v 13 ≤ m.v 105 → False := by
  intro p3150
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c324683 m tmp)
  exact c285378 m p3150 n974

theorem c324746 (m : Model) : m.v 22 ≤ m.v 105 → False := by
  intro p2460
  have n974 : ¬ m.v 103 ≤ m.v 105 := (fun tmp => c324683 m tmp)
  exact c285456 m p2460 n974

theorem c324750 (m : Model) : m.v 114 ≤ m.v 195 → False := by
  intro p908
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c324684 m tmp)
  exact c1920 m p905 p908

theorem c324751 (m : Model) : m.v 105 ≤ m.v 195 → False := by
  intro p910
  have p905 : m.q 924 < 1 := Classical.byContradiction (fun tmp => c324684 m tmp)
  exact c1924 m p905 p910

theorem c324755 (m : Model) : ¬ 1 < m.q 1104 → False := by
  intro n725
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c324685 m tmp)
  exact c1529 m n723 n725

theorem c324756 (m : Model) : ¬ 1 < m.q 376 → False := by
  intro n646
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c324685 m tmp)
  exact c1531 m n723 n646

theorem c324757 (m : Model) : ¬ m.v 42 ≤ m.v 51 → False := by
  intro n733
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c324685 m tmp)
  exact c324596 m n733 n723

theorem c324762 (m : Model) : m.v 24 = m.v 285 → False := by
  intro p2870
  have n2863 : ¬ m.v 24 ≤ m.v 285 := (fun tmp => c324693 m tmp)
  exact neg_eq_left p2870 n2863

theorem c324764 (m : Model) : ¬ m.v 285 ≤ m.v 51 → False := by
  intro n3585
  have p585 : m.v 285 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324694 m tmp)
  have p733 : m.v 42 ≤ m.v 51 := Classical.byContradiction (fun tmp => c324757 m tmp)
  exact neg_trans p585 p733 n3585

theorem c324768 (m : Model) : m.v 21 = m.v 285 → False := by
  intro p3145
  have n3137 : ¬ m.v 21 ≤ m.v 285 := (fun tmp => c324696 m tmp)
  exact neg_eq_left p3145 n3137

theorem c324769 (m : Model) : m.v 12 = m.v 285 → False := by
  intro p2455
  have n2447 : ¬ m.v 12 ≤ m.v 285 := (fun tmp => c324697 m tmp)
  exact neg_eq_left p2455 n2447

theorem c324770 (m : Model) : m.v 15 = m.v 285 → False := by
  intro p2180
  have n2173 : ¬ m.v 15 ≤ m.v 285 := (fun tmp => c324698 m tmp)
  exact neg_eq_left p2180 n2173

theorem c324774 (m : Model) : m.v 13 = m.v 285 → False := by
  intro p2271
  have n2263 : ¬ m.v 13 ≤ m.v 285 := (fun tmp => c324701 m tmp)
  exact neg_eq_left p2271 n2263

theorem c324775 (m : Model) : m.v 22 = m.v 285 → False := by
  intro p2961
  have n2953 : ¬ m.v 22 ≤ m.v 285 := (fun tmp => c324702 m tmp)
  exact neg_eq_left p2961 n2953

theorem c324782 (m : Model) : ¬ m.v 41 ≤ m.v 33 → False := by
  intro n7030
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => c324703 m tmp)
  have p737 : m.v 41 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324667 m tmp)
  exact neg_trans p737 p591 n7030

theorem c324783 (m : Model) : m.v 21 = m.v 42 → False := by
  intro p6124
  have n6125 : ¬ m.v 21 ≤ m.v 42 := (fun tmp => c324705 m tmp)
  exact neg_eq_left p6124 n6125

theorem c324784 (m : Model) : m.v 11 = m.v 42 → False := by
  intro p4744
  have n4745 : ¬ m.v 11 ≤ m.v 42 := (fun tmp => c324706 m tmp)
  exact neg_eq_left p4744 n4745

theorem c324785 (m : Model) : m.v 12 = m.v 42 → False := by
  intro p5204
  have n5205 : ¬ m.v 12 ≤ m.v 42 := (fun tmp => c324707 m tmp)
  exact neg_eq_left p5204 n5205

theorem c324786 (m : Model) : m.q 123 = 1 → False := by
  intro p192
  have n202 : ¬ m.v 15 ≤ m.v 42 := (fun tmp => c324708 m tmp)
  exact c411 m p192 n202

theorem c324790 (m : Model) : m.v 31 ≤ m.v 204 → False := by
  intro p2968
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => c324710 m tmp)
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c324719 m tmp)
  exact neg_trans p593 p2968 n428

theorem c324795 (m : Model) : m.v 13 = m.v 33 → False := by
  intro p5219
  have n5220 : ¬ m.v 13 ≤ m.v 33 := (fun tmp => c324714 m tmp)
  exact neg_eq_left p5219 n5220

theorem c324796 (m : Model) : m.v 13 ≤ m.v 114 → False := by
  intro p3610
  have n5220 : ¬ m.v 13 ≤ m.v 33 := (fun tmp => c324714 m tmp)
  exact c306114 m p3610 n5220

theorem c324797 (m : Model) : m.v 22 = m.v 33 → False := by
  intro p6139
  have n6140 : ¬ m.v 22 ≤ m.v 33 := (fun tmp => c324715 m tmp)
  exact neg_eq_left p6139 n6140

theorem c324798 (m : Model) : m.v 22 ≤ m.v 195 → False := by
  intro p3612
  have n6140 : ¬ m.v 22 ≤ m.v 33 := (fun tmp => c324715 m tmp)
  exact c307363 m p3612 n6140

theorem c324799 (m : Model) : m.v 31 = m.v 195 → False := by
  intro p3160
  have n3152 : ¬ m.v 31 ≤ m.v 195 := (fun tmp => c324716 m tmp)
  exact neg_eq_left p3160 n3152

theorem c324800 (m : Model) : m.v 31 = m.v 114 → False := by
  intro p2470
  have n2462 : ¬ m.v 31 ≤ m.v 114 := (fun tmp => c324717 m tmp)
  exact neg_eq_left p2470 n2462

theorem c324801 (m : Model) : ¬ m.v 204 ≤ m.v 42 → False := by
  intro n427
  have n428 : ¬ m.v 42 ≤ m.v 204 := (fun tmp => c324719 m tmp)
  exact neg_total n428 n427

theorem c324806 (m : Model) : m.v 13 ≤ m.v 24 → False := by
  intro p4760
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c324722 m tmp)
  exact c280456 m p4760 n438

theorem c324807 (m : Model) : m.v 42 ≤ m.v 123 → False := by
  intro p196
  have p191 : m.q 123 < 1 := Classical.byContradiction (fun tmp => c324723 m tmp)
  exact c398 m p191 p196

theorem c324816 (m : Model) : m.v 11 = m.v 204 → False := by
  intro p2444
  have n2445 : ¬ m.v 11 ≤ m.v 204 := (fun tmp => c324729 m tmp)
  exact neg_eq_left p2444 n2445

theorem c324817 (m : Model) : m.v 21 = m.v 204 → False := by
  intro p3605
  have n3597 : ¬ m.v 21 ≤ m.v 204 := (fun tmp => c324730 m tmp)
  exact neg_eq_left p3605 n3597

theorem c324818 (m : Model) : m.v 15 = m.v 204 → False := by
  intro p1950
  have n1943 : ¬ m.v 15 ≤ m.v 204 := (fun tmp => c324731 m tmp)
  exact neg_eq_left p1950 n1943


end RectangularCircumradii.Signed.Nine
