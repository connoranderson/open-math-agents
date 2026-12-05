import GPEightR0

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c106960 (m : Model) : ¬ m.v 83 ≤ m.v 15 → ¬ m.v 31 = m.v 87 → ¬ m.v 31 = m.v 83 → ¬ 1 < m.q 1263 → False := by
  intro n1744 n1088 n1224 n749
  have n2484 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c103230 m tmp n1744)
  have p2482 : m.v 15 = m.v 19 := Classical.byContradiction (fun tmp => c106958 m n1744 tmp n1088 n1224 n749)
  exact neg_eq_right p2482 n2484

theorem c106963 (m : Model) : m.v 84 ≤ m.v 38 → ¬ m.v 23 ≤ m.v 38 → ¬ m.v 39 ≤ m.v 38 → ¬ m.v 84 ≤ m.v 156 → ¬ m.v 15 ≤ m.v 23 → m.v 159 ≤ m.v 84 → m.v 95 ≤ m.v 84 → ¬ m.v 31 = m.v 103 → ¬ m.v 15 = m.v 231 → ¬ m.v 31 = m.v 167 → ¬ m.v 23 = m.v 231 → ¬ m.v 20 = m.v 31 → ¬ m.v 12 = m.v 31 → ¬ m.v 19 = m.v 39 → ¬ m.v 11 = m.v 39 → m.v 229 ≤ m.v 175 → ¬ m.v 28 = m.v 95 → ¬ m.v 12 = m.v 95 → ¬ m.q 95 = 1 → ¬ m.v 28 = m.v 103 → ¬ m.q 103 = 1 → ¬ m.v 11 = m.v 103 → m.v 87 ≤ m.v 84 → m.v 39 ≤ m.v 31 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.q 159 = 1 → ¬ m.v 28 = m.v 167 → ¬ m.q 167 = 1 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 231 → ¬ m.v 19 = m.v 231 → ¬ m.v 12 = m.v 231 → ¬ m.v 11 = m.v 231 → ¬ m.q 231 = 1 → ¬ m.q 743 = 1 → ¬ m.q 1255 = 1 → False := by
  intro p1192 n3408 n530 n552 n76 p2807 p3177 n1260 n1248 n1630 n1618 n3173 n2803 n3161 n2791 p3192 n1480 n2063 n129 n1369 n176 n2051 p643 p432 n1850 n2072 n283 n1739 n330 n2060 n1727 n1838 n1357 n1468 n424 n718 n866
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n530)
  have p3557 : m.v 38 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p531 p432 tmp)
  have p551 : m.v 156 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have n1484 : ¬ m.v 23 ≤ m.v 84 := (fun tmp => neg_trans tmp p1192 n3408)
  have n1228 : ¬ m.v 39 ≤ m.v 84 := (fun tmp => neg_trans tmp p1192 n530)
  have p1229 : m.v 84 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p1192 p531 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => neg_trans p1192 tmp n552)
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => neg_trans tmp p551 n1484)
  have n1269 : ¬ m.v 39 ≤ m.v 95 := (fun tmp => neg_trans tmp p3177 n1228)
  have n1639 : ¬ m.v 39 ≤ m.v 159 := (fun tmp => neg_trans tmp p2807 n1228)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => neg_trans tmp p551 n1228)
  have p1122 : m.v 87 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p643 p1229 tmp)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans p3557 tmp n1709)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  have n1273 : ¬ m.v 39 = m.v 95 := (fun tmp => neg_eq_left tmp n1269)
  have n1643 : ¬ m.v 39 = m.v 159 := (fun tmp => neg_eq_left tmp n1639)
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => neg_eq_left tmp n1746)
  have p1085 : m.v 87 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p1122 p432 tmp)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n3185 : ¬ m.v 23 = m.v 28 := (fun tmp => c106952 m tmp n1273 p1085 p1122 n76 n1260 n1248 n2803 n2791 p3192 n1480 n2063 n129 n1369 n176 n2051 n1357 n1468 n424 n718)
  exact c101094 m n283 n330 n424 n866 n1618 n1630 n1643 n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185

theorem c106964 (m : Model) : ¬ m.v 39 ≤ m.v 156 → ¬ m.v 23 = m.v 28 → ¬ m.v 39 = m.v 159 → ¬ m.v 31 = m.v 167 → ¬ m.v 23 = m.v 231 → ¬ m.v 20 = m.v 31 → ¬ m.v 19 = m.v 39 → m.v 39 ≤ m.v 23 → m.v 39 ≤ m.v 31 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.q 159 = 1 → ¬ m.v 28 = m.v 167 → ¬ m.q 167 = 1 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 231 → ¬ m.v 19 = m.v 231 → ¬ m.q 231 = 1 → ¬ m.q 1255 = 1 → False := by
  intro n1746 n3185 n1643 n1630 n1618 n3173 n3161 p339 p432 n1850 n2072 n283 n1739 n330 n2060 n1727 n1838 n424 n866
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => neg_eq_left tmp n1746)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans p432 tmp n1746)
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => neg_trans p339 tmp n1746)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  exact c101094 m n283 n330 n424 n866 n1618 n1630 n1643 n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185

theorem c106969 (m : Model) : m.v 13 ≤ m.v 92 → ¬ m.v 37 = m.v 85 → ¬ m.v 37 = m.v 84 → ¬ m.v 84 ≤ m.v 92 → ¬ m.v 20 = m.v 85 → ¬ m.v 12 = m.v 85 → ¬ m.v 13 ≤ m.v 21 → ¬ m.v 20 = m.v 101 → ¬ m.v 21 = m.v 101 → ¬ m.v 12 = m.v 21 → ¬ m.q 85 = 1 → ¬ m.v 10 = m.v 37 → ¬ m.q 101 = 1 → ¬ m.v 10 = m.v 101 → ¬ m.v 13 = m.v 165 → ¬ m.v 12 = m.v 165 → ¬ m.v 10 = m.v 165 → ¬ m.q 165 = 1 → ¬ m.q 677 = 1 → False := by
  intro p2002 n1123 n1160 n556 n1397 n1767 n45 n1147 n1110 n2507 n35 n2495 n145 n1755 n1098 n1135 n1385 n298 n604
  have n1065 : ¬ m.v 20 ≤ m.v 92 := (fun tmp => c102348 m tmp)
  have p555 : m.v 92 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have p1780 : m.v 13 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p2002 p555 tmp)
  have n2521 : ¬ m.v 20 ≤ m.v 13 := (fun tmp => neg_trans tmp p2002 n1065)
  have n1781 : ¬ m.v 84 ≤ m.v 13 := (fun tmp => neg_trans tmp p2002 n556)
  have n1411 : ¬ m.v 84 ≤ m.v 21 := (fun tmp => neg_trans p1780 tmp n45)
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_right tmp n2521)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_right tmp n1781)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_right tmp n1411)
  exact c101086 m n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 n2519

theorem c106972 (m : Model) : m.v 37 = m.v 156 → m.v 159 ≤ m.v 47 → m.v 83 ≤ m.v 13 → False := by
  intro p1678 p1677 p1670
  have p1671 : m.outer 157 := Classical.byContradiction (fun tmp => c4185 m p1678 tmp p1677)
  exact c4180 m p1678 p1671 p1670

theorem c106973 (m : Model) : m.v 29 = m.v 85 → m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 84 → False := by
  intro p1086 p1078 p1077
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2741 m p1086 tmp p1077)
  exact c2740 m p1086 p1079 p1078

theorem c106975 (m : Model) : 1 < m.q 1255 → ¬ m.v 23 = m.v 156 → ¬ m.v 31 = m.v 156 → ¬ m.v 39 = m.v 156 → ¬ m.v 31 = m.v 167 → ¬ m.v 19 = m.v 231 → ¬ m.v 20 = m.v 231 → ¬ m.v 23 = m.v 231 → m.v 231 ≤ m.v 39 → ¬ m.v 28 = m.v 167 → ¬ m.v 19 = m.v 39 → ¬ m.v 19 = m.v 167 → ¬ m.q 231 = 1 → ¬ m.v 20 = m.v 31 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.v 23 = m.v 28 → ¬ m.q 167 = 1 → ¬ m.q 159 = 1 → False := by
  intro p719 n2085 n1863 n1752 n1630 n1838 n1727 n1618 p426 n1739 n3161 n2060 n424 n3173 n1850 n2072 n3185 n330 n283
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have n869 : ¬ m.v 231 ≤ m.v 159 := (fun tmp => c1853 m p719 tmp)
  have p1643 : m.v 39 = m.v 159 := Classical.byContradiction (fun tmp => c101094 m n283 n330 n424 n866 n1618 n1630 tmp n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185)
  have n1639 : ¬ m.v 39 ≤ m.v 159 := (fun tmp => neg_trans p426 tmp n869)
  exact neg_eq_left p1643 n1639

theorem c106976 (m : Model) : m.outer 83 → ¬ m.v 15 = m.v 19 → ¬ m.v 14 = m.v 19 → ¬ m.v 31 = m.v 167 → ¬ m.v 19 = m.v 231 → ¬ m.v 20 = m.v 231 → ¬ m.v 23 = m.v 231 → ¬ m.v 30 = m.v 166 → ¬ m.v 19 = m.v 230 → ¬ m.v 20 = m.v 230 → ¬ m.v 22 = m.v 230 → m.v 231 ≤ m.v 39 → m.v 38 ≤ m.v 30 → ¬ m.v 28 = m.v 166 → ¬ m.q 230 = 1 → ¬ m.v 30 = m.v 83 → ¬ m.v 28 = m.v 158 → ¬ m.v 20 = m.v 30 → ¬ m.v 20 = m.v 158 → ¬ m.v 19 = m.v 38 → ¬ m.v 19 = m.v 166 → ¬ m.v 28 = m.v 167 → ¬ m.v 22 = m.v 28 → ¬ m.v 22 = m.v 83 → m.v 38 ≤ m.v 22 → ¬ m.v 19 = m.v 39 → ¬ m.v 19 = m.v 167 → ¬ m.q 231 = 1 → ¬ m.v 31 = m.v 83 → ¬ m.v 20 = m.v 31 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.q 166 = 1 → ¬ m.v 23 = m.v 28 → ¬ m.v 23 = m.v 83 → ¬ m.q 167 = 1 → m.q 671 < 1 → m.v 84 ≤ m.v 28 → m.v 83 ≤ m.v 15 → ¬ 1 < m.q 111 → False := by
  intro p1079 n2482 n2445 n1630 n1838 n1727 n1618 n1629 n1801 n1690 n1617 p426 p417 n1702 n409 n1187 n1813 n3136 n2035 n3124 n2023 n1739 n3148 n1335 p323 n3161 n2060 n424 n1224 n3173 n1850 n2072 n314 n3185 n1372 n330 p589 p1078 p1744 n178
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1236 m tmp p589)
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c1209 m tmp n284)
  have n588 : ¬ m.v 83 ≤ m.v 86 := (fun tmp => c1232 m p575 tmp)
  have n1324 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => c103238 m tmp n588)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => neg_eq_left tmp n1324)
  have n586 : ¬ m.v 83 ≤ m.v 94 := (fun tmp => c1228 m p575 tmp)
  have n1176 : ¬ m.v 19 ≤ m.v 94 := (fun tmp => c103241 m tmp n586)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => neg_eq_left tmp n1176)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c362 m tmp n178)
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c329 m tmp n131)
  have n174 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c352 m p159 tmp)
  have p173 : m.v 14 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n174 tmp)
  have p64 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101886 m p173 tmp)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c231 m tmp n68)
  have n119 : ¬ m.v 14 ≤ m.v 94 := (fun tmp => c238 m p112 tmp)
  have p118 : m.v 94 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n119 tmp)
  have p1683 : m.v 94 ≤ m.v 10 := Classical.byContradiction (fun tmp => neg_trans p118 p64 tmp)
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c1212 m p575 tmp)
  have n1312 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => neg_trans p1683 tmp n578)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => neg_eq_left tmp n1312)
  have n121 : ¬ m.v 11 ≤ m.v 94 := (fun tmp => c242 m p112 tmp)
  have p120 : m.v 94 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n121 tmp)
  have n1164 : ¬ m.v 11 ≤ m.v 158 := (fun tmp => neg_trans p120 tmp n578)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => neg_eq_left tmp n1164)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n70 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c134 m p66 tmp)
  have p69 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n70 tmp)
  have n598 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c1254 m p589 tmp)
  have p597 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n598 tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p597 p69 tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c2718 m tmp p1072)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have p134 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n135 tmp)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have p1060 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p591 p134 tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c2692 m tmp p1060)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c586 m tmp n284)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c555 m tmp n130)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c550 m p267 tmp)
  have n602 : ¬ m.v 83 ≤ m.v 87 := (fun tmp => c1262 m p589 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c103239 m tmp n602)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n600 : ¬ m.v 83 ≤ m.v 95 := (fun tmp => c1258 m p589 tmp)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103242 m tmp n600)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans p69 tmp n598)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c361 m tmp n178)
  have n190 : ¬ m.v 12 ≤ m.v 15 := (fun tmp => c384 m p175 tmp)
  have p189 : m.v 15 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n190 tmp)
  have p79 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101920 m p189 tmp)
  have p1720 : m.v 95 ≤ m.v 10 := Classical.byContradiction (fun tmp => neg_trans p134 p79 tmp)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => neg_trans p1720 tmp n592)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c274 m p128 tmp)
  have p136 : m.v 95 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n137 tmp)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => neg_trans p136 tmp n592)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans p134 tmp n592)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c1206 m p575 tmp)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c585 m tmp n284)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c584 m p282 tmp)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1238 m p589 tmp)
  have n53 : ¬ 1 < m.q 87 := (fun tmp => c132 m tmp n68)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c101 m tmp n53)
  have n57 : ¬ m.v 14 ≤ m.v 86 := (fun tmp => c108 m p50 tmp)
  have n127 : ¬ m.v 11 ≤ m.v 14 := (fun tmp => c254 m p112 tmp)
  have p126 : m.v 14 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n127 tmp)
  have n1694 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => neg_trans p126 tmp n57)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => neg_eq_left tmp n1694)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116 m p50 tmp)
  have n2434 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => neg_trans p126 tmp n61)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => neg_eq_left tmp n2434)
  have n125 : ¬ m.v 11 ≤ m.v 30 := (fun tmp => c250 m p112 tmp)
  have n2422 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c101399 m tmp n125)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => neg_eq_left tmp n2422)
  have n1682 : ¬ m.v 10 ≤ m.v 94 := (fun tmp => c101411 m tmp n121)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => neg_eq_left tmp n1682)
  have n72 : ¬ m.v 15 ≤ m.v 87 := (fun tmp => c138 m p66 tmp)
  have p142 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101921 m p189 tmp)
  have n1731 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => neg_trans p142 tmp n72)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => neg_eq_left tmp n1731)
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c146 m p66 tmp)
  have n2471 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => neg_trans p142 tmp n76)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => neg_eq_left tmp n2471)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c98 m p50 tmp)
  have n141 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c282 m p128 tmp)
  have n2459 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c101400 m tmp n141)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => neg_eq_left tmp n2459)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c101412 m tmp n137)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c226 m p112 tmp)
  have n80 : ¬ m.v 10 ≤ m.v 15 := (fun tmp => c101644 m tmp n190)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c155 m tmp n80)
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c260 m p128 tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2748 m tmp p1079 p1078)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2756 m tmp p1079 p1078)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 tmp n2421 n2433 n2445)
  have p1742 : m.v 15 = m.v 83 := Classical.byContradiction (fun tmp => c101085 m n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 tmp n2458 n2470 n2482)
  have p1706 : m.v 14 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1705 tmp)
  have p1707 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p1705 tmp)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => c4292 m p1705 tmp)
  have p1743 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1742 tmp)
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => c4382 m p1742 tmp)
  have p236 : m.v 14 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1706 p1744 tmp)
  have p235 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p1743 p1707 tmp)
  have n222 : ¬ m.q 119 < 1 := (fun tmp => c478 m tmp p236)
  have n209 : ¬ 1 < m.q 119 := (fun tmp => c477 m tmp p235)
  have p223 : m.q 119 = 1 := Classical.byContradiction (fun tmp => c451 m n209 n222 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c455 m n222 tmp)
  have p232 : m.v 15 ≤ m.v 55 := Classical.byContradiction (fun tmp => c471 m p223 tmp)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c792 m p224 tmp)
  have n391 : ¬ m.v 23 ≤ m.v 22 := (fun tmp => c813 m p224 tmp)
  have p1714 : m.v 159 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p1060 p232 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have p392 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n391)
  have p1708 : m.outer 158 := Classical.byContradiction (fun tmp => c4267 m p1705 tmp p1714)
  have p485 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n484)
  have p3409 : m.v 38 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p323 p392 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c4262 m p1705 p1708 tmp)
  have p3557 : m.v 38 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p417 p485 tmp)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1709 tmp)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => neg_trans p323 tmp n1709)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans p3557 tmp n1709)
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => neg_trans p3409 tmp n1709)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => neg_trans p417 tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c106975 m tmp n2085 n1863 n1752 n1630 n1838 n1727 n1618 p426 n1739 n3161 n2060 n424 n3173 n1850 n2072 n3185 n330 n283)
  have p851 : m.q 1254 < 1 := Classical.byContradiction (fun tmp => c1817 m tmp n719)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1814 m p851 tmp)
  have n864 : ¬ m.v 156 ≤ m.v 158 := (fun tmp => c1840 m p851 tmp)
  have p1642 : m.v 38 = m.v 158 := Classical.byContradiction (fun tmp => c101093 m n268 n314 n409 n852 n1617 n1629 tmp n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 n3148)
  have n1637 : ¬ m.v 38 ≤ m.v 158 := (fun tmp => neg_trans p1710 tmp n864)
  exact neg_eq_left p1642 n1637

theorem c106977 (m : Model) : ¬ m.v 15 = m.v 19 → ¬ m.v 14 = m.v 19 → ¬ m.v 31 = m.v 167 → ¬ m.v 19 = m.v 231 → ¬ m.v 20 = m.v 231 → ¬ m.v 23 = m.v 231 → ¬ m.v 30 = m.v 166 → ¬ m.v 19 = m.v 230 → ¬ m.v 20 = m.v 230 → ¬ m.v 22 = m.v 230 → m.v 231 ≤ m.v 39 → m.v 38 ≤ m.v 30 → ¬ m.v 28 = m.v 166 → ¬ m.q 230 = 1 → ¬ m.v 30 = m.v 83 → ¬ m.v 28 = m.v 158 → ¬ m.v 20 = m.v 30 → ¬ m.v 20 = m.v 158 → ¬ m.v 19 = m.v 38 → ¬ m.v 19 = m.v 166 → ¬ m.v 28 = m.v 167 → ¬ m.v 22 = m.v 28 → ¬ m.v 22 = m.v 83 → m.v 38 ≤ m.v 22 → ¬ m.v 19 = m.v 39 → ¬ m.v 19 = m.v 167 → ¬ m.q 231 = 1 → ¬ m.v 31 = m.v 83 → ¬ m.v 20 = m.v 31 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.q 166 = 1 → ¬ m.v 23 = m.v 28 → ¬ m.v 23 = m.v 83 → ¬ m.q 167 = 1 → m.q 671 < 1 → m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 84 → m.v 83 ≤ m.v 15 → ¬ 1 < m.q 111 → False := by
  intro n2482 n2445 n1630 n1838 n1727 n1618 n1629 n1801 n1690 n1617 p426 p417 n1702 n409 n1187 n1813 n3136 n2035 n3124 n2023 n1739 n3148 n1335 p323 n3161 n2060 n424 n1224 n3173 n1850 n2072 n314 n3185 n1372 n330 p589 p1078 p1077 p1744 n178
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1236 m tmp p589)
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c1209 m tmp n284)
  have n588 : ¬ m.v 83 ≤ m.v 86 := (fun tmp => c1232 m p575 tmp)
  have n1324 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => c103238 m tmp n588)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => neg_eq_left tmp n1324)
  have n586 : ¬ m.v 83 ≤ m.v 94 := (fun tmp => c1228 m p575 tmp)
  have n1176 : ¬ m.v 19 ≤ m.v 94 := (fun tmp => c103241 m tmp n586)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => neg_eq_left tmp n1176)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c362 m tmp n178)
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c329 m tmp n131)
  have n174 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c352 m p159 tmp)
  have p173 : m.v 14 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n174 tmp)
  have p64 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101886 m p173 tmp)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c231 m tmp n68)
  have n119 : ¬ m.v 14 ≤ m.v 94 := (fun tmp => c238 m p112 tmp)
  have p118 : m.v 94 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n119 tmp)
  have p1683 : m.v 94 ≤ m.v 10 := Classical.byContradiction (fun tmp => neg_trans p118 p64 tmp)
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c1212 m p575 tmp)
  have n1312 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => neg_trans p1683 tmp n578)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => neg_eq_left tmp n1312)
  have n121 : ¬ m.v 11 ≤ m.v 94 := (fun tmp => c242 m p112 tmp)
  have p120 : m.v 94 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n121 tmp)
  have n1164 : ¬ m.v 11 ≤ m.v 158 := (fun tmp => neg_trans p120 tmp n578)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => neg_eq_left tmp n1164)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n70 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c134 m p66 tmp)
  have p69 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n70 tmp)
  have n598 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c1254 m p589 tmp)
  have p597 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n598 tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p597 p69 tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c2718 m tmp p1072)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have p134 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n135 tmp)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have p1060 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p591 p134 tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c2692 m tmp p1060)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c586 m tmp n284)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c555 m tmp n130)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c550 m p267 tmp)
  have n602 : ¬ m.v 83 ≤ m.v 87 := (fun tmp => c1262 m p589 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c103239 m tmp n602)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n600 : ¬ m.v 83 ≤ m.v 95 := (fun tmp => c1258 m p589 tmp)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103242 m tmp n600)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans p69 tmp n598)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c361 m tmp n178)
  have n190 : ¬ m.v 12 ≤ m.v 15 := (fun tmp => c384 m p175 tmp)
  have p189 : m.v 15 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n190 tmp)
  have p79 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101920 m p189 tmp)
  have p1720 : m.v 95 ≤ m.v 10 := Classical.byContradiction (fun tmp => neg_trans p134 p79 tmp)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => neg_trans p1720 tmp n592)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c274 m p128 tmp)
  have p136 : m.v 95 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n137 tmp)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => neg_trans p136 tmp n592)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans p134 tmp n592)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c1206 m p575 tmp)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c585 m tmp n284)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c584 m p282 tmp)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1238 m p589 tmp)
  have n53 : ¬ 1 < m.q 87 := (fun tmp => c132 m tmp n68)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c101 m tmp n53)
  have n57 : ¬ m.v 14 ≤ m.v 86 := (fun tmp => c108 m p50 tmp)
  have n127 : ¬ m.v 11 ≤ m.v 14 := (fun tmp => c254 m p112 tmp)
  have p126 : m.v 14 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n127 tmp)
  have n1694 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => neg_trans p126 tmp n57)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => neg_eq_left tmp n1694)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116 m p50 tmp)
  have n2434 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => neg_trans p126 tmp n61)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => neg_eq_left tmp n2434)
  have n125 : ¬ m.v 11 ≤ m.v 30 := (fun tmp => c250 m p112 tmp)
  have n2422 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c101399 m tmp n125)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => neg_eq_left tmp n2422)
  have n1682 : ¬ m.v 10 ≤ m.v 94 := (fun tmp => c101411 m tmp n121)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => neg_eq_left tmp n1682)
  have n72 : ¬ m.v 15 ≤ m.v 87 := (fun tmp => c138 m p66 tmp)
  have p142 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101921 m p189 tmp)
  have n1731 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => neg_trans p142 tmp n72)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => neg_eq_left tmp n1731)
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c146 m p66 tmp)
  have n2471 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => neg_trans p142 tmp n76)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => neg_eq_left tmp n2471)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c98 m p50 tmp)
  have n141 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c282 m p128 tmp)
  have n2459 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c101400 m tmp n141)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => neg_eq_left tmp n2459)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c101412 m tmp n137)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c226 m p112 tmp)
  have n80 : ¬ m.v 10 ≤ m.v 15 := (fun tmp => c101644 m tmp n190)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c155 m tmp n80)
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c260 m p128 tmp)
  have n1079 : ¬ m.outer 83 := (fun tmp => c106976 m tmp n2482 n2445 n1630 n1838 n1727 n1618 n1629 n1801 n1690 n1617 p426 p417 n1702 n409 n1187 n1813 n3136 n2035 n3124 n2023 n1739 n3148 n1335 p323 n3161 n2060 n424 n1224 n3173 n1850 n2072 n314 n3185 n1372 n330 p589 p1078 p1744 n178)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2749 m tmp n1079 p1077)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2757 m tmp n1079 p1077)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 tmp n2421 n2433 n2445)
  have p1742 : m.v 15 = m.v 83 := Classical.byContradiction (fun tmp => c101085 m n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 tmp n2458 n2470 n2482)
  have p1706 : m.v 14 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1705 tmp)
  have p1707 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p1705 tmp)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => c4292 m p1705 tmp)
  have p1743 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1742 tmp)
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => c4382 m p1742 tmp)
  have p236 : m.v 14 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1706 p1744 tmp)
  have p235 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p1743 p1707 tmp)
  have n222 : ¬ m.q 119 < 1 := (fun tmp => c478 m tmp p236)
  have n209 : ¬ 1 < m.q 119 := (fun tmp => c477 m tmp p235)
  have p223 : m.q 119 = 1 := Classical.byContradiction (fun tmp => c451 m n209 n222 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c455 m n222 tmp)
  have p232 : m.v 15 ≤ m.v 55 := Classical.byContradiction (fun tmp => c471 m p223 tmp)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c792 m p224 tmp)
  have n391 : ¬ m.v 23 ≤ m.v 22 := (fun tmp => c813 m p224 tmp)
  have p1714 : m.v 159 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p1060 p232 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have p392 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n391)
  have p1708 : m.outer 158 := Classical.byContradiction (fun tmp => c4267 m p1705 tmp p1714)
  have p485 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n484)
  have p3409 : m.v 38 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p323 p392 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c4262 m p1705 p1708 tmp)
  have p3557 : m.v 38 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p417 p485 tmp)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1709 tmp)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => neg_trans p323 tmp n1709)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans p3557 tmp n1709)
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => neg_trans p3409 tmp n1709)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => neg_trans p417 tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c106975 m tmp n2085 n1863 n1752 n1630 n1838 n1727 n1618 p426 n1739 n3161 n2060 n424 n3173 n1850 n2072 n3185 n330 n283)
  have p851 : m.q 1254 < 1 := Classical.byContradiction (fun tmp => c1817 m tmp n719)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1814 m p851 tmp)
  have n864 : ¬ m.v 156 ≤ m.v 158 := (fun tmp => c1840 m p851 tmp)
  have p1642 : m.v 38 = m.v 158 := Classical.byContradiction (fun tmp => c101093 m n268 n314 n409 n852 n1617 n1629 tmp n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 n3148)
  have n1637 : ¬ m.v 38 ≤ m.v 158 := (fun tmp => neg_trans p1710 tmp n864)
  exact neg_eq_left p1642 n1637

theorem c106979 (m : Model) : m.v 21 ≤ m.v 84 → ¬ m.v 13 = m.v 19 → m.v 28 ≤ m.v 21 → ¬ m.v 13 = m.v 83 → m.v 84 ≤ m.v 28 → ¬ 1 < m.q 670 → ¬ 1 < m.q 167 → False := by
  intro p1410 n2408 p3113 n1668 p1078 n269 n177
  have n254 : ¬ 1 < m.q 669 := (fun tmp => c1178 m tmp n269)
  have p547 : m.q 668 < 1 := Classical.byContradiction (fun tmp => c1145 m tmp n254)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c1168 m p547 tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n560 tmp)
  have p561 : m.q 669 < 1 := Classical.byContradiction (fun tmp => c1177 m tmp n269)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c1174 m p561 tmp)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have n53 : ¬ 1 < m.q 87 := (fun tmp => c132 m tmp n68)
  have n37 : ¬ 1 < m.q 86 := (fun tmp => c102 m tmp n53)
  have p34 : m.q 85 < 1 := Classical.byContradiction (fun tmp => c69 m tmp n37)
  have n39 : ¬ m.v 21 ≤ m.v 85 := (fun tmp => c72 m p34 tmp)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c658 m tmp n177)
  have p297 : m.q 165 < 1 := Classical.byContradiction (fun tmp => c621 m tmp n161)
  have n312 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c644 m p297 tmp)
  have p311 : m.v 21 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n312 tmp)
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c102432 m p311 tmp)
  have n1657 : ¬ m.v 11 ≤ m.v 85 := (fun tmp => neg_trans p2398 tmp n39)
  have n1656 : ¬ m.v 11 = m.v 85 := (fun tmp => neg_eq_left tmp n1657)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c588 m tmp n177)
  have n114 : ¬ 1 < m.q 158 := (fun tmp => c556 m tmp n130)
  have p252 : m.q 157 < 1 := Classical.byContradiction (fun tmp => c521 m tmp n114)
  have n266 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c544 m p252 tmp)
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n266 tmp)
  have n1287 : ¬ m.v 19 ≤ m.v 85 := (fun tmp => neg_trans p265 tmp n39)
  have n1286 : ¬ m.v 19 = m.v 85 := (fun tmp => neg_eq_left tmp n1287)
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c232 m tmp n68)
  have p96 : m.q 93 < 1 := Classical.byContradiction (fun tmp => c197 m tmp n52)
  have n105 : ¬ m.v 11 ≤ m.v 93 := (fun tmp => c208 m p96 tmp)
  have n1645 : ¬ m.v 10 ≤ m.v 93 := (fun tmp => c101410 m tmp n105)
  have n1644 : ¬ m.v 10 = m.v 93 := (fun tmp => neg_eq_left tmp n1645)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c330 m tmp n131)
  have p144 : m.q 101 < 1 := Classical.byContradiction (fun tmp => c295 m tmp n115)
  have n148 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c298 m p144 tmp)
  have p147 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n148 tmp)
  have n310 : ¬ m.v 20 ≤ m.v 37 := (fun tmp => c640 m p297 tmp)
  have p309 : m.v 37 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n310 tmp)
  have p1142 : m.v 101 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_trans p147 p309 tmp)
  have n1138 : ¬ m.v 19 = m.v 93 := (fun tmp => c2886 m tmp p1142)
  have n264 : ¬ m.v 19 ≤ m.v 29 := (fun tmp => c540 m p252 tmp)
  have n2385 : ¬ m.v 10 ≤ m.v 29 := (fun tmp => c101962 m tmp n264)
  have n2384 : ¬ m.v 10 = m.v 29 := (fun tmp => neg_eq_left tmp n2385)
  have n260 : ¬ m.v 19 ≤ m.v 157 := (fun tmp => c532 m p252 tmp)
  have n1127 : ¬ m.v 11 ≤ m.v 157 := (fun tmp => c102007 m tmp n260)
  have n1126 : ¬ m.v 11 = m.v 157 := (fun tmp => neg_eq_left tmp n1127)
  have n1275 : ¬ m.v 10 ≤ m.v 157 := (fun tmp => c101977 m tmp n260)
  have n1274 : ¬ m.v 10 = m.v 157 := (fun tmp => neg_eq_left tmp n1275)
  have n2397 : ¬ m.v 11 ≤ m.v 21 := (fun tmp => c102221 m tmp n312)
  have n2396 : ¬ m.v 11 = m.v 21 := (fun tmp => neg_eq_left tmp n2397)
  have n47 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c102191 m tmp n312)
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c89 m tmp n47)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p132 p291 tmp)
  have n1073 : ¬ m.v 21 = m.v 93 := (fun tmp => c2713 m tmp p1072)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have p138 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n139 tmp)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c590 m p282 tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n286 tmp)
  have p1060 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p285 p138 tmp)
  have n1061 : ¬ m.v 13 = m.v 157 := (fun tmp => c2687 m tmp p1060)
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c192 m p96 tmp)
  have n262 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c536 m p252 tmp)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c516 m p252 tmp)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p1410 p559 tmp)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => neg_trans tmp p1410 n560)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3113 p1410 tmp)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans p1299 tmp n262)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c106973 m tmp p1078 p1077)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  exact c101083 m n35 n97 n253 n562 n1061 n1073 n1086 n1126 n1138 n1150 n1274 n1286 n1298 n1644 n1656 n1668 n2384 n2396 n2408

theorem c106980 (m : Model) : ¬ m.v 85 ≤ m.v 37 → ¬ m.v 21 = m.v 84 → m.q 677 < 1 → ¬ m.v 13 = m.v 20 → ¬ m.v 13 = m.v 84 → m.q 167 < 1 → False := by
  intro n1118 n1409 p603 n2519 n1779 p329
  have n616 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c1294 m p603 tmp)
  have p615 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n616 tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c1268 m p603 tmp)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c684 m tmp p329)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c658 m tmp n177)
  have p297 : m.q 165 < 1 := Classical.byContradiction (fun tmp => c621 m tmp n161)
  have n312 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c644 m p297 tmp)
  have p311 : m.v 21 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n312 tmp)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have n53 : ¬ 1 < m.q 87 := (fun tmp => c132 m tmp n68)
  have n37 : ¬ 1 < m.q 86 := (fun tmp => c102 m tmp n53)
  have p34 : m.q 85 < 1 := Classical.byContradiction (fun tmp => c69 m tmp n37)
  have n39 : ¬ m.v 21 ≤ m.v 85 := (fun tmp => c72 m p34 tmp)
  have n1398 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => neg_trans p311 tmp n39)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1398)
  have p2509 : m.v 21 ≤ m.v 12 := Classical.byContradiction (fun tmp => c102433 m p311 tmp)
  have n1768 : ¬ m.v 12 ≤ m.v 85 := (fun tmp => neg_trans p2509 tmp n39)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => neg_eq_left tmp n1768)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c330 m tmp n131)
  have p144 : m.q 101 < 1 := Classical.byContradiction (fun tmp => c295 m tmp n115)
  have n148 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c298 m p144 tmp)
  have n310 : ¬ m.v 20 ≤ m.v 37 := (fun tmp => c640 m p297 tmp)
  have p309 : m.v 37 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n310 tmp)
  have n1141 : ¬ m.v 20 ≤ m.v 101 := (fun tmp => neg_trans p309 tmp n148)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => neg_eq_left tmp n1141)
  have n152 : ¬ m.v 12 ≤ m.v 101 := (fun tmp => c306 m p144 tmp)
  have n1756 : ¬ m.v 10 ≤ m.v 101 := (fun tmp => c101663 m tmp n152)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => neg_eq_left tmp n1756)
  have n2508 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c102248 m tmp n312)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2508)
  have n47 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c102191 m tmp n312)
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c89 m tmp n47)
  have n2496 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => c102197 m tmp n310)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2496)
  have n306 : ¬ m.v 20 ≤ m.v 165 := (fun tmp => c632 m p297 tmp)
  have n1129 : ¬ m.v 12 ≤ m.v 165 := (fun tmp => c102267 m tmp n306)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => neg_eq_left tmp n1129)
  have n1386 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => c102212 m tmp n306)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1386)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c359 m tmp n177)
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c364 m p175 tmp)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have n1108 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans p339 tmp n180)
  have p1109 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n1108 tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c2803 m tmp p1109)
  have n186 : ¬ m.v 15 ≤ m.v 39 := (fun tmp => c376 m p175 tmp)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have p333 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have n1096 : ¬ m.v 15 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n186)
  have p1097 : m.v 167 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n1096 tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c2777 m tmp p1097)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c292 m p144 tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c616 m p297 tmp)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans p615 tmp n1118)
  have p1160 : m.v 37 = m.v 84 := Classical.byContradiction (fun tmp => c101086 m n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 tmp n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 n2519)
  exact neg_eq_right p1160 n1155

theorem c106989 (m : Model) : ¬ m.v 29 ≤ m.v 92 → ¬ m.v 21 = m.v 28 → ¬ m.v 37 = m.v 92 → ¬ m.v 37 = m.v 157 → ¬ m.v 37 = m.v 93 → ¬ m.v 21 = m.v 156 → m.q 229 < 1 → m.v 156 ≤ m.v 92 → ¬ m.v 13 ≤ m.v 20 → ¬ 1 < m.q 167 → False := by
  intro n1413 n3111 n1308 n1641 n1271 n2011 p393 p549 n2520 n177
  have p1066 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c102350 m tmp)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c588 m tmp n177)
  have n114 : ¬ 1 < m.q 158 := (fun tmp => c556 m tmp n130)
  have p252 : m.q 157 < 1 := Classical.byContradiction (fun tmp => c521 m tmp n114)
  have n256 : ¬ m.v 29 ≤ m.v 157 := (fun tmp => c524 m p252 tmp)
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n256 tmp)
  have n407 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c846 m p393 tmp)
  have n1770 : ¬ m.v 28 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n407)
  have n1776 : ¬ m.v 28 = m.v 157 := (fun tmp => neg_eq_left tmp n1770)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c232 m tmp n68)
  have p96 : m.q 93 < 1 := Classical.byContradiction (fun tmp => c197 m tmp n52)
  have n101 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c200 m p96 tmp)
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n101 tmp)
  have n1400 : ¬ m.v 28 ≤ m.v 93 := (fun tmp => neg_trans tmp p100 n407)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => neg_eq_left tmp n1400)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c658 m tmp n177)
  have p297 : m.q 165 < 1 := Classical.byContradiction (fun tmp => c621 m tmp n161)
  have n302 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c624 m p297 tmp)
  have p301 : m.v 165 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n302 tmp)
  have n405 : ¬ m.v 28 ≤ m.v 37 := (fun tmp => c842 m p393 tmp)
  have n1659 : ¬ m.v 28 ≤ m.v 165 := (fun tmp => neg_trans tmp p301 n405)
  have n1665 : ¬ m.v 28 = m.v 165 := (fun tmp => neg_eq_left tmp n1659)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c330 m tmp n131)
  have p144 : m.q 101 < 1 := Classical.byContradiction (fun tmp => c295 m tmp n115)
  have n148 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c298 m p144 tmp)
  have p147 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n148 tmp)
  have n1289 : ¬ m.v 28 ≤ m.v 101 := (fun tmp => neg_trans tmp p147 n405)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => neg_eq_left tmp n1289)
  have n403 : ¬ m.v 29 ≤ m.v 37 := (fun tmp => c838 m p393 tmp)
  have n1622 : ¬ m.v 29 ≤ m.v 165 := (fun tmp => neg_trans tmp p301 n403)
  have n1628 : ¬ m.v 29 = m.v 165 := (fun tmp => neg_eq_left tmp n1622)
  have n1252 : ¬ m.v 29 ≤ m.v 101 := (fun tmp => neg_trans tmp p147 n403)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => neg_eq_left tmp n1252)
  have n308 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c636 m p297 tmp)
  have p307 : m.v 37 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n308 tmp)
  have n397 : ¬ m.v 37 ≤ m.v 229 := (fun tmp => c826 m p393 tmp)
  have n1610 : ¬ m.v 21 ≤ m.v 229 := (fun tmp => neg_trans p307 tmp n397)
  have n1616 : ¬ m.v 21 = m.v 229 := (fun tmp => neg_eq_left tmp n1610)
  have n154 : ¬ m.v 13 ≤ m.v 37 := (fun tmp => c310 m p144 tmp)
  have p153 : m.v 37 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n154 tmp)
  have n1240 : ¬ m.v 13 ≤ m.v 229 := (fun tmp => neg_trans p153 tmp n397)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => neg_eq_left tmp n1240)
  have n310 : ¬ m.v 20 ≤ m.v 37 := (fun tmp => c640 m p297 tmp)
  have p309 : m.v 37 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n310 tmp)
  have n1647 : ¬ m.v 20 ≤ m.v 229 := (fun tmp => neg_trans p309 tmp n397)
  have n1653 : ¬ m.v 20 = m.v 229 := (fun tmp => neg_eq_left tmp n1647)
  have n266 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c544 m p252 tmp)
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n266 tmp)
  have p3089 : m.v 37 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p307 p265 tmp)
  have n1758 : ¬ m.v 19 ≤ m.v 229 := (fun tmp => neg_trans p3089 tmp n397)
  have n1764 : ¬ m.v 19 = m.v 229 := (fun tmp => neg_eq_left tmp n1758)
  have n156 : ¬ m.v 12 ≤ m.v 37 := (fun tmp => c314 m p144 tmp)
  have p155 : m.v 37 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have n1277 : ¬ m.v 12 ≤ m.v 229 := (fun tmp => neg_trans p155 tmp n397)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => neg_eq_left tmp n1277)
  have p2719 : m.v 37 ≤ m.v 11 := Classical.byContradiction (fun tmp => c102921 m p309 tmp)
  have n1388 : ¬ m.v 11 ≤ m.v 229 := (fun tmp => neg_trans p2719 tmp n397)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => neg_eq_left tmp n1388)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c820 m p393 tmp)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => neg_trans tmp p1066 n2520)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c101864 m tmp n2520)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have n103 : ¬ m.v 13 ≤ m.v 93 := (fun tmp => c204 m p96 tmp)
  have n158 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c318 m p144 tmp)
  have p157 : m.v 13 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n158 tmp)
  have n1990 : ¬ m.v 12 ≤ m.v 93 := (fun tmp => neg_trans p157 tmp n103)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => neg_eq_left tmp n1990)
  have n107 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c212 m p96 tmp)
  have n2730 : ¬ m.v 12 ≤ m.v 29 := (fun tmp => neg_trans p157 tmp n107)
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => neg_eq_left tmp n2730)
  have n312 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c644 m p297 tmp)
  have p311 : m.v 21 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n312 tmp)
  have n262 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c536 m p252 tmp)
  have n3100 : ¬ m.v 20 ≤ m.v 29 := (fun tmp => neg_trans p311 tmp n262)
  have n3099 : ¬ m.v 20 = m.v 29 := (fun tmp => neg_eq_left tmp n3100)
  have n258 : ¬ m.v 21 ≤ m.v 157 := (fun tmp => c528 m p252 tmp)
  have n1992 : ¬ m.v 20 ≤ m.v 157 := (fun tmp => neg_trans p311 tmp n258)
  have n1998 : ¬ m.v 20 = m.v 157 := (fun tmp => neg_eq_left tmp n1992)
  have n152 : ¬ m.v 12 ≤ m.v 101 := (fun tmp => c306 m p144 tmp)
  have n1978 : ¬ m.v 11 ≤ m.v 101 := (fun tmp => c101693 m tmp n152)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => neg_eq_left tmp n1978)
  have n3088 : ¬ m.v 19 ≤ m.v 37 := (fun tmp => c102291 m tmp n310)
  have n3087 : ¬ m.v 19 = m.v 37 := (fun tmp => neg_eq_left tmp n3088)
  have n2718 : ¬ m.v 11 ≤ m.v 37 := (fun tmp => c102227 m tmp n310)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => neg_eq_left tmp n2718)
  have n306 : ¬ m.v 20 ≤ m.v 165 := (fun tmp => c632 m p297 tmp)
  have n1980 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => c102303 m tmp n306)
  have n1986 : ¬ m.v 19 = m.v 165 := (fun tmp => neg_eq_left tmp n1980)
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c192 m p96 tmp)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c516 m p252 tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c292 m p144 tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c616 m p297 tmp)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => neg_eq_left tmp n1413)
  have n1783 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1413)
  have p688 : m.q 741 = 1 := Classical.byContradiction (fun tmp => c101089 m n97 n145 n394 tmp n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 n1419 n1977 n1989 n2001 n2717 n2729 n2741)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => neg_eq_left tmp n1783)
  have n687 : ¬ m.q 741 < 1 := (fun tmp => c1460 m tmp p688)
  have p695 : m.v 92 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1475 m p688 tmp)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1461 m n687 tmp)
  have n1302 : ¬ m.v 37 ≤ m.v 92 := (fun tmp => neg_trans tmp p695 n397)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c1783 m p689 tmp)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1302)
  have p1678 : m.v 37 = m.v 156 := Classical.byContradiction (fun tmp => c101092 m n253 n298 n394 n838 n1616 n1628 n1641 n1653 n1665 tmp n1764 n1776 n1789 n1986 n1998 n2011 n3087 n3099 n3111)
  exact neg_eq_left p1678 n1672

theorem c106994 (m : Model) : ¬ m.v 84 ≤ m.v 28 → ¬ m.v 39 = m.v 84 → ¬ m.v 39 = m.v 87 → m.v 15 ≤ m.v 28 → ¬ m.q 679 = 1 → m.v 23 ≤ m.v 28 → m.q 167 < 1 → False := by
  intro n1078 n1234 n1125 p2816 n632 p3186 p329
  have n2595 : ¬ m.v 20 ≤ m.v 15 := (fun tmp => c102280 m tmp p2816)
  have n2593 : ¬ m.v 15 = m.v 20 := (fun tmp => neg_eq_right tmp n2595)
  have n344 : ¬ m.v 20 ≤ m.v 23 := (fun tmp => c714 m p329 tmp)
  have p343 : m.v 23 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n344 tmp)
  have p2583 : m.v 23 ≤ m.v 12 := Classical.byContradiction (fun tmp => c102507 m p343 tmp)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c684 m tmp p329)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n70 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c134 m p66 tmp)
  have n1842 : ¬ m.v 12 ≤ m.v 87 := (fun tmp => neg_trans p2583 tmp n70)
  have n1841 : ¬ m.v 12 = m.v 87 := (fun tmp => neg_eq_left tmp n1842)
  have n1472 : ¬ m.v 20 ≤ m.v 87 := (fun tmp => neg_trans p343 tmp n70)
  have n1471 : ¬ m.v 20 = m.v 87 := (fun tmp => neg_eq_left tmp n1472)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c359 m tmp n177)
  have n184 : ¬ m.v 12 ≤ m.v 103 := (fun tmp => c372 m p175 tmp)
  have n1830 : ¬ m.v 10 ≤ m.v 103 := (fun tmp => c101665 m tmp n184)
  have n1829 : ¬ m.v 10 = m.v 103 := (fun tmp => neg_eq_left tmp n1830)
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c364 m p175 tmp)
  have n342 : ¬ m.v 20 ≤ m.v 39 := (fun tmp => c710 m p329 tmp)
  have p341 : m.v 39 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n342 tmp)
  have n1215 : ¬ m.v 20 ≤ m.v 103 := (fun tmp => neg_trans p341 tmp n180)
  have n1221 : ¬ m.v 20 = m.v 103 := (fun tmp => neg_eq_left tmp n1215)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have n1108 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans p339 tmp n180)
  have n1112 : ¬ m.v 23 = m.v 103 := (fun tmp => neg_eq_left tmp n1108)
  have n186 : ¬ m.v 15 ≤ m.v 39 := (fun tmp => c376 m p175 tmp)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have p333 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have n1096 : ¬ m.v 15 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n186)
  have n1100 : ¬ m.v 15 = m.v 167 := (fun tmp => neg_eq_left tmp n1096)
  have n2582 : ¬ m.v 12 ≤ m.v 23 := (fun tmp => c102250 m tmp n344)
  have n2581 : ¬ m.v 12 = m.v 23 := (fun tmp => neg_eq_left tmp n2582)
  have n78 : ¬ m.v 10 ≤ m.v 23 := (fun tmp => c102193 m tmp n344)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c151 m tmp n78)
  have n2570 : ¬ m.v 10 ≤ m.v 39 := (fun tmp => c102199 m tmp n342)
  have n2569 : ¬ m.v 10 = m.v 39 := (fun tmp => neg_eq_left tmp n2570)
  have n338 : ¬ m.v 20 ≤ m.v 167 := (fun tmp => c702 m p329 tmp)
  have n1203 : ¬ m.v 12 ≤ m.v 167 := (fun tmp => c102269 m tmp n338)
  have n1209 : ¬ m.v 12 = m.v 167 := (fun tmp => neg_eq_left tmp n1203)
  have n1460 : ¬ m.v 10 ≤ m.v 167 := (fun tmp => c102214 m tmp n338)
  have n1459 : ¬ m.v 10 = m.v 167 := (fun tmp => neg_eq_left tmp n1460)
  have n176 : ¬ m.q 103 = 1 := (fun tmp => c358 m p175 tmp)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n1485 : ¬ m.v 84 ≤ m.v 23 := (fun tmp => neg_trans tmp p3186 n1078)
  have n1855 : ¬ m.v 84 ≤ m.v 15 := (fun tmp => neg_trans tmp p2816 n1078)
  have n1483 : ¬ m.v 23 = m.v 84 := (fun tmp => neg_eq_right tmp n1485)
  have n1853 : ¬ m.v 15 = m.v 84 := (fun tmp => neg_eq_right tmp n1855)
  exact c101088 m n67 n176 n330 n632 n1100 n1112 n1125 n1209 n1221 n1234 n1459 n1471 n1483 n1829 n1841 n1853 n2569 n2581 n2593

theorem c106999 (m : Model) : m.v 21 ≤ m.v 84 → ¬ m.v 85 ≤ m.v 37 → m.v 31 = m.v 87 → ¬ 1 < m.q 175 → ¬ m.v 83 ≤ m.v 84 → ¬ m.q 670 = 1 → ¬ m.q 678 = 1 → m.q 677 < 1 → m.q 230 < 1 → m.v 21 = m.v 28 → m.q 167 < 1 → False := by
  intro p1410 n1118 p1088 n208 n560 n576 n618 p603 p408 p3111 p329
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2767 m tmp p1088)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c424 m tmp n208)
  have p191 : m.q 110 < 1 := Classical.byContradiction (fun tmp => c393 m tmp n178)
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c416 m p191 tmp)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c725 m tmp n208)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n560 tmp)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p3111 tmp)
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c880 m p408 tmp)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => neg_trans p3113 tmp n422)
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c876 m p408 tmp)
  have n3322 : ¬ m.v 21 ≤ m.v 38 := (fun tmp => neg_trans p3113 tmp n420)
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c872 m p408 tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n418 tmp)
  have p3112 : m.v 21 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3111 tmp)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c684 m tmp p329)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c657 m tmp n177)
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c680 m p313 tmp)
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n328 tmp)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have n53 : ¬ 1 < m.q 87 := (fun tmp => c132 m tmp n68)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c101 m tmp n53)
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c104 m p50 tmp)
  have n1435 : ¬ m.v 20 ≤ m.v 86 := (fun tmp => neg_trans p327 tmp n55)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => neg_eq_left tmp n1435)
  have p2435 : m.v 22 ≤ m.v 11 := Classical.byContradiction (fun tmp => c102469 m p327 tmp)
  have n1694 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => neg_trans p2435 tmp n55)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => neg_eq_left tmp n1694)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c588 m tmp n177)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c555 m tmp n130)
  have n281 : ¬ m.v 19 ≤ m.v 22 := (fun tmp => c578 m p267 tmp)
  have p280 : m.v 22 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n281 tmp)
  have n1324 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => neg_trans p280 tmp n55)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => neg_eq_left tmp n1324)
  have n57 : ¬ m.v 14 ≤ m.v 86 := (fun tmp => c108 m p50 tmp)
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c329 m tmp n131)
  have n174 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c352 m p159 tmp)
  have p173 : m.v 14 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n174 tmp)
  have n1805 : ¬ m.v 12 ≤ m.v 86 := (fun tmp => neg_trans p173 tmp n57)
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => neg_eq_left tmp n1805)
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c231 m tmp n68)
  have n121 : ¬ m.v 11 ≤ m.v 94 := (fun tmp => c242 m p112 tmp)
  have n1682 : ¬ m.v 10 ≤ m.v 94 := (fun tmp => c101411 m tmp n121)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => neg_eq_left tmp n1682)
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c332 m p159 tmp)
  have p163 : m.v 102 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n164 tmp)
  have n326 : ¬ m.v 20 ≤ m.v 38 := (fun tmp => c676 m p313 tmp)
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n326 tmp)
  have p1179 : m.v 102 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_trans p163 p325 tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c2976 m tmp p1179)
  have n1178 : ¬ m.v 20 ≤ m.v 102 := (fun tmp => neg_trans p325 tmp n164)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => neg_eq_left tmp n1178)
  have n279 : ¬ m.v 19 ≤ m.v 30 := (fun tmp => c574 m p267 tmp)
  have n2422 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c101963 m tmp n279)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => neg_eq_left tmp n2422)
  have n275 : ¬ m.v 19 ≤ m.v 158 := (fun tmp => c566 m p267 tmp)
  have n1164 : ¬ m.v 11 ≤ m.v 158 := (fun tmp => c102008 m tmp n275)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => neg_eq_left tmp n1164)
  have n1312 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => c101978 m tmp n275)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => neg_eq_left tmp n1312)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p132 p291 tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c2718 m tmp p1072)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have p138 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n139 tmp)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c590 m p282 tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n286 tmp)
  have p1060 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p285 p138 tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c2692 m tmp p1060)
  have n168 : ¬ m.v 12 ≤ m.v 102 := (fun tmp => c340 m p159 tmp)
  have n1793 : ¬ m.v 10 ≤ m.v 102 := (fun tmp => c101664 m tmp n168)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => neg_eq_left tmp n1793)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116 m p50 tmp)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c359 m tmp n177)
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c364 m p175 tmp)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have n1108 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans p339 tmp n180)
  have p1109 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n1108 tmp)
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c2808 m tmp p1109)
  have n186 : ¬ m.v 15 ≤ m.v 39 := (fun tmp => c376 m p175 tmp)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have p333 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have n1096 : ¬ m.v 15 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n186)
  have p1097 : m.v 167 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n1096 tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c2782 m tmp p1097)
  have n2545 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c102249 m tmp n328)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => neg_eq_left tmp n2545)
  have n2434 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => c102222 m tmp n328)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => neg_eq_left tmp n2434)
  have n63 : ¬ m.v 10 ≤ m.v 22 := (fun tmp => c102192 m tmp n328)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c121 m tmp n63)
  have n2533 : ¬ m.v 10 ≤ m.v 38 := (fun tmp => c102198 m tmp n326)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => neg_eq_left tmp n2533)
  have n322 : ¬ m.v 20 ≤ m.v 166 := (fun tmp => c668 m p313 tmp)
  have n1166 : ¬ m.v 12 ≤ m.v 166 := (fun tmp => c102268 m tmp n322)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => neg_eq_left tmp n1166)
  have n1423 : ¬ m.v 10 ≤ m.v 166 := (fun tmp => c102213 m tmp n322)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => neg_eq_left tmp n1423)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c226 m p112 tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c550 m p267 tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c324 m p159 tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c650 m p313 tmp)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p1410 p559 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3113 p1410 tmp)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans p1410 tmp n3322)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1410 tmp n360)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1299 tmp n3211)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2757 m p1088 tmp p1077)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => c2756 m p1088 p1079 tmp)
  have n1083 : ¬ m.v 86 ≤ m.v 30 := (fun tmp => c2760 m p1088 p1079 tmp)
  have n1411 : ¬ m.v 84 ≤ m.v 21 := (fun tmp => neg_trans tmp p3112 n1078)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => neg_trans tmp p417 n1083)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_right tmp n1411)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have p2558 : m.v 20 ≤ m.v 14 := Classical.byContradiction (fun tmp => c106915 m tmp n1446 n1124 n1087 n1187 n1197 n1074 n1062 n61 n1111 n560 n2544 n1099 n1434 n1323 n51 n2532 n2433 n1804 n1693 n1175 n113 n1681 n1184 n160 n1792 n576 n2421 n268 n1163 n1311 n314 n1172 n1422 n618)
  have n2520 : ¬ m.v 13 ≤ m.v 20 := (fun tmp => neg_trans tmp p2558 n205)
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_left tmp n2520)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c101871 m tmp n2520)
  have p1779 : m.v 13 = m.v 84 := Classical.byContradiction (fun tmp => c106980 m n1118 n1409 p603 n2519 tmp p329)
  exact neg_eq_left p1779 n1780

theorem c107009 (m : Model) : ¬ m.v 157 ≤ m.v 101 → ¬ m.v 93 = m.v 156 → m.v 157 ≤ m.v 156 → ¬ m.q 1253 = 1 → ¬ m.v 85 = m.v 156 → ¬ m.v 93 = m.v 165 → ¬ m.v 84 = m.v 157 → ¬ m.v 84 = m.v 93 → ¬ m.v 92 = m.v 157 → ¬ m.v 85 = m.v 229 → ¬ m.v 83 = m.v 101 → ¬ m.v 83 = m.v 229 → ¬ m.v 84 = m.v 229 → ¬ m.v 83 = m.v 165 → ¬ m.q 677 = 1 → ¬ m.q 741 = 1 → ¬ m.v 92 = m.v 165 → ¬ 1 < m.q 670 → ¬ m.v 85 = m.v 92 → False := by
  intro n2376 n2529 p849 n838 n2751 n2368 n2738 n3108 n2516 n2356 n3096 n2504 n2393 n2726 n604 n688 n2405 n269 n3121
  have n254 : ¬ 1 < m.q 669 := (fun tmp => c1178 m tmp n269)
  have p547 : m.q 668 < 1 := Classical.byContradiction (fun tmp => c1145 m tmp n254)
  have n548 : ¬ m.q 668 = 1 := (fun tmp => c1144 m p547 tmp)
  have p561 : m.q 669 < 1 := Classical.byContradiction (fun tmp => c1177 m tmp n269)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c1174 m p561 tmp)
  have n2381 : ¬ m.v 101 = m.v 157 := (fun tmp => neg_eq_right tmp n2376)
  have n2413 : ¬ m.v 156 ≤ m.v 101 := (fun tmp => neg_trans p849 tmp n2376)
  have p2418 : m.v 101 = m.v 156 := Classical.byContradiction (fun tmp => c9013 m n548 n562 n604 n688 n838 n2356 n2368 n2381 n2393 n2405 tmp n2504 n2516 n2529 n2726 n2738 n2751 n3096 n3108 n3121)
  exact neg_eq_right p2418 n2413

theorem c107012 (m : Model) : ¬ m.q 1263 = 1 → ¬ m.v 23 = m.v 29 → ¬ m.v 47 ≤ m.v 157 → ¬ m.v 23 = m.v 157 → ¬ m.v 31 = m.v 157 → ¬ m.v 29 = m.v 159 → ¬ m.v 21 = m.v 159 → ¬ m.v 31 = m.v 175 → ¬ m.v 23 = m.v 239 → ¬ m.v 29 = m.v 175 → ¬ m.v 19 = m.v 175 → m.v 175 ≤ m.v 47 → ¬ m.q 159 = 1 → ¬ m.v 21 = m.v 31 → ¬ m.v 19 = m.v 47 → ¬ m.q 175 = 1 → ¬ m.v 21 = m.v 239 → ¬ m.v 19 = m.v 239 → ¬ m.q 239 = 1 → ¬ m.q 157 = 1 → False := by
  intro n894 n3259 n1748 n2159 n1937 n1924 n2146 n1667 n1655 n1740 n2134 p365 n283 n3247 n3235 n362 n1728 n1912 n455 n253
  have p1749 : m.v 157 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n1748 tmp)
  have n1753 : ¬ m.v 47 = m.v 157 := (fun tmp => neg_eq_left tmp n1748)
  have p1680 : m.v 47 = m.v 159 := Classical.byContradiction (fun tmp => c9002 m n253 n283 n362 n455 n894 n1655 n1667 tmp n1728 n1740 n1753 n1912 n1924 n1937 n2134 n2146 n2159 n3235 n3247 n3259)
  have p1676 : m.v 47 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_eq_left p1680 tmp)
  have p906 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p1749 p1676 tmp)
  have p901 : m.v 175 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p365 p1676 tmp)
  have n893 : ¬ m.q 1263 < 1 := (fun tmp => c1934 m tmp p906)
  have n749 : ¬ 1 < m.q 1263 := (fun tmp => c1925 m tmp p901)
  exact c1905 m n749 n893 n894

theorem c107014 (m : Model) : 1 < m.q 1327 → ¬ m.v 47 ≤ m.v 303 → False := by
  intro p794 n505
  have p504 : m.v 303 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n505 tmp)
  have n457 : ¬ 1 < m.q 303 := (fun tmp => c1055 m tmp p504)
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c956 m tmp n457)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c758 m tmp n364)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c692 m tmp n208)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c658 m tmp n177)
  have p297 : m.q 165 < 1 := Classical.byContradiction (fun tmp => c621 m tmp n161)
  have n302 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c624 m p297 tmp)
  have p301 : m.v 165 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n302 tmp)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c889 m tmp n364)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1057 m tmp n505)
  have p501 : m.q 303 < 1 := Classical.byContradiction (fun tmp => c1047 m n457 tmp n502)
  have n507 : ¬ m.v 39 ≤ m.v 303 := (fun tmp => c1060 m p501 tmp)
  have p506 : m.v 303 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n507 tmp)
  have n2130 : ¬ m.v 28 ≤ m.v 303 := (fun tmp => neg_trans tmp p506 n435)
  have n2135 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_left tmp n2130)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have p454 : m.q 239 < 1 := Classical.byContradiction (fun tmp => c955 m tmp n457)
  have n469 : ¬ m.v 29 ≤ m.v 31 := (fun tmp => c980 m p454 tmp)
  have p468 : m.v 31 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n469 tmp)
  have n3507 : ¬ m.v 29 ≤ m.v 39 := (fun tmp => neg_trans p468 tmp n433)
  have n3506 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_left tmp n3507)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have n465 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c972 m p454 tmp)
  have p464 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n465 tmp)
  have n3495 : ¬ m.v 28 ≤ m.v 47 := (fun tmp => neg_trans tmp p464 n437)
  have n3494 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_left tmp n3495)
  have n461 : ¬ m.v 31 ≤ m.v 239 := (fun tmp => c964 m p454 tmp)
  have n2266 : ¬ m.v 31 ≤ m.v 229 := (fun tmp => c102895 m tmp n461)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_left tmp n2266)
  have n2155 : ¬ m.v 39 ≤ m.v 229 := (fun tmp => c103046 m tmp n507)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => neg_eq_left tmp n2155)
  have n2009 : ¬ m.v 47 ≤ m.v 231 := (fun tmp => c103116 m tmp n505)
  have n2013 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_left tmp n2009)
  have n467 : ¬ m.v 29 ≤ m.v 47 := (fun tmp => c976 m p454 tmp)
  have n2056 : ¬ m.v 29 ≤ m.v 303 := (fun tmp => neg_trans tmp p504 n467)
  have n2061 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_left tmp n2056)
  have p460 : m.v 239 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n461 tmp)
  have n2241 : ¬ m.v 28 ≤ m.v 239 := (fun tmp => neg_trans tmp p460 n437)
  have n2246 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_left tmp n2241)
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => c103113 m tmp n505)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => neg_eq_left tmp n2081)
  have n459 : ¬ m.v 47 ≤ m.v 239 := (fun tmp => c103122 m tmp n505)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c961 m tmp n459)
  have n509 : ¬ m.v 37 ≤ m.v 303 := (fun tmp => c1064 m p501 tmp)
  have n2068 : ¬ m.v 37 ≤ m.v 239 := (fun tmp => c102956 m tmp n509)
  have n2073 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_left tmp n2068)
  have n1996 : ¬ m.v 39 ≤ m.v 239 := (fun tmp => c103055 m tmp n507)
  have n2000 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_left tmp n1996)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c886 m p423 tmp)
  have n1984 : ¬ m.v 31 ≤ m.v 303 := (fun tmp => neg_trans tmp p504 n465)
  have n1988 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_left tmp n1984)
  have n463 : ¬ m.v 29 ≤ m.v 239 := (fun tmp => c968 m p454 tmp)
  have n2253 : ¬ m.v 29 ≤ m.v 231 := (fun tmp => c102805 m tmp n463)
  have n2258 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_left tmp n2253)
  have n399 : ¬ m.v 29 ≤ m.v 229 := (fun tmp => c102801 m tmp n463)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c831 m tmp n399)
  have n2142 : ¬ m.v 37 ≤ m.v 231 := (fun tmp => c102952 m tmp n509)
  have n2147 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_left tmp n2142)
  have p3518 : m.v 31 = m.v 37 := Classical.byContradiction (fun tmp => c101095 m n394 n424 n455 n502 n1988 n2000 n2013 n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 tmp)
  have p3520 : m.v 37 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_eq_right p3518 tmp)
  have n3371 : ¬ m.v 23 ≤ m.v 37 := (fun tmp => neg_trans tmp p3520 n292)
  have n2264 : ¬ m.v 23 ≤ m.v 165 := (fun tmp => neg_trans tmp p301 n3371)
  have n2270 : ¬ m.v 23 = m.v 165 := (fun tmp => neg_eq_left tmp n2264)
  have n3370 : ¬ m.v 23 = m.v 37 := (fun tmp => neg_eq_left tmp n3371)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c616 m p297 tmp)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c691 m tmp n208)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c757 m tmp n364)
  have n376 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c782 m p361 tmp)
  have p375 : m.v 23 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n376 tmp)
  have n3359 : ¬ m.v 21 ≤ m.v 39 := (fun tmp => neg_trans p375 tmp n340)
  have n3358 : ¬ m.v 21 = m.v 39 := (fun tmp => neg_eq_left tmp n3359)
  have p2242 : m.v 239 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n2241 tmp)
  have n2245 : ¬ m.v 20 = m.v 175 := (fun tmp => c5566 m tmp p2242)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have n515 : ¬ m.v 37 ≤ m.v 39 := (fun tmp => c1076 m p501 tmp)
  have p514 : m.v 39 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n515 tmp)
  have n1920 : ¬ m.v 37 ≤ m.v 167 := (fun tmp => neg_trans p514 tmp n334)
  have n1925 : ¬ m.v 37 = m.v 167 := (fun tmp => neg_eq_left tmp n1920)
  have n366 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c762 m p361 tmp)
  have n513 : ¬ m.v 37 ≤ m.v 47 := (fun tmp => c1072 m p501 tmp)
  have p512 : m.v 47 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n513 tmp)
  have n1846 : ¬ m.v 37 ≤ m.v 175 := (fun tmp => neg_trans p512 tmp n366)
  have n1851 : ¬ m.v 37 = m.v 175 := (fun tmp => neg_eq_left tmp n1846)
  have n342 : ¬ m.v 20 ≤ m.v 39 := (fun tmp => c710 m p329 tmp)
  have n511 : ¬ m.v 39 ≤ m.v 47 := (fun tmp => c1068 m p501 tmp)
  have p510 : m.v 47 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n511 tmp)
  have n3347 : ¬ m.v 20 ≤ m.v 47 := (fun tmp => neg_trans tmp p510 n342)
  have n3346 : ¬ m.v 20 = m.v 47 := (fun tmp => neg_eq_left tmp n3347)
  have n1774 : ¬ m.v 39 ≤ m.v 175 := (fun tmp => neg_trans p510 tmp n366)
  have n1778 : ¬ m.v 39 = m.v 175 := (fun tmp => neg_eq_left tmp n1774)
  have n1908 : ¬ m.v 20 ≤ m.v 303 := (fun tmp => neg_trans tmp p506 n342)
  have n1913 : ¬ m.v 20 = m.v 303 := (fun tmp => neg_eq_left tmp n1908)
  have n374 : ¬ m.v 21 ≤ m.v 47 := (fun tmp => c778 m p361 tmp)
  have n1834 : ¬ m.v 21 ≤ m.v 303 := (fun tmp => neg_trans tmp p504 n374)
  have n1839 : ¬ m.v 21 = m.v 303 := (fun tmp => neg_eq_left tmp n1834)
  have n372 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c774 m p361 tmp)
  have n1762 : ¬ m.v 23 ≤ m.v 303 := (fun tmp => neg_trans tmp p504 n372)
  have n1766 : ¬ m.v 23 = m.v 303 := (fun tmp => neg_eq_left tmp n1762)
  have p462 : m.v 239 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n463 tmp)
  have p2254 : m.v 231 ≤ m.v 29 := Classical.byContradiction (fun tmp => c105176 m p462 tmp)
  have n2257 : ¬ m.v 21 = m.v 167 := (fun tmp => c5592 m tmp p2254)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c754 m p361 tmp)
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c2001 m p794 tmp)
  have n941 : ¬ m.v 303 ≤ m.v 167 := (fun tmp => c2011 m p794 tmp)
  have n943 : ¬ m.v 303 ≤ m.v 165 := (fun tmp => c2015 m p794 tmp)
  have n1787 : ¬ m.v 47 ≤ m.v 167 := (fun tmp => neg_trans p504 tmp n941)
  have n1859 : ¬ m.v 47 ≤ m.v 165 := (fun tmp => neg_trans p504 tmp n943)
  have n1933 : ¬ m.v 39 ≤ m.v 165 := (fun tmp => neg_trans p506 tmp n943)
  have n1791 : ¬ m.v 47 = m.v 167 := (fun tmp => neg_eq_left tmp n1787)
  have n1864 : ¬ m.v 47 = m.v 165 := (fun tmp => neg_eq_left tmp n1859)
  have n1938 : ¬ m.v 39 = m.v 165 := (fun tmp => neg_eq_left tmp n1933)
  exact c9005 m n298 n330 n362 n502 n937 n1766 n1778 n1791 n1839 n1851 n1864 n1913 n1925 n1938 n2245 n2257 n2270 n3346 n3358 n3370

theorem c107015 (m : Model) : ¬ m.v 47 ≤ m.v 303 → False := by
  intro n505
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1057 m tmp n505)
  have p504 : m.v 303 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n505 tmp)
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => c103113 m tmp n505)
  have n2009 : ¬ m.v 47 ≤ m.v 231 := (fun tmp => c103116 m tmp n505)
  have n459 : ¬ m.v 47 ≤ m.v 239 := (fun tmp => c103122 m tmp n505)
  have n457 : ¬ 1 < m.q 303 := (fun tmp => c1055 m tmp p504)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => neg_eq_left tmp n2081)
  have n2013 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_left tmp n2009)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c961 m tmp n459)
  have p454 : m.q 239 < 1 := Classical.byContradiction (fun tmp => c955 m tmp n457)
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c956 m tmp n457)
  have p501 : m.q 303 < 1 := Classical.byContradiction (fun tmp => c1047 m n457 tmp n502)
  have n461 : ¬ m.v 31 ≤ m.v 239 := (fun tmp => c964 m p454 tmp)
  have n463 : ¬ m.v 29 ≤ m.v 239 := (fun tmp => c968 m p454 tmp)
  have n465 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c972 m p454 tmp)
  have n467 : ¬ m.v 29 ≤ m.v 47 := (fun tmp => c976 m p454 tmp)
  have n469 : ¬ m.v 29 ≤ m.v 31 := (fun tmp => c980 m p454 tmp)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c889 m tmp n364)
  have n507 : ¬ m.v 39 ≤ m.v 303 := (fun tmp => c1060 m p501 tmp)
  have n509 : ¬ m.v 37 ≤ m.v 303 := (fun tmp => c1064 m p501 tmp)
  have p460 : m.v 239 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n461 tmp)
  have n2266 : ¬ m.v 31 ≤ m.v 229 := (fun tmp => c102895 m tmp n461)
  have n399 : ¬ m.v 29 ≤ m.v 229 := (fun tmp => c102801 m tmp n463)
  have n2253 : ¬ m.v 29 ≤ m.v 231 := (fun tmp => c102805 m tmp n463)
  have p464 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n465 tmp)
  have n1984 : ¬ m.v 31 ≤ m.v 303 := (fun tmp => neg_trans tmp p504 n465)
  have n2056 : ¬ m.v 29 ≤ m.v 303 := (fun tmp => neg_trans tmp p504 n467)
  have p468 : m.v 31 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n469 tmp)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c886 m p423 tmp)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have p506 : m.v 303 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n507 tmp)
  have n2155 : ¬ m.v 39 ≤ m.v 229 := (fun tmp => c103046 m tmp n507)
  have n1996 : ¬ m.v 39 ≤ m.v 239 := (fun tmp => c103055 m tmp n507)
  have n2142 : ¬ m.v 37 ≤ m.v 231 := (fun tmp => c102952 m tmp n509)
  have n2068 : ¬ m.v 37 ≤ m.v 239 := (fun tmp => c102956 m tmp n509)
  have n2241 : ¬ m.v 28 ≤ m.v 239 := (fun tmp => neg_trans tmp p460 n437)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_left tmp n2266)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c831 m tmp n399)
  have n2258 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_left tmp n2253)
  have n3495 : ¬ m.v 28 ≤ m.v 47 := (fun tmp => neg_trans tmp p464 n437)
  have n1988 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_left tmp n1984)
  have n2061 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_left tmp n2056)
  have n3507 : ¬ m.v 29 ≤ m.v 39 := (fun tmp => neg_trans p468 tmp n433)
  have n2130 : ¬ m.v 28 ≤ m.v 303 := (fun tmp => neg_trans tmp p506 n435)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => neg_eq_left tmp n2155)
  have n2000 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_left tmp n1996)
  have n2147 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_left tmp n2142)
  have n2073 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_left tmp n2068)
  have n2246 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_left tmp n2241)
  have n3494 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_left tmp n3495)
  have n3506 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_left tmp n3507)
  have n2135 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_left tmp n2130)
  have p3518 : m.v 31 = m.v 37 := Classical.byContradiction (fun tmp => c101095 m n394 n424 n455 n502 n1988 n2000 n2013 n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 tmp)
  have n3528 : ¬ m.v 95 = m.v 101 := (fun tmp => c8702 m p3518 tmp)
  have n794 : ¬ 1 < m.q 1327 := (fun tmp => c107014 m tmp n505)
  have p792 : m.q 815 < 1 := Classical.byContradiction (fun tmp => c1691 m tmp n794)
  have n503 : ¬ 1 < m.q 815 := (fun tmp => c1692 m tmp n794)
  have n793 : ¬ m.q 815 = 1 := (fun tmp => c1690 m p792 tmp)
  have n796 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c1696 m p792 tmp)
  have n798 : ¬ m.v 103 ≤ m.v 303 := (fun tmp => c1700 m p792 tmp)
  have n800 : ¬ m.v 101 ≤ m.v 303 := (fun tmp => c1704 m p792 tmp)
  have p747 : m.q 751 < 1 := Classical.byContradiction (fun tmp => c1595 m tmp n503)
  have n456 : ¬ 1 < m.q 751 := (fun tmp => c1596 m tmp n503)
  have p795 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n796 tmp)
  have n2821 : ¬ m.v 111 ≤ m.v 229 := (fun tmp => c104051 m tmp n796)
  have n2749 : ¬ m.v 111 ≤ m.v 231 := (fun tmp => c104054 m tmp n796)
  have p797 : m.v 303 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n798 tmp)
  have n2895 : ¬ m.v 103 ≤ m.v 229 := (fun tmp => c103990 m tmp n798)
  have n721 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c103996 m tmp n798)
  have n2736 : ¬ m.v 103 ≤ m.v 239 := (fun tmp => c103999 m tmp n798)
  have n691 : ¬ m.v 101 ≤ m.v 229 := (fun tmp => c103902 m tmp n800)
  have n2882 : ¬ m.v 101 ≤ m.v 231 := (fun tmp => c103906 m tmp n800)
  have n2808 : ¬ m.v 101 ≤ m.v 239 := (fun tmp => c103910 m tmp n800)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1592 m p747 tmp)
  have n753 : ¬ m.v 95 ≤ m.v 239 := (fun tmp => c1604 m p747 tmp)
  have n755 : ¬ m.v 93 ≤ m.v 239 := (fun tmp => c1608 m p747 tmp)
  have n757 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c1612 m p747 tmp)
  have n759 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c1616 m p747 tmp)
  have n761 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c1620 m p747 tmp)
  have p717 : m.q 743 < 1 := Classical.byContradiction (fun tmp => c1529 m tmp n456)
  have n2796 : ¬ m.v 93 ≤ m.v 303 := (fun tmp => neg_trans tmp p795 n759)
  have n2724 : ¬ m.v 95 ≤ m.v 303 := (fun tmp => neg_trans tmp p795 n757)
  have n2826 : ¬ m.v 111 = m.v 229 := (fun tmp => neg_eq_left tmp n2821)
  have n2753 : ¬ m.v 111 = m.v 231 := (fun tmp => neg_eq_left tmp n2749)
  have p2737 : m.v 239 ≤ m.v 103 := Classical.byContradiction (fun tmp => c105688 m p797 tmp)
  have n2900 : ¬ m.v 103 = m.v 229 := (fun tmp => neg_eq_left tmp n2895)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1533 m tmp n721)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_left tmp n2736)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c1467 m tmp n691)
  have n2887 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_left tmp n2882)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_left tmp n2808)
  have n3006 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => c103854 m tmp n753)
  have n2993 : ¬ m.v 93 ≤ m.v 231 := (fun tmp => c103770 m tmp n755)
  have p756 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n757 tmp)
  have p760 : m.v 95 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n761 tmp)
  have n727 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c1544 m p717 tmp)
  have n729 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c1548 m p717 tmp)
  have n731 : ¬ m.v 92 ≤ m.v 95 := (fun tmp => c1552 m p717 tmp)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_left tmp n2796)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_left tmp n2724)
  have n2981 : ¬ m.v 92 ≤ m.v 239 := (fun tmp => neg_trans tmp p2737 n729)
  have n3011 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n3006)
  have n2998 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_left tmp n2993)
  have n3497 : ¬ m.v 92 ≤ m.v 111 := (fun tmp => neg_trans tmp p756 n731)
  have n3509 : ¬ m.v 93 ≤ m.v 103 := (fun tmp => neg_trans p760 tmp n727)
  have n2870 : ¬ m.v 92 ≤ m.v 303 := (fun tmp => neg_trans tmp p797 n729)
  have n2986 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_left tmp n2981)
  have n3503 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_left tmp n3497)
  have n3515 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_left tmp n3509)
  have n2875 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_left tmp n2870)
  exact c101099 m n688 n718 n748 n793 n2728 n2740 n2753 n2801 n2813 n2826 n2875 n2887 n2900 n2986 n2998 n3011 n3503 n3515 n3528

theorem c107016 (m : Model) : m.q 303 < 1 → False := by
  intro p501
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact c1056 m p501 p505

theorem c107017 (m : Model) : ¬ m.v 47 ≤ m.v 311 → False := by
  intro n2218
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact c103129 m p505 n2218

theorem c107018 (m : Model) : ¬ m.v 47 ≤ m.v 375 → False := by
  intro n538
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact c103130 m p505 n538

theorem c107019 (m : Model) : m.v 311 ≤ m.v 47 → False := by
  intro p2219
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact c106433 m p2219 p505

theorem c107020 (m : Model) : m.v 375 ≤ m.v 47 → False := by
  intro p537
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact c106712 m p537 p505

theorem c107021 (m : Model) : ¬ 1 < m.q 815 → False := by
  intro n503
  have n501 : ¬ m.q 303 < 1 := (fun tmp => c107016 m tmp)
  exact c1051 m n501 n503

theorem c107022 (m : Model) : ¬ 1 < m.q 311 → False := by
  intro n473
  have n501 : ¬ m.q 303 < 1 := (fun tmp => c107016 m tmp)
  exact c1053 m n501 n473

theorem c107023 (m : Model) : m.q 375 < 1 → False := by
  intro p532
  have p538 : m.v 47 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107018 m tmp)
  exact c1122 m p532 p538

theorem c107024 (m : Model) : m.v 47 = m.v 311 → False := by
  intro p2222
  have n2219 : ¬ m.v 311 ≤ m.v 47 := (fun tmp => c107019 m tmp)
  exact neg_eq_right p2222 n2219

theorem c107025 (m : Model) : m.q 375 = 1 → False := by
  intro p533
  have n537 : ¬ m.v 375 ≤ m.v 47 := (fun tmp => c107020 m tmp)
  exact c1124 m p533 n537

theorem c107027 (m : Model) : m.q 815 = 1 → False := by
  intro p793
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1689 m p503 p793

theorem c107028 (m : Model) : ¬ 1 < m.q 1327 → False := by
  intro n794
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1692 m p503 n794

theorem c107029 (m : Model) : ¬ 1 < m.q 823 → False := by
  intro n518
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1694 m p503 n518

theorem c107030 (m : Model) : m.v 303 ≤ m.v 111 → False := by
  intro p795
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1695 m p503 p795

theorem c107031 (m : Model) : m.v 303 ≤ m.v 103 → False := by
  intro p797
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1699 m p503 p797

theorem c107032 (m : Model) : m.v 303 ≤ m.v 101 → False := by
  intro p799
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1703 m p503 p799

theorem c107033 (m : Model) : m.v 111 ≤ m.v 103 → False := by
  intro p801
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1707 m p503 p801

theorem c107034 (m : Model) : m.v 111 ≤ m.v 101 → False := by
  intro p803
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1711 m p503 p803

theorem c107035 (m : Model) : m.v 103 ≤ m.v 101 → False := by
  intro p805
  have p503 : 1 < m.q 815 := Classical.byContradiction (fun tmp => c107021 m tmp)
  exact c1715 m p503 p805

theorem c107037 (m : Model) : m.q 311 = 1 → False := by
  intro p517
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1081 m p473 p517

theorem c107038 (m : Model) : ¬ 1 < m.q 375 → False := by
  intro n519
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1086 m p473 n519

theorem c107039 (m : Model) : m.v 311 ≤ m.v 55 → False := by
  intro p520
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1087 m p473 p520

theorem c107040 (m : Model) : m.v 311 ≤ m.v 39 → False := by
  intro p522
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1091 m p473 p522

theorem c107041 (m : Model) : m.v 311 ≤ m.v 38 → False := by
  intro p524
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1095 m p473 p524

theorem c107042 (m : Model) : m.v 55 ≤ m.v 39 → False := by
  intro p526
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1099 m p473 p526

theorem c107043 (m : Model) : m.v 55 ≤ m.v 38 → False := by
  intro p528
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1103 m p473 p528

theorem c107044 (m : Model) : m.v 39 ≤ m.v 38 → False := by
  intro p530
  have p473 : 1 < m.q 311 := Classical.byContradiction (fun tmp => c107022 m tmp)
  exact c1107 m p473 p530

theorem c107045 (m : Model) : ¬ 1 < m.q 887 → False := by
  intro n534
  have n532 : ¬ m.q 375 < 1 := (fun tmp => c107023 m tmp)
  exact c1115 m n532 n534

theorem c107047 (m : Model) : m.q 1327 = 1 → False := by
  intro p937
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2001 m p794 p937

theorem c107048 (m : Model) : ¬ 1 < m.q 1335 → False := by
  intro n809
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2006 m p794 n809

theorem c107049 (m : Model) : m.v 303 ≤ m.v 175 → False := by
  intro p939
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2007 m p794 p939

theorem c107050 (m : Model) : m.v 303 ≤ m.v 167 → False := by
  intro p941
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2011 m p794 p941

theorem c107051 (m : Model) : m.v 303 ≤ m.v 165 → False := by
  intro p943
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2015 m p794 p943

theorem c107052 (m : Model) : m.v 175 ≤ m.v 167 → False := by
  intro p945
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2019 m p794 p945

theorem c107053 (m : Model) : m.v 175 ≤ m.v 165 → False := by
  intro p947
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2023 m p794 p947

theorem c107054 (m : Model) : m.v 167 ≤ m.v 165 → False := by
  intro p949
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c2027 m p794 p949

theorem c107055 (m : Model) : m.v 183 ≤ m.v 165 → False := by
  intro p3611
  have p794 : 1 < m.q 1327 := Classical.byContradiction (fun tmp => c107028 m tmp)
  exact c106881 m p794 p3611

theorem c107057 (m : Model) : m.q 823 = 1 → False := by
  intro p808
  have p518 : 1 < m.q 823 := Classical.byContradiction (fun tmp => c107029 m tmp)
  exact c1721 m p518 p808

theorem c107058 (m : Model) : m.v 311 ≤ m.v 119 → False := by
  intro p810
  have p518 : 1 < m.q 823 := Classical.byContradiction (fun tmp => c107029 m tmp)
  exact c1727 m p518 p810

theorem c107060 (m : Model) : m.v 311 ≤ m.v 102 → False := by
  intro p814
  have p518 : 1 < m.q 823 := Classical.byContradiction (fun tmp => c107029 m tmp)
  exact c1735 m p518 p814

theorem c107061 (m : Model) : m.v 119 ≤ m.v 103 → False := by
  intro p816
  have p518 : 1 < m.q 823 := Classical.byContradiction (fun tmp => c107029 m tmp)
  exact c1739 m p518 p816

theorem c107062 (m : Model) : m.v 119 ≤ m.v 102 → False := by
  intro p818
  have p518 : 1 < m.q 823 := Classical.byContradiction (fun tmp => c107029 m tmp)
  exact c1743 m p518 p818

theorem c107063 (m : Model) : m.v 103 ≤ m.v 102 → False := by
  intro p820
  have p518 : 1 < m.q 823 := Classical.byContradiction (fun tmp => c107029 m tmp)
  exact c1747 m p518 p820

theorem c107064 (m : Model) : ¬ m.v 111 ≤ m.v 303 → False := by
  intro n796
  have n795 : ¬ m.v 303 ≤ m.v 111 := (fun tmp => c107030 m tmp)
  exact neg_total n796 n795

theorem c107065 (m : Model) : m.v 311 ≤ m.v 111 → False := by
  intro p2959
  have n795 : ¬ m.v 303 ≤ m.v 111 := (fun tmp => c107030 m tmp)
  exact c106308 m p2959 n795

theorem c107067 (m : Model) : ¬ m.v 103 ≤ m.v 303 → False := by
  intro n798
  have n797 : ¬ m.v 303 ≤ m.v 103 := (fun tmp => c107031 m tmp)
  exact neg_total n798 n797

theorem c107068 (m : Model) : m.v 375 ≤ m.v 103 → False := by
  intro p2947
  have n797 : ¬ m.v 303 ≤ m.v 103 := (fun tmp => c107031 m tmp)
  exact c106336 m p2947 n797

theorem c107069 (m : Model) : ¬ m.v 101 ≤ m.v 303 → False := by
  intro n800
  have n799 : ¬ m.v 303 ≤ m.v 101 := (fun tmp => c107032 m tmp)
  exact neg_total n800 n799

theorem c107070 (m : Model) : m.v 311 ≤ m.v 101 → False := by
  intro p3058
  have n799 : ¬ m.v 303 ≤ m.v 101 := (fun tmp => c107032 m tmp)
  exact c106304 m p3058 n799

theorem c107071 (m : Model) : m.v 375 ≤ m.v 101 → False := by
  intro p3021
  have n799 : ¬ m.v 303 ≤ m.v 101 := (fun tmp => c107032 m tmp)
  exact c106334 m p3021 n799

theorem c107072 (m : Model) : ¬ m.v 103 ≤ m.v 111 → False := by
  intro n802
  have n801 : ¬ m.v 111 ≤ m.v 103 := (fun tmp => c107033 m tmp)
  exact neg_total n802 n801

theorem c107073 (m : Model) : ¬ m.v 101 ≤ m.v 111 → False := by
  intro n804
  have n803 : ¬ m.v 111 ≤ m.v 101 := (fun tmp => c107034 m tmp)
  exact neg_total n804 n803

theorem c107074 (m : Model) : ¬ m.v 101 ≤ m.v 103 → False := by
  intro n806
  have n805 : ¬ m.v 103 ≤ m.v 101 := (fun tmp => c107035 m tmp)
  exact neg_total n806 n805

theorem c107076 (m : Model) : m.v 375 ≤ m.v 46 → False := by
  intro p539
  have p519 : 1 < m.q 375 := Classical.byContradiction (fun tmp => c107038 m tmp)
  exact c1125 m p519 p539

theorem c107077 (m : Model) : m.v 55 ≤ m.v 47 → False := by
  intro p541
  have p519 : 1 < m.q 375 := Classical.byContradiction (fun tmp => c107038 m tmp)
  exact c1129 m p519 p541

theorem c107078 (m : Model) : m.v 55 ≤ m.v 46 → False := by
  intro p543
  have p519 : 1 < m.q 375 := Classical.byContradiction (fun tmp => c107038 m tmp)
  exact c1133 m p519 p543

theorem c107079 (m : Model) : m.v 47 ≤ m.v 46 → False := by
  intro p545
  have p519 : 1 < m.q 375 := Classical.byContradiction (fun tmp => c107038 m tmp)
  exact c1137 m p519 p545

theorem c107080 (m : Model) : ¬ m.v 55 ≤ m.v 311 → False := by
  intro n521
  have n520 : ¬ m.v 311 ≤ m.v 55 := (fun tmp => c107039 m tmp)
  exact neg_total n521 n520

theorem c107082 (m : Model) : m.v 375 ≤ m.v 39 → False := by
  intro p2207
  have n522 : ¬ m.v 311 ≤ m.v 39 := (fun tmp => c107040 m tmp)
  exact c106598 m p2207 n522

theorem c107083 (m : Model) : ¬ m.v 38 ≤ m.v 311 → False := by
  intro n525
  have n524 : ¬ m.v 311 ≤ m.v 38 := (fun tmp => c107041 m tmp)
  exact neg_total n525 n524

theorem c107084 (m : Model) : m.v 375 ≤ m.v 38 → False := by
  intro p2244
  have n524 : ¬ m.v 311 ≤ m.v 38 := (fun tmp => c107041 m tmp)
  exact c106597 m p2244 n524

theorem c107085 (m : Model) : ¬ m.v 39 ≤ m.v 55 → False := by
  intro n527
  have n526 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107042 m tmp)
  exact neg_total n527 n526

theorem c107086 (m : Model) : ¬ m.v 38 ≤ m.v 55 → False := by
  intro n529
  have n528 : ¬ m.v 55 ≤ m.v 38 := (fun tmp => c107043 m tmp)
  exact neg_total n529 n528

theorem c107087 (m : Model) : ¬ m.v 38 ≤ m.v 39 → False := by
  intro n531
  have n530 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c107044 m tmp)
  exact neg_total n531 n530

theorem c107089 (m : Model) : m.q 887 = 1 → False := by
  intro p823
  have p534 : 1 < m.q 887 := Classical.byContradiction (fun tmp => c107045 m tmp)
  exact c1753 m p534 p823

theorem c107090 (m : Model) : ¬ 1 < m.q 1399 → False := by
  intro n824
  have p534 : 1 < m.q 887 := Classical.byContradiction (fun tmp => c107045 m tmp)
  exact c1756 m p534 n824

theorem c107093 (m : Model) : m.v 119 ≤ m.v 111 → False := by
  intro p831
  have p534 : 1 < m.q 887 := Classical.byContradiction (fun tmp => c107045 m tmp)
  exact c1769 m p534 p831

theorem c107094 (m : Model) : m.v 119 ≤ m.v 110 → False := by
  intro p833
  have p534 : 1 < m.q 887 := Classical.byContradiction (fun tmp => c107045 m tmp)
  exact c1773 m p534 p833

theorem c107095 (m : Model) : m.v 111 ≤ m.v 110 → False := by
  intro p835
  have p534 : 1 < m.q 887 := Classical.byContradiction (fun tmp => c107045 m tmp)
  exact c1777 m p534 p835

theorem c107097 (m : Model) : m.q 1335 = 1 → False := by
  intro p952
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2033 m p809 p952

theorem c107098 (m : Model) : m.v 311 ≤ m.v 183 → False := by
  intro p954
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2039 m p809 p954

theorem c107099 (m : Model) : m.v 311 ≤ m.v 167 → False := by
  intro p956
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2043 m p809 p956

theorem c107100 (m : Model) : m.v 311 ≤ m.v 166 → False := by
  intro p958
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2047 m p809 p958

theorem c107101 (m : Model) : m.v 183 ≤ m.v 167 → False := by
  intro p960
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2051 m p809 p960

theorem c107102 (m : Model) : m.v 183 ≤ m.v 166 → False := by
  intro p962
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2055 m p809 p962

theorem c107103 (m : Model) : m.v 167 ≤ m.v 166 → False := by
  intro p964
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c107048 m tmp)
  exact c2059 m p809 p964

theorem c107104 (m : Model) : ¬ m.v 175 ≤ m.v 303 → False := by
  intro n940
  have n939 : ¬ m.v 303 ≤ m.v 175 := (fun tmp => c107049 m tmp)
  exact neg_total n940 n939

theorem c107105 (m : Model) : m.v 311 ≤ m.v 175 → False := by
  intro p3329
  have n939 : ¬ m.v 303 ≤ m.v 175 := (fun tmp => c107049 m tmp)
  exact c106316 m p3329 n939

theorem c107107 (m : Model) : ¬ m.v 167 ≤ m.v 303 → False := by
  intro n942
  have n941 : ¬ m.v 303 ≤ m.v 167 := (fun tmp => c107050 m tmp)
  exact neg_total n942 n941

theorem c107108 (m : Model) : m.v 375 ≤ m.v 167 → False := by
  intro p3317
  have n941 : ¬ m.v 303 ≤ m.v 167 := (fun tmp => c107050 m tmp)
  exact c106344 m p3317 n941

theorem c107109 (m : Model) : ¬ m.v 165 ≤ m.v 303 → False := by
  intro n944
  have n943 : ¬ m.v 303 ≤ m.v 165 := (fun tmp => c107051 m tmp)
  exact neg_total n944 n943

theorem c107110 (m : Model) : m.v 311 ≤ m.v 165 → False := by
  intro p3428
  have n943 : ¬ m.v 303 ≤ m.v 165 := (fun tmp => c107051 m tmp)
  exact c106312 m p3428 n943

theorem c107111 (m : Model) : m.v 375 ≤ m.v 165 → False := by
  intro p3391
  have n943 : ¬ m.v 303 ≤ m.v 165 := (fun tmp => c107051 m tmp)
  exact c106342 m p3391 n943

theorem c107112 (m : Model) : ¬ m.v 167 ≤ m.v 175 → False := by
  intro n946
  have n945 : ¬ m.v 175 ≤ m.v 167 := (fun tmp => c107052 m tmp)
  exact neg_total n946 n945

theorem c107113 (m : Model) : ¬ m.v 165 ≤ m.v 175 → False := by
  intro n948
  have n947 : ¬ m.v 175 ≤ m.v 165 := (fun tmp => c107053 m tmp)
  exact neg_total n948 n947

theorem c107114 (m : Model) : ¬ m.v 165 ≤ m.v 167 → False := by
  intro n950
  have n949 : ¬ m.v 167 ≤ m.v 165 := (fun tmp => c107054 m tmp)
  exact neg_total n950 n949

theorem c107115 (m : Model) : m.v 165 = m.v 183 → False := by
  intro p3615
  have n3611 : ¬ m.v 183 ≤ m.v 165 := (fun tmp => c107055 m tmp)
  exact neg_eq_right p3615 n3611

theorem c107116 (m : Model) : ¬ m.v 165 ≤ m.v 183 → False := by
  intro n3610
  have n3611 : ¬ m.v 183 ≤ m.v 165 := (fun tmp => c107055 m tmp)
  exact neg_total n3610 n3611

theorem c107117 (m : Model) : ¬ m.v 119 ≤ m.v 311 → False := by
  intro n811
  have n810 : ¬ m.v 311 ≤ m.v 119 := (fun tmp => c107058 m tmp)
  exact neg_total n811 n810

theorem c107120 (m : Model) : m.v 375 ≤ m.v 102 → False := by
  intro p2984
  have n814 : ¬ m.v 311 ≤ m.v 102 := (fun tmp => c107060 m tmp)
  exact c106607 m p2984 n814

theorem c107121 (m : Model) : ¬ m.v 103 ≤ m.v 119 → False := by
  intro n817
  have n816 : ¬ m.v 119 ≤ m.v 103 := (fun tmp => c107061 m tmp)
  exact neg_total n817 n816

theorem c107122 (m : Model) : ¬ m.v 102 ≤ m.v 119 → False := by
  intro n819
  have n818 : ¬ m.v 119 ≤ m.v 102 := (fun tmp => c107062 m tmp)
  exact neg_total n819 n818

theorem c107123 (m : Model) : ¬ m.v 102 ≤ m.v 103 → False := by
  intro n821
  have n820 : ¬ m.v 103 ≤ m.v 102 := (fun tmp => c107063 m tmp)
  exact neg_total n821 n820

theorem c107124 (m : Model) : m.v 303 ≤ m.v 110 → False := by
  intro p3033
  have p796 : m.v 111 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107064 m tmp)
  have n835 : ¬ m.v 111 ≤ m.v 110 := (fun tmp => c107095 m tmp)
  exact neg_trans p796 p3033 n835

theorem c107127 (m : Model) : m.v 111 = m.v 311 → False := by
  intro p2962
  have n2959 : ¬ m.v 311 ≤ m.v 111 := (fun tmp => c107065 m tmp)
  exact neg_eq_right p2962 n2959

theorem c107128 (m : Model) : m.v 303 ≤ m.v 102 → False := by
  intro p3070
  have p798 : m.v 103 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107067 m tmp)
  have n820 : ¬ m.v 103 ≤ m.v 102 := (fun tmp => c107063 m tmp)
  exact neg_trans p798 p3070 n820

theorem c107131 (m : Model) : m.v 103 = m.v 375 → False := by
  intro p2950
  have n2947 : ¬ m.v 375 ≤ m.v 103 := (fun tmp => c107068 m tmp)
  exact neg_eq_right p2950 n2947

theorem c107132 (m : Model) : ¬ m.v 101 ≤ m.v 311 → False := by
  intro n3057
  have p800 : m.v 101 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107069 m tmp)
  exact c103915 m p800 n3057

theorem c107134 (m : Model) : m.v 101 = m.v 311 → False := by
  intro p3061
  have n3058 : ¬ m.v 311 ≤ m.v 101 := (fun tmp => c107070 m tmp)
  exact neg_eq_right p3061 n3058

theorem c107135 (m : Model) : m.v 101 = m.v 375 → False := by
  intro p3024
  have n3021 : ¬ m.v 375 ≤ m.v 101 := (fun tmp => c107071 m tmp)
  exact neg_eq_right p3024 n3021

theorem c107136 (m : Model) : m.v 111 ≤ m.v 102 → False := by
  intro p3621
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  have n820 : ¬ m.v 103 ≤ m.v 102 := (fun tmp => c107063 m tmp)
  exact neg_trans p802 p3621 n820

theorem c107137 (m : Model) : ¬ m.v 102 ≤ m.v 111 → False := by
  intro n3620
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p802 n3620

theorem c107138 (m : Model) : m.v 119 ≤ m.v 101 → False := by
  intro p3609
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  have n816 : ¬ m.v 119 ≤ m.v 103 := (fun tmp => c107061 m tmp)
  exact neg_trans p3609 p806 n816

theorem c107139 (m : Model) : ¬ m.v 101 ≤ m.v 119 → False := by
  intro n3608
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p806 p817 n3608

theorem c107141 (m : Model) : ¬ m.v 46 ≤ m.v 375 → False := by
  intro n540
  have n539 : ¬ m.v 375 ≤ m.v 46 := (fun tmp => c107076 m tmp)
  exact neg_total n540 n539

theorem c107142 (m : Model) : ¬ m.v 47 ≤ m.v 55 → False := by
  intro n542
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_total n542 n541

theorem c107143 (m : Model) : ¬ m.v 46 ≤ m.v 55 → False := by
  intro n544
  have n543 : ¬ m.v 55 ≤ m.v 46 := (fun tmp => c107078 m tmp)
  exact neg_total n544 n543

theorem c107144 (m : Model) : ¬ m.v 46 ≤ m.v 47 → False := by
  intro n546
  have n545 : ¬ m.v 47 ≤ m.v 46 := (fun tmp => c107079 m tmp)
  exact neg_total n546 n545

theorem c107145 (m : Model) : m.v 303 ≤ m.v 46 → False := by
  intro p2293
  have n545 : ¬ m.v 47 ≤ m.v 46 := (fun tmp => c107079 m tmp)
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact neg_trans p505 p2293 n545

theorem c107146 (m : Model) : m.v 311 ≤ m.v 46 → False := by
  intro p2256
  have n545 : ¬ m.v 47 ≤ m.v 46 := (fun tmp => c107079 m tmp)
  have p2218 : m.v 47 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107017 m tmp)
  exact neg_trans p2218 p2256 n545

theorem c107147 (m : Model) : ¬ m.v 46 ≤ m.v 311 → False := by
  intro n2255
  have p521 : m.v 55 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107080 m tmp)
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p521 n2255

theorem c107149 (m : Model) : m.v 39 = m.v 375 → False := by
  intro p2210
  have n2207 : ¬ m.v 375 ≤ m.v 39 := (fun tmp => c107082 m tmp)
  exact neg_eq_right p2210 n2207

theorem c107151 (m : Model) : m.v 38 = m.v 375 → False := by
  intro p2247
  have n2244 : ¬ m.v 375 ≤ m.v 38 := (fun tmp => c107084 m tmp)
  exact neg_eq_right p2247 n2244

theorem c107153 (m : Model) : m.q 1399 = 1 → False := by
  intro p967
  have p824 : 1 < m.q 1399 := Classical.byContradiction (fun tmp => c107090 m tmp)
  exact c2065 m p824 p967

theorem c107154 (m : Model) : m.v 375 ≤ m.v 183 → False := by
  intro p969
  have p824 : 1 < m.q 1399 := Classical.byContradiction (fun tmp => c107090 m tmp)
  exact c2069 m p824 p969

theorem c107155 (m : Model) : m.v 375 ≤ m.v 174 → False := by
  intro p973
  have p824 : 1 < m.q 1399 := Classical.byContradiction (fun tmp => c107090 m tmp)
  exact c2077 m p824 p973

theorem c107156 (m : Model) : m.v 183 ≤ m.v 175 → False := by
  intro p975
  have p824 : 1 < m.q 1399 := Classical.byContradiction (fun tmp => c107090 m tmp)
  exact c2081 m p824 p975

theorem c107157 (m : Model) : m.v 183 ≤ m.v 174 → False := by
  intro p977
  have p824 : 1 < m.q 1399 := Classical.byContradiction (fun tmp => c107090 m tmp)
  exact c2085 m p824 p977

theorem c107158 (m : Model) : m.v 175 ≤ m.v 174 → False := by
  intro p979
  have p824 : 1 < m.q 1399 := Classical.byContradiction (fun tmp => c107090 m tmp)
  exact c2089 m p824 p979

theorem c107161 (m : Model) : ¬ m.v 111 ≤ m.v 119 → False := by
  intro n832
  have n831 : ¬ m.v 119 ≤ m.v 111 := (fun tmp => c107093 m tmp)
  exact neg_total n832 n831

theorem c107162 (m : Model) : ¬ m.v 110 ≤ m.v 119 → False := by
  intro n834
  have n833 : ¬ m.v 119 ≤ m.v 110 := (fun tmp => c107094 m tmp)
  exact neg_total n834 n833

theorem c107163 (m : Model) : ¬ m.v 110 ≤ m.v 111 → False := by
  intro n836
  have n835 : ¬ m.v 111 ≤ m.v 110 := (fun tmp => c107095 m tmp)
  exact neg_total n836 n835

theorem c107164 (m : Model) : ¬ m.v 183 ≤ m.v 311 → False := by
  intro n955
  have n954 : ¬ m.v 311 ≤ m.v 183 := (fun tmp => c107098 m tmp)
  exact neg_total n955 n954

theorem c107165 (m : Model) : ¬ m.v 167 ≤ m.v 311 → False := by
  intro n957
  have n956 : ¬ m.v 311 ≤ m.v 167 := (fun tmp => c107099 m tmp)
  exact neg_total n957 n956

theorem c107166 (m : Model) : ¬ m.v 166 ≤ m.v 311 → False := by
  intro n959
  have n958 : ¬ m.v 311 ≤ m.v 166 := (fun tmp => c107100 m tmp)
  exact neg_total n959 n958

theorem c107167 (m : Model) : m.v 375 ≤ m.v 166 → False := by
  intro p3354
  have n958 : ¬ m.v 311 ≤ m.v 166 := (fun tmp => c107100 m tmp)
  exact c106615 m p3354 n958

theorem c107168 (m : Model) : ¬ m.v 167 ≤ m.v 183 → False := by
  intro n961
  have n960 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c107101 m tmp)
  exact neg_total n961 n960

theorem c107169 (m : Model) : ¬ m.v 166 ≤ m.v 183 → False := by
  intro n963
  have n962 : ¬ m.v 183 ≤ m.v 166 := (fun tmp => c107102 m tmp)
  exact neg_total n963 n962

theorem c107170 (m : Model) : ¬ m.v 166 ≤ m.v 167 → False := by
  intro n965
  have n964 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107103 m tmp)
  exact neg_total n965 n964

theorem c107171 (m : Model) : m.v 175 ≤ m.v 166 → False := by
  intro p3623
  have n964 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107103 m tmp)
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p3623 n964

theorem c107172 (m : Model) : m.v 303 ≤ m.v 166 → False := by
  intro p3440
  have n964 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107103 m tmp)
  have p942 : m.v 167 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107107 m tmp)
  exact neg_trans p942 p3440 n964

theorem c107173 (m : Model) : ¬ m.v 175 ≤ m.v 311 → False := by
  intro n3328
  have p940 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107104 m tmp)
  exact c104623 m p940 n3328

theorem c107174 (m : Model) : ¬ m.v 175 ≤ m.v 375 → False := by
  intro n972
  have p940 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107104 m tmp)
  exact c104624 m p940 n972

theorem c107175 (m : Model) : m.v 175 = m.v 311 → False := by
  intro p3332
  have n3329 : ¬ m.v 311 ≤ m.v 175 := (fun tmp => c107105 m tmp)
  exact neg_eq_right p3332 n3329

theorem c107177 (m : Model) : m.v 167 = m.v 375 → False := by
  intro p3320
  have n3317 : ¬ m.v 375 ≤ m.v 167 := (fun tmp => c107108 m tmp)
  exact neg_eq_right p3320 n3317

theorem c107178 (m : Model) : ¬ m.v 165 ≤ m.v 311 → False := by
  intro n3427
  have p944 : m.v 165 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107109 m tmp)
  exact c104473 m p944 n3427

theorem c107180 (m : Model) : m.v 165 = m.v 311 → False := by
  intro p3431
  have n3428 : ¬ m.v 311 ≤ m.v 165 := (fun tmp => c107110 m tmp)
  exact neg_eq_right p3431 n3428

theorem c107181 (m : Model) : m.v 165 = m.v 375 → False := by
  intro p3394
  have n3391 : ¬ m.v 375 ≤ m.v 165 := (fun tmp => c107111 m tmp)
  exact neg_eq_right p3394 n3391

theorem c107182 (m : Model) : m.v 311 ≤ m.v 110 → False := by
  intro p2996
  have p811 : m.v 119 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107117 m tmp)
  have n833 : ¬ m.v 119 ≤ m.v 110 := (fun tmp => c107094 m tmp)
  exact neg_trans p811 p2996 n833

theorem c107185 (m : Model) : m.v 102 = m.v 375 → False := by
  intro p2987
  have n2984 : ¬ m.v 375 ≤ m.v 102 := (fun tmp => c107120 m tmp)
  exact neg_eq_right p2987 n2984

theorem c107186 (m : Model) : m.v 110 = m.v 303 → False := by
  intro p3036
  have n3033 : ¬ m.v 303 ≤ m.v 110 := (fun tmp => c107124 m tmp)
  exact neg_eq_right p3036 n3033

theorem c107187 (m : Model) : ¬ m.v 110 ≤ m.v 303 → False := by
  intro n3032
  have n3033 : ¬ m.v 303 ≤ m.v 110 := (fun tmp => c107124 m tmp)
  exact neg_total n3032 n3033

theorem c107188 (m : Model) : m.v 102 = m.v 303 → False := by
  intro p3073
  have n3070 : ¬ m.v 303 ≤ m.v 102 := (fun tmp => c107128 m tmp)
  exact neg_eq_right p3073 n3070

theorem c107189 (m : Model) : m.v 102 = m.v 111 → False := by
  intro p3626
  have n3621 : ¬ m.v 111 ≤ m.v 102 := (fun tmp => c107136 m tmp)
  exact neg_eq_right p3626 n3621

theorem c107190 (m : Model) : m.v 166 = m.v 175 → False := by
  intro p3627
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact c8927 m p3627 p3620

theorem c107191 (m : Model) : m.v 101 = m.v 119 → False := by
  intro p3614
  have n3609 : ¬ m.v 119 ≤ m.v 101 := (fun tmp => c107138 m tmp)
  exact neg_eq_right p3614 n3609

theorem c107192 (m : Model) : ¬ m.v 46 ≤ m.v 303 → False := by
  intro n2292
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact neg_trans p546 p505 n2292

theorem c107193 (m : Model) : m.v 46 = m.v 303 → False := by
  intro p2296
  have n2293 : ¬ m.v 303 ≤ m.v 46 := (fun tmp => c107145 m tmp)
  exact neg_eq_right p2296 n2293

theorem c107194 (m : Model) : m.v 46 = m.v 311 → False := by
  intro p2259
  have n2256 : ¬ m.v 311 ≤ m.v 46 := (fun tmp => c107146 m tmp)
  exact neg_eq_right p2259 n2256

theorem c107195 (m : Model) : ¬ m.v 183 ≤ m.v 375 → False := by
  intro n970
  have n969 : ¬ m.v 375 ≤ m.v 183 := (fun tmp => c107154 m tmp)
  exact neg_total n970 n969

theorem c107196 (m : Model) : ¬ m.v 174 ≤ m.v 375 → False := by
  intro n974
  have n973 : ¬ m.v 375 ≤ m.v 174 := (fun tmp => c107155 m tmp)
  exact neg_total n974 n973

theorem c107197 (m : Model) : ¬ m.v 175 ≤ m.v 183 → False := by
  intro n976
  have n975 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107156 m tmp)
  exact neg_total n976 n975

theorem c107198 (m : Model) : ¬ m.v 174 ≤ m.v 183 → False := by
  intro n978
  have n977 : ¬ m.v 183 ≤ m.v 174 := (fun tmp => c107157 m tmp)
  exact neg_total n978 n977

theorem c107199 (m : Model) : ¬ m.v 174 ≤ m.v 175 → False := by
  intro n980
  have n979 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c107158 m tmp)
  exact neg_total n980 n979

theorem c107200 (m : Model) : m.v 303 ≤ m.v 174 → False := by
  intro p3403
  have n979 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c107158 m tmp)
  have p940 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107104 m tmp)
  exact neg_trans p940 p3403 n979

theorem c107201 (m : Model) : m.v 311 ≤ m.v 174 → False := by
  intro p3366
  have n979 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c107158 m tmp)
  have p3328 : m.v 175 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107173 m tmp)
  exact neg_trans p3328 p3366 n979

theorem c107202 (m : Model) : ¬ m.v 174 ≤ m.v 311 → False := by
  intro n3365
  have p955 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107164 m tmp)
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p955 n3365

theorem c107204 (m : Model) : m.v 166 = m.v 375 → False := by
  intro p3357
  have n3354 : ¬ m.v 375 ≤ m.v 166 := (fun tmp => c107167 m tmp)
  exact neg_eq_right p3357 n3354

theorem c107206 (m : Model) : ¬ m.v 166 ≤ m.v 175 → False := by
  intro n3622
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p965 p946 n3622

theorem c107207 (m : Model) : m.v 166 = m.v 303 → False := by
  intro p3443
  have n3440 : ¬ m.v 303 ≤ m.v 166 := (fun tmp => c107172 m tmp)
  exact neg_eq_right p3443 n3440

theorem c107208 (m : Model) : m.v 110 = m.v 311 → False := by
  intro p2999
  have n2996 : ¬ m.v 311 ≤ m.v 110 := (fun tmp => c107182 m tmp)
  exact neg_eq_right p2999 n2996

theorem c107209 (m : Model) : ¬ m.v 174 ≤ m.v 303 → False := by
  intro n3402
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  have p940 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107104 m tmp)
  exact neg_trans p980 p940 n3402

theorem c107210 (m : Model) : m.v 174 = m.v 303 → False := by
  intro p3406
  have n3403 : ¬ m.v 303 ≤ m.v 174 := (fun tmp => c107200 m tmp)
  exact neg_eq_right p3406 n3403

theorem c107211 (m : Model) : m.v 174 = m.v 311 → False := by
  intro p3369
  have n3366 : ¬ m.v 311 ≤ m.v 174 := (fun tmp => c107201 m tmp)
  exact neg_eq_right p3369 n3366

theorem c107212 (m : Model) : m.v 157 ≤ m.v 101 → m.v 23 = m.v 29 → m.q 1263 < 1 → False := by
  intro p2376 p3259 p893
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  have n803 : ¬ m.v 111 ≤ m.v 101 := (fun tmp => c107034 m tmp)
  have n749 : ¬ 1 < m.q 1263 := (fun tmp => c1906 m tmp p893)
  have n456 : ¬ 1 < m.q 751 := (fun tmp => c1594 m tmp n749)
  have n363 : ¬ 1 < m.q 687 := (fun tmp => c1400 m tmp n456)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1338 m tmp n363)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1240 m tmp n331)
  have n269 : ¬ 1 < m.q 670 := (fun tmp => c1210 m tmp n284)
  have p561 : m.q 669 < 1 := Classical.byContradiction (fun tmp => c1177 m tmp n269)
  have n564 : ¬ m.v 93 ≤ m.v 157 := (fun tmp => c1180 m p561 tmp)
  have p563 : m.v 157 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n564 tmp)
  have n896 : ¬ m.v 175 ≤ m.v 239 := (fun tmp => c1914 m p893 tmp)
  have p895 : m.v 239 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total n896 tmp)
  have p3305 : m.v 238 ≤ m.v 175 := Classical.byContradiction (fun tmp => c105384 m p895 tmp)
  have p3268 : m.v 238 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p3305 p976 tmp)
  have p3262 : m.outer 1263 := Classical.byContradiction (fun tmp => c8047 m p3259 tmp p3268)
  have n3263 : ¬ m.v 87 ≤ m.v 93 := (fun tmp => c8042 m p3259 p3262 tmp)
  have n2893 : ¬ m.v 87 ≤ m.v 157 := (fun tmp => neg_trans tmp p563 n3263)
  have n2899 : ¬ m.v 87 = m.v 157 := (fun tmp => neg_eq_left tmp n2893)
  have n3269 : ¬ m.v 87 = m.v 93 := (fun tmp => c8072 m p3259 tmp)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c1174 m p561 tmp)
  have p747 : m.q 751 < 1 := Classical.byContradiction (fun tmp => c1593 m tmp n749)
  have n757 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c1612 m p747 tmp)
  have p756 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n757 tmp)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1239 m tmp n331)
  have n600 : ¬ m.v 83 ≤ m.v 95 := (fun tmp => c1258 m p589 tmp)
  have n3238 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans tmp p756 n600)
  have n3244 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3238)
  have p659 : m.q 687 < 1 := Classical.byContradiction (fun tmp => c1399 m tmp n456)
  have n672 : ¬ m.v 85 ≤ m.v 87 := (fun tmp => c1424 m p659 tmp)
  have p671 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n672 tmp)
  have n598 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c1254 m p589 tmp)
  have n3250 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p671 tmp n598)
  have n3256 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3250)
  have n594 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c1246 m p589 tmp)
  have n2880 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p671 tmp n594)
  have n2886 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2880)
  have n761 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c1620 m p747 tmp)
  have p760 : m.v 95 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n761 tmp)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have n2658 : ¬ m.v 93 ≤ m.v 159 := (fun tmp => neg_trans p760 tmp n592)
  have n2664 : ¬ m.v 93 = m.v 159 := (fun tmp => neg_eq_left tmp n2658)
  have n662 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c1404 m p659 tmp)
  have n2403 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans p756 tmp n662)
  have p2404 : m.v 175 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n2403 tmp)
  have n2868 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans tmp p2404 n600)
  have n2874 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2868)
  have n602 : ¬ m.v 83 ≤ m.v 87 := (fun tmp => c1262 m p589 tmp)
  have n668 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c1416 m p659 tmp)
  have n751 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c1600 m p747 tmp)
  have p750 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n751 tmp)
  have n2391 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n668)
  have p2392 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n2391 tmp)
  have n2646 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans tmp p2392 n602)
  have n2652 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2646)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1238 m p589 tmp)
  have n759 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c1616 m p747 tmp)
  have p758 : m.v 111 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n759 tmp)
  have n2475 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans p758 tmp n662)
  have n2480 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2475)
  have n2407 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2403)
  have n2395 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2391)
  have n670 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c1420 m p659 tmp)
  have n2463 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n670)
  have n2468 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2463)
  have n660 : ¬ m.q 687 = 1 := (fun tmp => c1398 m p659 tmp)
  have n3522 : ¬ m.v 95 ≤ m.v 101 := (fun tmp => neg_trans tmp p804 n757)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1592 m p747 tmp)
  have n906 : ¬ m.v 157 ≤ m.v 159 := (fun tmp => c1934 m p893 tmp)
  have p905 : m.v 159 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n906 tmp)
  have n894 : ¬ m.q 1263 = 1 := (fun tmp => c1908 m p893 tmp)
  have n2488 : ¬ m.v 111 ≤ m.v 157 := (fun tmp => neg_trans tmp p2376 n803)
  have n2671 : ¬ m.v 95 ≤ m.v 157 := (fun tmp => neg_trans tmp p2376 n3522)
  have n2493 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_left tmp n2488)
  have n2416 : ¬ m.v 111 ≤ m.v 159 := (fun tmp => neg_trans tmp p905 n2488)
  have n2677 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_left tmp n2671)
  have n2420 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_left tmp n2416)
  exact c9017 m n562 n590 n660 n748 n894 n2395 n2407 n2420 n2468 n2480 n2493 n2652 n2664 n2677 n2874 n2886 n2899 n3244 n3256 n3269

theorem c107219 (m : Model) : m.v 39 ≤ m.v 159 → m.v 156 ≤ m.v 37 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p1639 p1673 n878
  have n501 : ¬ m.q 303 < 1 := (fun tmp => c107016 m tmp)
  have p877 : m.v 159 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n878 tmp)
  have p1746 : m.v 39 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p1639 p877 tmp)
  have n1747 : ¬ m.v 156 ≤ m.v 39 := (fun tmp => neg_trans tmp p1639 n878)
  have p514 : m.v 39 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p1746 p1673 tmp)
  have n515 : ¬ m.v 37 ≤ m.v 39 := (fun tmp => neg_trans p1673 tmp n1747)
  have n457 : ¬ 1 < m.q 303 := (fun tmp => c1075 m tmp p514)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1077 m tmp n515)
  exact c1047 m n457 n501 n502

theorem c107220 (m : Model) : ¬ m.v 83 ≤ m.v 13 → ¬ m.v 13 = m.v 83 → m.q 1263 < 1 → False := by
  intro n1670 n1668 p893
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  have n749 : ¬ 1 < m.q 1263 := (fun tmp => c1906 m tmp p893)
  have p865 : m.q 1255 < 1 := Classical.byContradiction (fun tmp => c1847 m tmp n749)
  have n878 : ¬ m.v 156 ≤ m.v 159 := (fun tmp => c1870 m p865 tmp)
  have n2066 : ¬ m.v 20 ≤ m.v 159 := (fun tmp => c104232 m tmp n878)
  have n902 : ¬ m.v 159 ≤ m.v 175 := (fun tmp => c1926 m p893 tmp)
  have p901 : m.v 175 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n902 tmp)
  have p3525 : m.v 165 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p948 p901 tmp)
  have n306 : ¬ m.v 20 ≤ m.v 165 := (fun tmp => neg_trans tmp p3525 n2066)
  have p305 : m.v 165 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n306 tmp)
  have n146 : ¬ 1 < m.q 165 := (fun tmp => c631 m tmp p305)
  have n99 : ¬ 1 < m.q 101 := (fun tmp => c294 m tmp n146)
  have n36 : ¬ 1 < m.q 93 := (fun tmp => c196 m tmp n99)
  have p34 : m.q 85 < 1 := Classical.byContradiction (fun tmp => c67 m tmp n36)
  have n45 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c84 m p34 tmp)
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n45 tmp)
  have n456 : ¬ 1 < m.q 751 := (fun tmp => c1594 m tmp n749)
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c954 m tmp n456)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c758 m tmp n364)
  have p206 : m.q 111 < 1 := Classical.byContradiction (fun tmp => c423 m tmp n208)
  have n221 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c448 m p206 tmp)
  have p220 : m.v 15 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n221 tmp)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c424 m tmp n208)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c362 m tmp n178)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c146 m p66 tmp)
  have p75 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n76 tmp)
  have p2657 : m.v 23 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p75 p220 tmp)
  have p96 : m.q 93 < 1 := Classical.byContradiction (fun tmp => c195 m tmp n99)
  have n107 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c212 m p96 tmp)
  have p106 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n107 tmp)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c692 m tmp n208)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p132 p291 tmp)
  have n1073 : ¬ m.v 21 = m.v 93 := (fun tmp => c2713 m tmp p1072)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans p291 tmp n133)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have p138 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n139 tmp)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c590 m p282 tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n286 tmp)
  have p1060 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p285 p138 tmp)
  have n1061 : ¬ m.v 13 = m.v 157 := (fun tmp => c2687 m tmp p1060)
  have p2879 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p138 p220 tmp)
  have n363 : ¬ 1 < m.q 687 := (fun tmp => c1400 m tmp n456)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1338 m tmp n363)
  have n315 : ¬ 1 < m.q 678 := (fun tmp => c1306 m tmp n331)
  have p603 : m.q 677 < 1 := Classical.byContradiction (fun tmp => c1271 m tmp n315)
  have n616 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c1294 m p603 tmp)
  have n43 : ¬ m.v 10 ≤ m.v 85 := (fun tmp => c103287 m tmp n616)
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c81 m tmp n43)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1239 m tmp n331)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans tmp p591 n135)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c1530 m tmp n456)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c1498 m tmp n425)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c1463 m tmp n410)
  have n701 : ¬ m.v 92 ≤ m.v 93 := (fun tmp => c1486 m p687 tmp)
  have n105 : ¬ m.v 11 ≤ m.v 93 := (fun tmp => c103585 m tmp n701)
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c209 m tmp n105)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1240 m tmp n331)
  have n269 : ¬ 1 < m.q 670 := (fun tmp => c1210 m tmp n284)
  have p561 : m.q 669 < 1 := Classical.byContradiction (fun tmp => c1177 m tmp n269)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c1174 m p561 tmp)
  have p717 : m.q 743 < 1 := Classical.byContradiction (fun tmp => c1529 m tmp n456)
  have n731 : ¬ m.v 92 ≤ m.v 95 := (fun tmp => c1552 m p717 tmp)
  have p730 : m.v 95 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n731 tmp)
  have p747 : m.q 751 < 1 := Classical.byContradiction (fun tmp => c1593 m tmp n749)
  have n757 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c1612 m p747 tmp)
  have p756 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n757 tmp)
  have p3523 : m.v 101 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p804 p756 tmp)
  have p698 : m.v 101 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3523 p730 tmp)
  have p1142 : m.v 101 ≤ m.v 20 := Classical.byContradiction (fun tmp => c103893 m p698 tmp)
  have n1138 : ¬ m.v 19 = m.v 93 := (fun tmp => c2886 m tmp p1142)
  have n1474 : ¬ m.v 28 ≤ m.v 95 := (fun tmp => c103702 m tmp n731)
  have n1289 : ¬ m.v 28 ≤ m.v 101 := (fun tmp => neg_trans tmp p3523 n1474)
  have p1290 : m.v 101 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1289 tmp)
  have n1286 : ¬ m.v 19 = m.v 85 := (fun tmp => c3246 m tmp p1290)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c1848 m tmp n749)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1818 m tmp n719)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c1785 m tmp n704)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have n260 : ¬ m.v 19 ≤ m.v 157 := (fun tmp => c104199 m tmp n850)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c533 m tmp n260)
  have n876 : ¬ m.v 156 ≤ m.v 167 := (fun tmp => c1866 m p865 tmp)
  have p875 : m.v 167 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n876 tmp)
  have p1204 : m.v 167 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104540 m p875 tmp)
  have n868 : ¬ m.v 167 ≤ m.v 231 := (fun tmp => c1850 m p865 tmp)
  have p867 : m.v 231 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total n868 tmp)
  have p3266 : m.v 229 ≤ m.v 167 := Classical.byContradiction (fun tmp => c104713 m p867 tmp)
  have p1278 : m.v 229 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p3266 p1204 tmp)
  have n1274 : ¬ m.v 10 = m.v 157 := (fun tmp => c3220 m tmp p1278)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1337 m tmp n363)
  have n644 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c1360 m p631 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c103377 m tmp n644)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n74 : ¬ m.v 10 ≤ m.v 87 := (fun tmp => c103289 m tmp n644)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c143 m tmp n74)
  have p659 : m.q 687 < 1 := Classical.byContradiction (fun tmp => c1399 m tmp n456)
  have n662 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c1404 m p659 tmp)
  have n759 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c1616 m p747 tmp)
  have p758 : m.v 111 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n759 tmp)
  have n2475 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans p758 tmp n662)
  have p2476 : m.v 175 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n2475 tmp)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => c6127 m tmp p2476)
  have n2403 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans p756 tmp n662)
  have p2404 : m.v 175 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n2403 tmp)
  have n2396 : ¬ m.v 11 = m.v 21 := (fun tmp => c5948 m tmp p2404)
  have n668 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c1416 m p659 tmp)
  have n751 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c1600 m p747 tmp)
  have p750 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n751 tmp)
  have n2391 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n668)
  have p2392 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n2391 tmp)
  have n2384 : ¬ m.v 10 = m.v 29 := (fun tmp => c5922 m tmp p2392)
  have n670 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c1420 m p659 tmp)
  have n2463 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n670)
  have p2464 : m.v 239 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n2463 tmp)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => c6101 m tmp p2464)
  have p877 : m.v 159 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n878 tmp)
  have p847 : m.v 165 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p3525 p877 tmp)
  have p1130 : m.v 165 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104454 m p847 tmp)
  have n1126 : ¬ m.v 11 = m.v 157 := (fun tmp => c2860 m tmp p1130)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => c104264 m tmp n878)
  have n1659 : ¬ m.v 28 ≤ m.v 165 := (fun tmp => neg_trans tmp p3525 n1844)
  have p1660 : m.v 165 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1659 tmp)
  have n1656 : ¬ m.v 11 = m.v 85 := (fun tmp => c4146 m tmp p1660)
  have n898 : ¬ m.v 159 ≤ m.v 239 := (fun tmp => c1918 m p893 tmp)
  have p897 : m.v 239 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n898 tmp)
  have p3377 : m.v 229 ≤ m.v 159 := Classical.byContradiction (fun tmp => c104746 m p897 tmp)
  have n1647 : ¬ m.v 20 ≤ m.v 229 := (fun tmp => neg_trans tmp p3377 n2066)
  have p1648 : m.v 229 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n1647 tmp)
  have n1644 : ¬ m.v 10 = m.v 93 := (fun tmp => c4120 m tmp p1648)
  have p1734 : m.v 167 ≤ m.v 28 := Classical.byContradiction (fun tmp => c104543 m p875 tmp)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => c4326 m tmp p1734)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103648 m tmp n731)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c103587 m tmp n731)
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c275 m tmp n137)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c103560 m tmp n731)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1238 m p589 tmp)
  have n290 : ¬ m.v 19 ≤ m.v 159 := (fun tmp => c104201 m tmp n878)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c599 m tmp n290)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c104149 m tmp n878)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c104122 m tmp n878)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have n2410 : ¬ m.v 19 ≤ m.v 13 := (fun tmp => c103228 m tmp n1670)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => neg_trans tmp p44 n1670)
  have n1744 : ¬ m.v 83 ≤ m.v 15 := (fun tmp => neg_trans tmp p220 n1670)
  have n1226 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => neg_trans tmp p2879 n1670)
  have n1374 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans tmp p2657 n1670)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans tmp p106 n1670)
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => neg_eq_right tmp n2410)
  have n2484 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => neg_trans tmp p220 n2410)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have n1742 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1744)
  have n1224 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1226)
  have n1372 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1374)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have n2482 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2484)
  have p1086 : m.v 29 = m.v 85 := Classical.byContradiction (fun tmp => c101083 m n35 n97 n253 n562 n1061 n1073 tmp n1126 n1138 n1150 n1274 n1286 n1298 n1644 n1656 n1668 n2384 n2396 n2408)
  have p1088 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c101085 m n67 n129 n283 n590 n1063 n1075 tmp n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 n1742 n2458 n2470 n2482)
  exact c2766 m p1086 p1088

theorem c107221 (m : Model) : m.v 37 = m.v 156 → m.q 1263 < 1 → False := by
  intro p1678 p893
  have n501 : ¬ m.q 303 < 1 := (fun tmp => c107016 m tmp)
  have n749 : ¬ 1 < m.q 1263 := (fun tmp => c1906 m tmp p893)
  have p865 : m.q 1255 < 1 := Classical.byContradiction (fun tmp => c1847 m tmp n749)
  have n878 : ¬ m.v 156 ≤ m.v 159 := (fun tmp => c1870 m p865 tmp)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_right p1678 tmp)
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => c4202 m tmp p1678)
  have n1639 : ¬ m.v 39 ≤ m.v 159 := (fun tmp => c107219 m tmp p1673 n878)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n1639 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107220 m tmp n1668 p893)
  have n1677 : ¬ m.v 159 ≤ m.v 47 := (fun tmp => c106972 m p1678 tmp p1670)
  have p1676 : m.v 47 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n1677)
  have n511 : ¬ m.v 39 ≤ m.v 47 := (fun tmp => neg_trans p1640 tmp n1677)
  have p510 : m.v 47 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p1676 p1640 tmp)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1069 m tmp n511)
  have n457 : ¬ 1 < m.q 303 := (fun tmp => c1067 m tmp p510)
  exact c1047 m n457 n501 n502

theorem c107222 (m : Model) : ¬ m.v 83 ≤ m.v 13 → m.q 1263 < 1 → False := by
  intro n1670 p893
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => neg_eq_right tmp n1670)
  exact c107220 m n1670 n1668 p893

theorem c107223 (m : Model) : ¬ m.v 39 ≤ m.v 159 → m.v 47 ≤ m.v 159 → False := by
  intro n1639 p1676
  have n501 : ¬ m.q 303 < 1 := (fun tmp => c107016 m tmp)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n1639 tmp)
  have n511 : ¬ m.v 39 ≤ m.v 47 := (fun tmp => neg_trans tmp p1676 n1639)
  have p510 : m.v 47 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p1676 p1640 tmp)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1069 m tmp n511)
  have n457 : ¬ 1 < m.q 303 := (fun tmp => c1067 m tmp p510)
  exact c1047 m n457 n501 n502

theorem c107227 (m : Model) : m.v 29 = m.v 156 → m.q 1263 < 1 → False := by
  intro p1789 p893
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  have n749 : ¬ 1 < m.q 1263 := (fun tmp => c1906 m tmp p893)
  have n456 : ¬ 1 < m.q 751 := (fun tmp => c1594 m tmp n749)
  have n363 : ¬ 1 < m.q 687 := (fun tmp => c1400 m tmp n456)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1338 m tmp n363)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1240 m tmp n331)
  have n269 : ¬ 1 < m.q 670 := (fun tmp => c1210 m tmp n284)
  have n254 : ¬ 1 < m.q 669 := (fun tmp => c1178 m tmp n269)
  have p547 : m.q 668 < 1 := Classical.byContradiction (fun tmp => c1145 m tmp n254)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c1168 m p547 tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n560 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107222 m tmp p893)
  have p1781 : m.v 84 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p559 p1670 tmp)
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c954 m tmp n456)
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c757 m tmp n364)
  have n366 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c762 m p361 tmp)
  have p365 : m.v 175 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n366 tmp)
  have p1788 : m.v 167 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p946 p365 tmp)
  have p1782 : m.outer 165 := Classical.byContradiction (fun tmp => c4455 m p1789 tmp p1788)
  exact c4450 m p1789 p1782 p1781

theorem c107228 (m : Model) : m.v 37 = m.v 157 → m.q 1263 < 1 → False := by
  intro p1641 p893
  have p950 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107114 m tmp)
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  have n530 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c107044 m tmp)
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  have n749 : ¬ 1 < m.q 1263 := (fun tmp => c1906 m tmp p893)
  have n456 : ¬ 1 < m.q 751 := (fun tmp => c1594 m tmp n749)
  have n363 : ¬ 1 < m.q 687 := (fun tmp => c1400 m tmp n456)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1338 m tmp n363)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1240 m tmp n331)
  have n269 : ¬ 1 < m.q 670 := (fun tmp => c1210 m tmp n284)
  have n254 : ¬ 1 < m.q 669 := (fun tmp => c1178 m tmp n269)
  have p547 : m.q 668 < 1 := Classical.byContradiction (fun tmp => c1145 m tmp n254)
  have n558 : ¬ m.v 83 ≤ m.v 92 := (fun tmp => c1164 m p547 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107222 m tmp p893)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => neg_trans p1670 tmp n558)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c1168 m p547 tmp)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans p1670 tmp n560)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p865 : m.q 1255 < 1 := Classical.byContradiction (fun tmp => c1847 m tmp n749)
  have n878 : ¬ m.v 156 ≤ m.v 159 := (fun tmp => c1870 m p865 tmp)
  have n2066 : ¬ m.v 20 ≤ m.v 159 := (fun tmp => c104232 m tmp n878)
  have n902 : ¬ m.v 159 ≤ m.v 175 := (fun tmp => c1926 m p893 tmp)
  have p901 : m.v 175 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n902 tmp)
  have p3525 : m.v 165 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p948 p901 tmp)
  have n306 : ¬ m.v 20 ≤ m.v 165 := (fun tmp => neg_trans tmp p3525 n2066)
  have p305 : m.v 165 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n306 tmp)
  have n146 : ¬ 1 < m.q 165 := (fun tmp => c631 m tmp p305)
  have p144 : m.q 101 < 1 := Classical.byContradiction (fun tmp => c293 m tmp n146)
  have n158 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c318 m p144 tmp)
  have p157 : m.v 13 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n158 tmp)
  have p1633 : m.v 83 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p1670 p157 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1846 m p865 tmp)
  have p717 : m.q 743 < 1 := Classical.byContradiction (fun tmp => c1529 m tmp n456)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1526 m p717 tmp)
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c954 m tmp n456)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c889 m tmp n364)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c886 m p423 tmp)
  have n872 : ¬ m.v 156 ≤ m.v 231 := (fun tmp => c1858 m p865 tmp)
  have n1462 : ¬ m.v 11 ≤ m.v 231 := (fun tmp => c104152 m tmp n872)
  have n1468 : ¬ m.v 11 = m.v 231 := (fun tmp => neg_eq_left tmp n1462)
  have n1351 : ¬ m.v 12 ≤ m.v 231 := (fun tmp => c104180 m tmp n872)
  have n1357 : ¬ m.v 12 = m.v 231 := (fun tmp => neg_eq_left tmp n1351)
  have n1832 : ¬ m.v 19 ≤ m.v 231 := (fun tmp => c104210 m tmp n872)
  have n1838 : ¬ m.v 19 = m.v 231 := (fun tmp => neg_eq_left tmp n1832)
  have n1721 : ¬ m.v 20 ≤ m.v 231 := (fun tmp => c104241 m tmp n872)
  have n1727 : ¬ m.v 20 = m.v 231 := (fun tmp => neg_eq_left tmp n1721)
  have n876 : ¬ m.v 156 ≤ m.v 167 := (fun tmp => c1866 m p865 tmp)
  have n2054 : ¬ m.v 19 ≤ m.v 167 := (fun tmp => c104204 m tmp n876)
  have n2060 : ¬ m.v 19 = m.v 167 := (fun tmp => neg_eq_left tmp n2054)
  have n338 : ¬ m.v 20 ≤ m.v 167 := (fun tmp => c104235 m tmp n876)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c703 m tmp n338)
  have n1733 : ¬ m.v 28 ≤ m.v 167 := (fun tmp => c104267 m tmp n876)
  have n1739 : ¬ m.v 28 = m.v 167 := (fun tmp => neg_eq_left tmp n1733)
  have n290 : ¬ m.v 19 ≤ m.v 159 := (fun tmp => c104201 m tmp n878)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c599 m tmp n290)
  have n2072 : ¬ m.v 20 = m.v 159 := (fun tmp => neg_eq_left tmp n2066)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => c104264 m tmp n878)
  have n1850 : ¬ m.v 28 = m.v 159 := (fun tmp => neg_eq_left tmp n1844)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have p432 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n433 tmp)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1337 m tmp n363)
  have n644 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c1360 m p631 tmp)
  have p643 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n644 tmp)
  have n729 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c1548 m p717 tmp)
  have n2052 : ¬ m.v 11 ≤ m.v 103 := (fun tmp => c103590 m tmp n729)
  have n2051 : ¬ m.v 11 = m.v 103 := (fun tmp => neg_eq_left tmp n2052)
  have n184 : ¬ m.v 12 ≤ m.v 103 := (fun tmp => c103621 m tmp n729)
  have n176 : ¬ m.q 103 = 1 := (fun tmp => c373 m tmp n184)
  have n1363 : ¬ m.v 28 ≤ m.v 103 := (fun tmp => c103705 m tmp n729)
  have n1369 : ¬ m.v 28 = m.v 103 := (fun tmp => neg_eq_left tmp n1363)
  have n731 : ¬ m.v 92 ≤ m.v 95 := (fun tmp => c1552 m p717 tmp)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c103587 m tmp n731)
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c275 m tmp n137)
  have n2064 : ¬ m.v 12 ≤ m.v 95 := (fun tmp => c103618 m tmp n731)
  have n2063 : ¬ m.v 12 = m.v 95 := (fun tmp => neg_eq_left tmp n2064)
  have n1474 : ¬ m.v 28 ≤ m.v 95 := (fun tmp => c103702 m tmp n731)
  have n1480 : ¬ m.v 28 = m.v 95 := (fun tmp => neg_eq_left tmp n1474)
  have n896 : ¬ m.v 175 ≤ m.v 239 := (fun tmp => c1914 m p893 tmp)
  have p895 : m.v 239 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total n896 tmp)
  have p3192 : m.v 229 ≤ m.v 175 := Classical.byContradiction (fun tmp => c104750 m p895 tmp)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n2792 : ¬ m.v 11 ≤ m.v 39 := (fun tmp => c102578 m tmp n435)
  have n2791 : ¬ m.v 11 = m.v 39 := (fun tmp => neg_eq_left tmp n2792)
  have n3162 : ¬ m.v 19 ≤ m.v 39 := (fun tmp => c102642 m tmp n435)
  have n3161 : ¬ m.v 19 = m.v 39 := (fun tmp => neg_eq_left tmp n3162)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have n2804 : ¬ m.v 12 ≤ m.v 31 := (fun tmp => c102605 m tmp n437)
  have n2803 : ¬ m.v 12 = m.v 31 := (fun tmp => neg_eq_left tmp n2804)
  have n3174 : ¬ m.v 20 ≤ m.v 31 := (fun tmp => c102669 m tmp n437)
  have n3173 : ¬ m.v 20 = m.v 31 := (fun tmp => neg_eq_left tmp n3174)
  have p3120 : m.v 231 ≤ m.v 175 := Classical.byContradiction (fun tmp => c105199 m p895 tmp)
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c757 m tmp n364)
  have n368 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c766 m p361 tmp)
  have n1614 : ¬ m.v 23 ≤ m.v 231 := (fun tmp => neg_trans tmp p3120 n368)
  have n1618 : ¬ m.v 23 = m.v 231 := (fun tmp => neg_eq_left tmp n1614)
  have n366 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c762 m p361 tmp)
  have p454 : m.q 239 < 1 := Classical.byContradiction (fun tmp => c953 m tmp n456)
  have n465 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c972 m p454 tmp)
  have p464 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n465 tmp)
  have n1663 : ¬ m.v 31 ≤ m.v 175 := (fun tmp => neg_trans p464 tmp n366)
  have n1626 : ¬ m.v 31 ≤ m.v 167 := (fun tmp => neg_trans tmp p946 n1663)
  have n1630 : ¬ m.v 31 = m.v 167 := (fun tmp => neg_eq_left tmp n1626)
  have p747 : m.q 751 < 1 := Classical.byContradiction (fun tmp => c1593 m tmp n749)
  have n751 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c1600 m p747 tmp)
  have p750 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n751 tmp)
  have p2750 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => c105191 m p750 tmp)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c758 m tmp n364)
  have p206 : m.q 111 < 1 := Classical.byContradiction (fun tmp => c423 m tmp n208)
  have n213 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c432 m p206 tmp)
  have n1244 : ¬ m.v 15 ≤ m.v 231 := (fun tmp => neg_trans tmp p2750 n213)
  have n1248 : ¬ m.v 15 = m.v 231 := (fun tmp => neg_eq_left tmp n1244)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c424 m tmp n208)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c361 m tmp n178)
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c364 m p175 tmp)
  have n1256 : ¬ m.v 31 ≤ m.v 103 := (fun tmp => neg_trans p432 tmp n180)
  have n1260 : ¬ m.v 31 = m.v 103 := (fun tmp => neg_eq_left tmp n1256)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1239 m tmp n331)
  have n598 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c1254 m p589 tmp)
  have n3176 : ¬ m.v 84 ≤ m.v 95 := (fun tmp => neg_trans p643 tmp n598)
  have p3177 : m.v 95 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n3176 tmp)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c691 m tmp n208)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have n3408 : ¬ m.v 23 ≤ m.v 38 := (fun tmp => neg_trans tmp p531 n340)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c362 m tmp n178)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c146 m p66 tmp)
  have n594 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c1246 m p589 tmp)
  have n2806 : ¬ m.v 84 ≤ m.v 159 := (fun tmp => neg_trans p643 tmp n594)
  have p2807 : m.v 159 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n2806 tmp)
  have n552 : ¬ m.v 84 ≤ m.v 156 := (fun tmp => c1152 m p547 tmp)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c106963 m tmp n3408 n530 n552 n76 p2807 p3177 n1260 n1248 n1630 n1618 n3173 n2803 n3161 n2791 p3192 n1480 n2063 n129 n1369 n176 n2051 p643 p432 n1850 n2072 n283 n1739 n330 n2060 n1727 n1838 n1357 n1468 n424 n718 n866)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c692 m tmp n208)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c658 m tmp n177)
  have p297 : m.q 165 < 1 := Classical.byContradiction (fun tmp => c621 m tmp n161)
  have n312 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c644 m p297 tmp)
  have n2508 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c102248 m tmp n312)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2508)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p132 p291 tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c2718 m tmp p1072)
  have n1073 : ¬ m.v 21 = m.v 93 := (fun tmp => c2713 m tmp p1072)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans p291 tmp n133)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have p138 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n139 tmp)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c590 m p282 tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n286 tmp)
  have p1060 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p285 p138 tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c2692 m tmp p1060)
  have n1061 : ¬ m.v 13 = m.v 157 := (fun tmp => c2687 m tmp p1060)
  have n53 : ¬ 1 < m.q 87 := (fun tmp => c132 m tmp n68)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c101 m tmp n53)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116 m p50 tmp)
  have n211 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c428 m p206 tmp)
  have n372 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c774 m p361 tmp)
  have p371 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n372 tmp)
  have n1145 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans p371 tmp n211)
  have p1146 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n1145 tmp)
  have p1109 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p802 p1146 tmp)
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c2808 m tmp p1109)
  have n315 : ¬ 1 < m.q 678 := (fun tmp => c1306 m tmp n331)
  have p603 : m.q 677 < 1 := Classical.byContradiction (fun tmp => c1271 m tmp n315)
  have n616 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c1294 m p603 tmp)
  have n1398 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => c103403 m tmp n616)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1398)
  have n43 : ¬ m.v 10 ≤ m.v 85 := (fun tmp => c103287 m tmp n616)
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c81 m tmp n43)
  have p561 : m.q 669 < 1 := Classical.byContradiction (fun tmp => c1177 m tmp n269)
  have n566 : ¬ m.v 85 ≤ m.v 157 := (fun tmp => c1184 m p561 tmp)
  have p615 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n616 tmp)
  have n2732 : ¬ m.v 84 ≤ m.v 157 := (fun tmp => neg_trans p615 tmp n566)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans tmp p591 n135)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c890 m tmp n364)
  have n316 : ¬ 1 < m.q 230 := (fun tmp => c858 m tmp n332)
  have p393 : m.q 229 < 1 := Classical.byContradiction (fun tmp => c823 m tmp n316)
  have n407 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c846 m p393 tmp)
  have n2730 : ¬ m.v 12 ≤ m.v 29 := (fun tmp => c102603 m tmp n407)
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => neg_eq_left tmp n2730)
  have n405 : ¬ m.v 28 ≤ m.v 37 := (fun tmp => c842 m p393 tmp)
  have n2718 : ¬ m.v 11 ≤ m.v 37 := (fun tmp => c102576 m tmp n405)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => neg_eq_left tmp n2718)
  have n2496 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => c102549 m tmp n405)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2496)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c657 m tmp n177)
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c680 m p313 tmp)
  have n2545 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c102249 m tmp n328)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => neg_eq_left tmp n2545)
  have n467 : ¬ m.v 29 ≤ m.v 47 := (fun tmp => c976 m p454 tmp)
  have p466 : m.v 47 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n467 tmp)
  have n1365 : ¬ m.v 29 ≤ m.v 111 := (fun tmp => neg_trans p466 tmp n211)
  have n1252 : ¬ m.v 29 ≤ m.v 101 := (fun tmp => neg_trans tmp p804 n1365)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => neg_eq_left tmp n1252)
  have n374 : ¬ m.v 21 ≤ m.v 47 := (fun tmp => c778 m p361 tmp)
  have p373 : m.v 47 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n374 tmp)
  have n1217 : ¬ m.v 21 ≤ m.v 111 := (fun tmp => neg_trans p373 tmp n211)
  have n1104 : ¬ m.v 21 ≤ m.v 101 := (fun tmp => neg_trans tmp p804 n1217)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => neg_eq_left tmp n1104)
  have p252 : m.q 157 < 1 := Classical.byContradiction (fun tmp => c519 m tmp n146)
  have n262 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c536 m p252 tmp)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c1848 m tmp n749)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1818 m tmp n719)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c1785 m tmp n704)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have p1771 : m.v 157 ≤ m.v 28 := Classical.byContradiction (fun tmp => c104321 m p849 tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c4416 m tmp p1771)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c1530 m tmp n456)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c1498 m tmp n425)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c1463 m tmp n410)
  have n701 : ¬ m.v 92 ≤ m.v 93 := (fun tmp => c1486 m p687 tmp)
  have n1400 : ¬ m.v 28 ≤ m.v 93 := (fun tmp => c103700 m tmp n701)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => neg_eq_left tmp n1400)
  have n1990 : ¬ m.v 12 ≤ m.v 93 := (fun tmp => c103616 m tmp n701)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => neg_eq_left tmp n1990)
  have n105 : ¬ m.v 11 ≤ m.v 93 := (fun tmp => c103585 m tmp n701)
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c209 m tmp n105)
  have n564 : ¬ m.v 93 ≤ m.v 157 := (fun tmp => c1180 m p561 tmp)
  have p700 : m.v 93 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n701 tmp)
  have n2510 : ¬ m.v 92 ≤ m.v 157 := (fun tmp => neg_trans p700 tmp n564)
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c1305 m tmp n331)
  have n630 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c1328 m p617 tmp)
  have n1435 : ¬ m.v 20 ≤ m.v 86 := (fun tmp => c103404 m tmp n630)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => neg_eq_left tmp n1435)
  have n59 : ¬ m.v 10 ≤ m.v 86 := (fun tmp => c103288 m tmp n630)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c113 m tmp n59)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c1174 m p561 tmp)
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c1209 m tmp n284)
  have n580 : ¬ m.v 86 ≤ m.v 158 := (fun tmp => c1216 m p575 tmp)
  have p579 : m.v 158 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p212 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n213 tmp)
  have p659 : m.q 687 < 1 := Classical.byContradiction (fun tmp => c1399 m tmp n456)
  have n662 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c1404 m p659 tmp)
  have p661 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n662 tmp)
  have p2528 : m.v 167 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p946 p661 tmp)
  have p1097 : m.v 167 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p2528 p212 tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c2782 m tmp p1097)
  have n215 : ¬ m.v 13 ≤ m.v 111 := (fun tmp => c436 m p206 tmp)
  have n1205 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => neg_trans tmp p661 n215)
  have n1092 : ¬ m.v 13 ≤ m.v 165 := (fun tmp => neg_trans tmp p948 n1205)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => neg_eq_left tmp n1092)
  have n2570 : ¬ m.v 10 ≤ m.v 39 := (fun tmp => c102551 m tmp n435)
  have n2533 : ¬ m.v 10 ≤ m.v 38 := (fun tmp => neg_trans tmp p531 n2570)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => neg_eq_left tmp n2533)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c588 m tmp n177)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c555 m tmp n130)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c570 m p267 tmp)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c725 m tmp n208)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have p359 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n360 tmp)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => neg_trans p359 tmp n277)
  have n376 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c782 m p361 tmp)
  have p375 : m.v 23 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n376 tmp)
  have n3248 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => neg_trans p375 tmp n292)
  have p2822 : m.v 229 ≤ m.v 111 := Classical.byContradiction (fun tmp => c104742 m p750 tmp)
  have n1240 : ¬ m.v 13 ≤ m.v 229 := (fun tmp => neg_trans tmp p2822 n215)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => neg_eq_left tmp n1240)
  have p210 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n211 tmp)
  have p1418 : m.v 103 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p802 p210 tmp)
  have n757 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c1612 m p747 tmp)
  have p756 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n757 tmp)
  have p3560 : m.v 102 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p3620 p756 tmp)
  have n1326 : ¬ m.v 28 ≤ m.v 102 := (fun tmp => neg_trans tmp p3560 n1474)
  have p1327 : m.v 102 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1326 tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c3336 m tmp p1327)
  have p730 : m.v 95 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n731 tmp)
  have p3523 : m.v 101 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p804 p756 tmp)
  have p698 : m.v 101 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3523 p730 tmp)
  have p1142 : m.v 101 ≤ m.v 20 := Classical.byContradiction (fun tmp => c103893 m p698 tmp)
  have n1138 : ¬ m.v 19 = m.v 93 := (fun tmp => c2886 m tmp p1142)
  have n1289 : ¬ m.v 28 ≤ m.v 101 := (fun tmp => neg_trans tmp p3523 n1474)
  have p1290 : m.v 101 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1289 tmp)
  have n1286 : ¬ m.v 19 = m.v 85 := (fun tmp => c3246 m tmp p1290)
  have n260 : ¬ m.v 19 ≤ m.v 157 := (fun tmp => c104199 m tmp n850)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c533 m tmp n260)
  have p851 : m.q 1254 < 1 := Classical.byContradiction (fun tmp => c1817 m tmp n719)
  have n864 : ¬ m.v 156 ≤ m.v 158 := (fun tmp => c1840 m p851 tmp)
  have p863 : m.v 158 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n864 tmp)
  have p1808 : m.v 158 ≤ m.v 28 := Classical.byContradiction (fun tmp => c104366 m p863 tmp)
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => c4506 m tmp p1808)
  have p875 : m.v 167 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n876 tmp)
  have p1204 : m.v 167 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104540 m p875 tmp)
  have n868 : ¬ m.v 167 ≤ m.v 231 := (fun tmp => c1850 m p865 tmp)
  have p867 : m.v 231 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total n868 tmp)
  have p3266 : m.v 229 ≤ m.v 167 := Classical.byContradiction (fun tmp => c104713 m p867 tmp)
  have p1278 : m.v 229 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p3266 p1204 tmp)
  have n1274 : ¬ m.v 10 = m.v 157 := (fun tmp => c3220 m tmp p1278)
  have p645 : m.q 686 < 1 := Classical.byContradiction (fun tmp => c1369 m tmp n363)
  have n648 : ¬ m.v 110 ≤ m.v 174 := (fun tmp => c1372 m p645 tmp)
  have p647 : m.v 174 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n648 tmp)
  have p732 : m.q 750 < 1 := Classical.byContradiction (fun tmp => c1563 m tmp n456)
  have n742 : ¬ m.v 94 ≤ m.v 110 := (fun tmp => c1578 m p732 tmp)
  have p741 : m.v 110 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_total n742 tmp)
  have p2402 : m.v 174 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p647 p741 tmp)
  have n746 : ¬ m.v 93 ≤ m.v 94 := (fun tmp => c1586 m p732 tmp)
  have p745 : m.v 94 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n746 tmp)
  have p2439 : m.v 174 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_trans p2402 p745 tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c6037 m tmp p2439)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c1497 m tmp n425)
  have n716 : ¬ m.v 92 ≤ m.v 94 := (fun tmp => c1520 m p702 tmp)
  have n1176 : ¬ m.v 19 ≤ m.v 94 := (fun tmp => c103647 m tmp n716)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => neg_eq_left tmp n1176)
  have n121 : ¬ m.v 11 ≤ m.v 94 := (fun tmp => c103586 m tmp n716)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c243 m tmp n121)
  have n1215 : ¬ m.v 20 ≤ m.v 103 := (fun tmp => c103676 m tmp n729)
  have n1178 : ¬ m.v 20 ≤ m.v 102 := (fun tmp => neg_trans tmp p821 n1215)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => neg_eq_left tmp n1178)
  have n1141 : ¬ m.v 20 ≤ m.v 101 := (fun tmp => neg_trans tmp p806 n1215)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => neg_eq_left tmp n1141)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c1206 m p575 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c103377 m tmp n644)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n74 : ¬ m.v 10 ≤ m.v 87 := (fun tmp => c103289 m tmp n644)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c143 m tmp n74)
  have p191 : m.q 110 < 1 := Classical.byContradiction (fun tmp => c393 m tmp n178)
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c416 m p191 tmp)
  have n759 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c1616 m p747 tmp)
  have p758 : m.v 111 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n759 tmp)
  have n2475 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans p758 tmp n662)
  have p2476 : m.v 175 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n2475 tmp)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => c6127 m tmp p2476)
  have n168 : ¬ m.v 12 ≤ m.v 102 := (fun tmp => neg_trans tmp p3560 n2064)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c341 m tmp n168)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => neg_eq_left tmp n1289)
  have n152 : ¬ m.v 12 ≤ m.v 101 := (fun tmp => neg_trans tmp p3523 n2064)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c307 m tmp n152)
  have n2403 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans p756 tmp n662)
  have p2404 : m.v 175 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n2403 tmp)
  have n2396 : ¬ m.v 11 = m.v 21 := (fun tmp => c5948 m tmp p2404)
  have n668 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c1416 m p659 tmp)
  have n2391 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n668)
  have p2392 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n2391 tmp)
  have n2384 : ¬ m.v 10 = m.v 29 := (fun tmp => c5922 m tmp p2392)
  have n670 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c1420 m p659 tmp)
  have n2463 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n670)
  have p2464 : m.v 239 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n2463 tmp)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => c6101 m tmp p2464)
  have p3562 : m.v 166 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p3622 p901 tmp)
  have n1696 : ¬ m.v 28 ≤ m.v 166 := (fun tmp => neg_trans tmp p3562 n1844)
  have p1697 : m.v 166 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1696 tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c4236 m tmp p1697)
  have p877 : m.v 159 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n878 tmp)
  have p847 : m.v 165 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p3525 p877 tmp)
  have p1130 : m.v 165 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104454 m p847 tmp)
  have n1126 : ¬ m.v 11 = m.v 157 := (fun tmp => c2860 m tmp p1130)
  have n1659 : ¬ m.v 28 ≤ m.v 165 := (fun tmp => neg_trans tmp p3525 n1844)
  have p1660 : m.v 165 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1659 tmp)
  have n1656 : ¬ m.v 11 = m.v 85 := (fun tmp => c4146 m tmp p1660)
  have n1980 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => neg_trans tmp p3525 n290)
  have p1981 : m.v 165 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n1980 tmp)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => c4930 m tmp p1981)
  have n898 : ¬ m.v 159 ≤ m.v 239 := (fun tmp => c1918 m p893 tmp)
  have p897 : m.v 239 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n898 tmp)
  have p3414 : m.v 230 ≤ m.v 159 := Classical.byContradiction (fun tmp => c104956 m p897 tmp)
  have n1684 : ¬ m.v 20 ≤ m.v 230 := (fun tmp => neg_trans tmp p3414 n2066)
  have p1685 : m.v 230 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n1684 tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c4210 m tmp p1685)
  have n1795 : ¬ m.v 19 ≤ m.v 230 := (fun tmp => neg_trans tmp p3414 n290)
  have p1796 : m.v 230 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n1795 tmp)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => c4480 m tmp p1796)
  have p3377 : m.v 229 ≤ m.v 159 := Classical.byContradiction (fun tmp => c104746 m p897 tmp)
  have n1647 : ¬ m.v 20 ≤ m.v 229 := (fun tmp => neg_trans tmp p3377 n2066)
  have p1648 : m.v 229 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n1647 tmp)
  have n1644 : ¬ m.v 10 = m.v 93 := (fun tmp => c4120 m tmp p1648)
  have n1758 : ¬ m.v 19 ≤ m.v 229 := (fun tmp => neg_trans tmp p3377 n290)
  have p1759 : m.v 229 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n1758 tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c4390 m tmp p1759)
  have n666 : ¬ m.v 85 ≤ m.v 175 := (fun tmp => c1412 m p659 tmp)
  have p3305 : m.v 238 ≤ m.v 175 := Classical.byContradiction (fun tmp => c105384 m p895 tmp)
  have n2426 : ¬ m.v 85 ≤ m.v 238 := (fun tmp => neg_trans tmp p3305 n666)
  have p2427 : m.v 238 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n2426 tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c6011 m tmp p2427)
  have n275 : ¬ m.v 19 ≤ m.v 158 := (fun tmp => c104200 m tmp n864)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c567 m tmp n275)
  have n1164 : ¬ m.v 11 ≤ m.v 158 := (fun tmp => c104148 m tmp n864)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => neg_eq_left tmp n1164)
  have n1312 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => c104121 m tmp n864)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => neg_eq_left tmp n1312)
  have n322 : ¬ m.v 20 ≤ m.v 166 := (fun tmp => neg_trans tmp p965 n338)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c669 m tmp n322)
  have n1203 : ¬ m.v 12 ≤ m.v 167 := (fun tmp => c104177 m tmp n876)
  have n1166 : ¬ m.v 12 ≤ m.v 166 := (fun tmp => neg_trans tmp p965 n1203)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => neg_eq_left tmp n1166)
  have n1129 : ¬ m.v 12 ≤ m.v 165 := (fun tmp => neg_trans tmp p950 n1203)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => neg_eq_left tmp n1129)
  have p1734 : m.v 167 ≤ m.v 28 := Classical.byContradiction (fun tmp => c104543 m p875 tmp)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => c4326 m tmp p1734)
  have n1277 : ¬ m.v 12 ≤ m.v 229 := (fun tmp => c101817 m tmp n1351)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => neg_eq_left tmp n1277)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103648 m tmp n731)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c103560 m tmp n731)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c1300 m p617 tmp)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1238 m p589 tmp)
  have n608 : ¬ m.v 85 ≤ m.v 165 := (fun tmp => neg_trans tmp p948 n666)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c1279 m tmp n608)
  have n221 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c448 m p206 tmp)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c104122 m tmp n878)
  have n1423 : ¬ m.v 10 ≤ m.v 166 := (fun tmp => neg_trans tmp p3562 n1349)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => neg_eq_left tmp n1423)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c633 m tmp n306)
  have n1386 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => neg_trans tmp p3525 n1349)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1386)
  have n401 : ¬ m.v 28 ≤ m.v 229 := (fun tmp => neg_trans tmp p3377 n1844)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c835 m tmp n401)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c104149 m tmp n878)
  have n1388 : ¬ m.v 11 ≤ m.v 229 := (fun tmp => neg_trans tmp p3377 n1201)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => neg_eq_left tmp n1388)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have n755 : ¬ m.v 93 ≤ m.v 239 := (fun tmp => c1608 m p747 tmp)
  have n693 : ¬ m.v 93 ≤ m.v 229 := (fun tmp => c103766 m tmp n755)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c1471 m tmp n693)
  have p1635 : m.v 37 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_eq_left p1641 tmp)
  have n1638 : ¬ m.v 158 ≤ m.v 38 := (fun tmp => c106957 m p1641 p1633 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans tmp p1635 n2732)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => neg_trans tmp p1635 n566)
  have n1303 : ¬ m.v 92 ≤ m.v 37 := (fun tmp => neg_trans tmp p1635 n2510)
  have n1266 : ¬ m.v 93 ≤ m.v 37 := (fun tmp => neg_trans tmp p1635 n564)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => neg_trans p579 tmp n1638)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => neg_eq_right tmp n1303)
  have n1271 : ¬ m.v 37 = m.v 93 := (fun tmp => neg_eq_right tmp n1266)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => c106914 m tmp n2001 n1779 n1308 n1123 n1160 n1271 n2507 n1110 n1397 n35 n2729 n2717 n2495 n1258 n1767 n1406 n1989 n97 n1295 n1147 n145 n1098 n1246 n1977 n1755 n298 n1135 n1385 n1283 n1394 n604 n394 n688)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => neg_trans p2520 tmp n205)
  have n2595 : ¬ m.v 20 ≤ m.v 15 := (fun tmp => neg_trans p2520 tmp n221)
  have n2410 : ¬ m.v 19 ≤ m.v 13 := (fun tmp => c102017 m tmp p2520)
  have n2484 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c102284 m tmp n2595)
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => neg_eq_right tmp n2410)
  have n2482 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2484)
  have n1410 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => c106936 m tmp n2482 n2408 n2558 n1124 n1197 n1074 n1073 n1062 n1061 n1075 n61 n1111 n35 n560 n1063 n2544 n262 n1099 n1286 n1138 n97 n1434 n1323 n51 n562 n2532 n3211 n3248 n2433 n253 n1804 n1693 n1126 n1656 n1644 n1274 n1175 n113 n1681 n1184 n160 n1792 n576 n1360 n67 n2421 n2470 n2396 n2384 n2458 n268 n1163 n1311 n314 n1172 n1422 n1730 n1212 n129 n1718 n618 n590 n360 n221 n283 n1200 n1348 n376)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1410)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n1410 tmp)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c106980 m n1118 n1409 p603 tmp n1779 p329)
  have p2521 : m.v 20 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_eq_right p2519 tmp)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c102276 m p2521 tmp)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have p1419 : m.v 29 = m.v 92 := Classical.byContradiction (fun tmp => c101089 m n97 n145 n394 n688 n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 tmp n1977 n1989 n2001 n2717 n2729 n2741)
  have n1412 : ¬ m.outer 101 := (fun tmp => c3550 m p1419 tmp p1411)
  exact c3555 m p1419 n1412 p1418


end RectangularCircumradii.Signed.GPEight
