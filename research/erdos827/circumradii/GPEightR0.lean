import GPEightG0
import GPEightG1
import GPEightG2
import GPEightG3
import GPEightG4
import GPEightG5
import GPEightG6
import GPEightG7
import GPEightG8
import GPEightG9
import GPEightG10
import GPEightG11
import GPEightG12
import GPEightG13
import GPEightG14
import GPEightG15
import GPEightG16
import GPEightG17
import GPEightG18
import GPEightG19
import GPEightG20
import GPEightG21
import GPEightG22
import GPEightG23
import GPEightG24
import GPEightG25

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c101014 (m : Model) : ¬ 1 < m.q 1839 → False := by
  intro n938
  have n981 : ¬ m.q 1838 < 1 := (fun tmp => c2243 m tmp)
  exact c2097 m n981 n938

theorem c101016 (m : Model) : m.q 1839 = 1 → False := by
  intro p996
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2125 m p938 p996

theorem c101017 (m : Model) : ¬ 1 < m.q 1847 → False := by
  intro n953
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2128 m p938 n953

theorem c101018 (m : Model) : m.v 303 ≤ m.v 239 → False := by
  intro p997
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2129 m p938 p997

theorem c101019 (m : Model) : m.v 303 ≤ m.v 231 → False := by
  intro p999
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2133 m p938 p999

theorem c101020 (m : Model) : m.v 303 ≤ m.v 229 → False := by
  intro p1001
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2137 m p938 p1001

theorem c101021 (m : Model) : m.v 239 ≤ m.v 231 → False := by
  intro p1003
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2141 m p938 p1003

theorem c101022 (m : Model) : m.v 239 ≤ m.v 229 → False := by
  intro p1005
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2145 m p938 p1005

theorem c101023 (m : Model) : m.v 231 ≤ m.v 229 → False := by
  intro p1007
  have p938 : 1 < m.q 1839 := Classical.byContradiction (fun tmp => c101014 m tmp)
  exact c2149 m p938 p1007

theorem c101025 (m : Model) : m.q 1847 = 1 → False := by
  intro p1010
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2155 m p953 p1010

theorem c101026 (m : Model) : ¬ 1 < m.q 1911 → False := by
  intro n968
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2158 m p953 n968

theorem c101027 (m : Model) : m.v 311 ≤ m.v 247 → False := by
  intro p1011
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2159 m p953 p1011

theorem c101028 (m : Model) : m.v 311 ≤ m.v 231 → False := by
  intro p1013
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2163 m p953 p1013

theorem c101029 (m : Model) : m.v 311 ≤ m.v 230 → False := by
  intro p1015
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2167 m p953 p1015

theorem c101030 (m : Model) : m.v 247 ≤ m.v 231 → False := by
  intro p1017
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2171 m p953 p1017

theorem c101031 (m : Model) : m.v 247 ≤ m.v 230 → False := by
  intro p1019
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2175 m p953 p1019

theorem c101032 (m : Model) : m.v 231 ≤ m.v 230 → False := by
  intro p1021
  have p953 : 1 < m.q 1847 := Classical.byContradiction (fun tmp => c101017 m tmp)
  exact c2179 m p953 p1021

theorem c101034 (m : Model) : m.q 1911 = 1 → False := by
  intro p1024
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2185 m p968 p1024

theorem c101035 (m : Model) : ¬ 1 < m.q 2423 → False := by
  intro n1025
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2188 m p968 n1025

theorem c101036 (m : Model) : m.v 375 ≤ m.v 247 → False := by
  intro p1026
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2189 m p968 p1026

theorem c101037 (m : Model) : m.v 375 ≤ m.v 239 → False := by
  intro p1028
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2193 m p968 p1028

theorem c101038 (m : Model) : m.v 375 ≤ m.v 238 → False := by
  intro p1030
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2197 m p968 p1030

theorem c101039 (m : Model) : m.v 247 ≤ m.v 239 → False := by
  intro p1032
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2201 m p968 p1032

theorem c101040 (m : Model) : m.v 247 ≤ m.v 238 → False := by
  intro p1034
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2205 m p968 p1034

theorem c101041 (m : Model) : m.v 239 ≤ m.v 238 → False := by
  intro p1036
  have p968 : 1 < m.q 1911 := Classical.byContradiction (fun tmp => c101026 m tmp)
  exact c2209 m p968 p1036

theorem c101043 (m : Model) : m.q 2423 = 1 → False := by
  intro p1039
  have p1025 : 1 < m.q 2423 := Classical.byContradiction (fun tmp => c101035 m tmp)
  exact c2215 m p1025 p1039

theorem c101044 (m : Model) : m.v 375 ≤ m.v 311 → False := by
  intro p1040
  have p1025 : 1 < m.q 2423 := Classical.byContradiction (fun tmp => c101035 m tmp)
  exact c2217 m p1025 p1040

theorem c101045 (m : Model) : m.v 375 ≤ m.v 303 → False := by
  intro p1042
  have p1025 : 1 < m.q 2423 := Classical.byContradiction (fun tmp => c101035 m tmp)
  exact c2221 m p1025 p1042

theorem c101047 (m : Model) : m.v 311 ≤ m.v 303 → False := by
  intro p1046
  have p1025 : 1 < m.q 2423 := Classical.byContradiction (fun tmp => c101035 m tmp)
  exact c2229 m p1025 p1046

theorem c101049 (m : Model) : m.v 303 ≤ m.v 302 → False := by
  intro p1050
  have p1025 : 1 < m.q 2423 := Classical.byContradiction (fun tmp => c101035 m tmp)
  exact c2237 m p1025 p1050

theorem c101050 (m : Model) : ¬ m.q 83 < 1 → False := by
  intro n3
  have n5 : ¬ 1 < m.q 84 := (fun tmp => c2250 m tmp)
  exact c5 m n3 n5

theorem c101051 (m : Model) : m.q 83 = 1 → False := by
  intro p4
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c4 m p3 p4

theorem c101052 (m : Model) : m.v 19 ≤ m.v 83 → False := by
  intro p7
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c8 m p3 p7

theorem c101053 (m : Model) : m.v 11 ≤ m.v 83 → False := by
  intro p9
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c12 m p3 p9

theorem c101054 (m : Model) : m.v 10 ≤ m.v 83 → False := by
  intro p11
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c16 m p3 p11

theorem c101055 (m : Model) : m.v 11 ≤ m.v 19 → False := by
  intro p13
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c20 m p3 p13

theorem c101056 (m : Model) : m.v 10 ≤ m.v 19 → False := by
  intro p15
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c24 m p3 p15

theorem c101057 (m : Model) : m.v 10 ≤ m.v 11 → False := by
  intro p17
  have p3 : m.q 83 < 1 := Classical.byContradiction (fun tmp => c101050 m tmp)
  exact c28 m p3 p17

theorem c101058 (m : Model) : ¬ m.q 84 < 1 → False := by
  intro n18
  have n20 : ¬ 1 < m.q 92 := (fun tmp => c2252 m tmp)
  exact c35 m n18 n20

theorem c101059 (m : Model) : m.q 84 = 1 → False := by
  intro p19
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c34 m p18 p19

theorem c101060 (m : Model) : m.v 20 ≤ m.v 84 → False := by
  intro p23
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c40 m p18 p23

theorem c101061 (m : Model) : m.v 12 ≤ m.v 84 → False := by
  intro p25
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c44 m p18 p25

theorem c101062 (m : Model) : m.v 10 ≤ m.v 84 → False := by
  intro p27
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c48 m p18 p27

theorem c101063 (m : Model) : m.v 12 ≤ m.v 20 → False := by
  intro p29
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c52 m p18 p29

theorem c101064 (m : Model) : m.v 10 ≤ m.v 20 → False := by
  intro p31
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c56 m p18 p31

theorem c101065 (m : Model) : m.v 10 ≤ m.v 12 → False := by
  intro p33
  have p18 : m.q 84 < 1 := Classical.byContradiction (fun tmp => c101058 m tmp)
  exact c60 m p18 p33

theorem c101066 (m : Model) : ¬ m.q 92 < 1 → False := by
  intro n81
  have n83 : ¬ 1 < m.q 156 := (fun tmp => c2254 m tmp)
  exact c161 m n81 n83

theorem c101067 (m : Model) : m.q 92 = 1 → False := by
  intro p82
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c160 m p81 p82

theorem c101068 (m : Model) : m.v 28 ≤ m.v 92 → False := by
  intro p85
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c166 m p81 p85

theorem c101069 (m : Model) : m.v 12 ≤ m.v 92 → False := by
  intro p87
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c170 m p81 p87

theorem c101070 (m : Model) : m.v 11 ≤ m.v 92 → False := by
  intro p89
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c174 m p81 p89

theorem c101071 (m : Model) : m.v 12 ≤ m.v 28 → False := by
  intro p91
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c178 m p81 p91

theorem c101072 (m : Model) : m.v 11 ≤ m.v 28 → False := by
  intro p93
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c182 m p81 p93

theorem c101073 (m : Model) : m.v 11 ≤ m.v 12 → False := by
  intro p95
  have p81 : m.q 92 < 1 := Classical.byContradiction (fun tmp => c101066 m tmp)
  exact c186 m p81 p95

theorem c101074 (m : Model) : ¬ m.q 156 < 1 → False := by
  intro n237
  have n239 : ¬ 1 < m.q 668 := (fun tmp => c2256 m tmp)
  exact c485 m n237 n239

theorem c101075 (m : Model) : m.q 156 = 1 → False := by
  intro p238
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c484 m p237 p238

theorem c101076 (m : Model) : m.v 28 ≤ m.v 156 → False := by
  intro p241
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c490 m p237 p241

theorem c101077 (m : Model) : m.v 20 ≤ m.v 156 → False := by
  intro p243
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c494 m p237 p243

theorem c101078 (m : Model) : m.v 19 ≤ m.v 156 → False := by
  intro p245
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c498 m p237 p245

theorem c101079 (m : Model) : m.v 20 ≤ m.v 28 → False := by
  intro p247
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c502 m p237 p247

theorem c101080 (m : Model) : m.v 19 ≤ m.v 28 → False := by
  intro p249
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c506 m p237 p249

theorem c101081 (m : Model) : m.v 19 ≤ m.v 20 → False := by
  intro p251
  have p237 : m.q 156 < 1 := Classical.byContradiction (fun tmp => c101074 m tmp)
  exact c510 m p237 p251

theorem c101082 (m : Model) : ¬ m.q 668 = 1 → ¬ m.v 12 = m.v 156 → ¬ m.v 20 = m.v 92 → ¬ m.v 28 = m.v 84 → ¬ m.v 11 = m.v 156 → ¬ m.v 19 = m.v 92 → ¬ m.v 28 = m.v 83 → ¬ m.v 10 = m.v 156 → ¬ m.v 19 = m.v 84 → ¬ m.v 20 = m.v 83 → ¬ m.v 10 = m.v 92 → ¬ m.v 11 = m.v 84 → ¬ m.v 12 = m.v 83 → ¬ m.v 10 = m.v 28 → ¬ m.v 11 = m.v 20 → ¬ m.v 12 = m.v 19 → False := by
  intro n548 n1052 n1064 n1076 n1089 n1101 n1113 n1237 n1249 n1261 n1607 n1619 n1631 n2347 n2359 n2371
  have n4 : ¬ m.q 83 = 1 := (fun tmp => c101051 m tmp)
  have n19 : ¬ m.q 84 = 1 := (fun tmp => c101059 m tmp)
  have n82 : ¬ m.q 92 = 1 := (fun tmp => c101067 m tmp)
  have n238 : ¬ m.q 156 = 1 := (fun tmp => c101075 m tmp)
  exact c8978 m n4 n19 n82 n238 n548 n1052 n1064 n1076 n1089 n1101 n1113 n1237 n1249 n1261 n1607 n1619 n1631 n2347 n2359 n2371

theorem c101083 (m : Model) : ¬ m.q 85 = 1 → ¬ m.q 93 = 1 → ¬ m.q 157 = 1 → ¬ m.q 669 = 1 → ¬ m.v 13 = m.v 157 → ¬ m.v 21 = m.v 93 → ¬ m.v 29 = m.v 85 → ¬ m.v 11 = m.v 157 → ¬ m.v 19 = m.v 93 → ¬ m.v 29 = m.v 83 → ¬ m.v 10 = m.v 157 → ¬ m.v 19 = m.v 85 → ¬ m.v 21 = m.v 83 → ¬ m.v 10 = m.v 93 → ¬ m.v 11 = m.v 85 → ¬ m.v 13 = m.v 83 → ¬ m.v 10 = m.v 29 → ¬ m.v 11 = m.v 21 → ¬ m.v 13 = m.v 19 → False := by
  intro n35 n97 n253 n562 n1061 n1073 n1086 n1126 n1138 n1150 n1274 n1286 n1298 n1644 n1656 n1668 n2384 n2396 n2408
  have n4 : ¬ m.q 83 = 1 := (fun tmp => c101051 m tmp)
  exact c8979 m n4 n35 n97 n253 n562 n1061 n1073 n1086 n1126 n1138 n1150 n1274 n1286 n1298 n1644 n1656 n1668 n2384 n2396 n2408

theorem c101084 (m : Model) : ¬ m.q 86 = 1 → ¬ m.q 94 = 1 → ¬ m.q 158 = 1 → ¬ m.q 670 = 1 → ¬ m.v 14 = m.v 158 → ¬ m.v 22 = m.v 94 → ¬ m.v 30 = m.v 86 → ¬ m.v 11 = m.v 158 → ¬ m.v 19 = m.v 94 → ¬ m.v 30 = m.v 83 → ¬ m.v 10 = m.v 158 → ¬ m.v 19 = m.v 86 → ¬ m.v 22 = m.v 83 → ¬ m.v 10 = m.v 94 → ¬ m.v 11 = m.v 86 → ¬ m.v 14 = m.v 83 → ¬ m.v 10 = m.v 30 → ¬ m.v 11 = m.v 22 → ¬ m.v 14 = m.v 19 → False := by
  intro n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 n1705 n2421 n2433 n2445
  have n4 : ¬ m.q 83 = 1 := (fun tmp => c101051 m tmp)
  exact c8980 m n4 n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 n1705 n2421 n2433 n2445

theorem c101085 (m : Model) : ¬ m.q 87 = 1 → ¬ m.q 95 = 1 → ¬ m.q 159 = 1 → ¬ m.q 671 = 1 → ¬ m.v 15 = m.v 159 → ¬ m.v 23 = m.v 95 → ¬ m.v 31 = m.v 87 → ¬ m.v 11 = m.v 159 → ¬ m.v 19 = m.v 95 → ¬ m.v 31 = m.v 83 → ¬ m.v 10 = m.v 159 → ¬ m.v 19 = m.v 87 → ¬ m.v 23 = m.v 83 → ¬ m.v 10 = m.v 95 → ¬ m.v 11 = m.v 87 → ¬ m.v 15 = m.v 83 → ¬ m.v 10 = m.v 31 → ¬ m.v 11 = m.v 23 → ¬ m.v 15 = m.v 19 → False := by
  intro n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 n1742 n2458 n2470 n2482
  have n4 : ¬ m.q 83 = 1 := (fun tmp => c101051 m tmp)
  exact c8981 m n4 n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 n1742 n2458 n2470 n2482

theorem c101086 (m : Model) : ¬ m.q 85 = 1 → ¬ m.q 101 = 1 → ¬ m.q 165 = 1 → ¬ m.q 677 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 21 = m.v 101 → ¬ m.v 37 = m.v 85 → ¬ m.v 12 = m.v 165 → ¬ m.v 20 = m.v 101 → ¬ m.v 37 = m.v 84 → ¬ m.v 10 = m.v 165 → ¬ m.v 20 = m.v 85 → ¬ m.v 21 = m.v 84 → ¬ m.v 10 = m.v 101 → ¬ m.v 12 = m.v 85 → ¬ m.v 13 = m.v 84 → ¬ m.v 10 = m.v 37 → ¬ m.v 12 = m.v 21 → ¬ m.v 13 = m.v 20 → False := by
  intro n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 n2519
  have n19 : ¬ m.q 84 = 1 := (fun tmp => c101059 m tmp)
  exact c8982 m n19 n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 n2519

theorem c101087 (m : Model) : ¬ m.q 86 = 1 → ¬ m.q 102 = 1 → ¬ m.q 166 = 1 → ¬ m.q 678 = 1 → ¬ m.v 14 = m.v 166 → ¬ m.v 22 = m.v 102 → ¬ m.v 38 = m.v 86 → ¬ m.v 12 = m.v 166 → ¬ m.v 20 = m.v 102 → ¬ m.v 38 = m.v 84 → ¬ m.v 10 = m.v 166 → ¬ m.v 20 = m.v 86 → ¬ m.v 22 = m.v 84 → ¬ m.v 10 = m.v 102 → ¬ m.v 12 = m.v 86 → ¬ m.v 14 = m.v 84 → ¬ m.v 10 = m.v 38 → ¬ m.v 12 = m.v 22 → ¬ m.v 14 = m.v 20 → False := by
  intro n51 n160 n314 n618 n1099 n1111 n1124 n1172 n1184 n1197 n1422 n1434 n1446 n1792 n1804 n1816 n2532 n2544 n2556
  have n19 : ¬ m.q 84 = 1 := (fun tmp => c101059 m tmp)
  exact c8983 m n19 n51 n160 n314 n618 n1099 n1111 n1124 n1172 n1184 n1197 n1422 n1434 n1446 n1792 n1804 n1816 n2532 n2544 n2556

theorem c101088 (m : Model) : ¬ m.q 87 = 1 → ¬ m.q 103 = 1 → ¬ m.q 167 = 1 → ¬ m.q 679 = 1 → ¬ m.v 15 = m.v 167 → ¬ m.v 23 = m.v 103 → ¬ m.v 39 = m.v 87 → ¬ m.v 12 = m.v 167 → ¬ m.v 20 = m.v 103 → ¬ m.v 39 = m.v 84 → ¬ m.v 10 = m.v 167 → ¬ m.v 20 = m.v 87 → ¬ m.v 23 = m.v 84 → ¬ m.v 10 = m.v 103 → ¬ m.v 12 = m.v 87 → ¬ m.v 15 = m.v 84 → ¬ m.v 10 = m.v 39 → ¬ m.v 12 = m.v 23 → ¬ m.v 15 = m.v 20 → False := by
  intro n67 n176 n330 n632 n1100 n1112 n1125 n1209 n1221 n1234 n1459 n1471 n1483 n1829 n1841 n1853 n2569 n2581 n2593
  have n19 : ¬ m.q 84 = 1 := (fun tmp => c101059 m tmp)
  exact c8984 m n19 n67 n176 n330 n632 n1100 n1112 n1125 n1209 n1221 n1234 n1459 n1471 n1483 n1829 n1841 n1853 n2569 n2581 n2593

theorem c101089 (m : Model) : ¬ m.q 93 = 1 → ¬ m.q 101 = 1 → ¬ m.q 229 = 1 → ¬ m.q 741 = 1 → ¬ m.v 13 = m.v 229 → ¬ m.v 29 = m.v 101 → ¬ m.v 37 = m.v 93 → ¬ m.v 12 = m.v 229 → ¬ m.v 28 = m.v 101 → ¬ m.v 37 = m.v 92 → ¬ m.v 11 = m.v 229 → ¬ m.v 28 = m.v 93 → ¬ m.v 29 = m.v 92 → ¬ m.v 11 = m.v 101 → ¬ m.v 12 = m.v 93 → ¬ m.v 13 = m.v 92 → ¬ m.v 11 = m.v 37 → ¬ m.v 12 = m.v 29 → ¬ m.v 13 = m.v 28 → False := by
  intro n97 n145 n394 n688 n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 n1419 n1977 n1989 n2001 n2717 n2729 n2741
  have n82 : ¬ m.q 92 = 1 := (fun tmp => c101067 m tmp)
  exact c8988 m n82 n97 n145 n394 n688 n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 n1419 n1977 n1989 n2001 n2717 n2729 n2741

theorem c101090 (m : Model) : ¬ m.q 94 = 1 → ¬ m.q 102 = 1 → ¬ m.q 230 = 1 → ¬ m.q 742 = 1 → ¬ m.v 14 = m.v 230 → ¬ m.v 30 = m.v 102 → ¬ m.v 38 = m.v 94 → ¬ m.v 12 = m.v 230 → ¬ m.v 28 = m.v 102 → ¬ m.v 38 = m.v 92 → ¬ m.v 11 = m.v 230 → ¬ m.v 28 = m.v 94 → ¬ m.v 30 = m.v 92 → ¬ m.v 11 = m.v 102 → ¬ m.v 12 = m.v 94 → ¬ m.v 14 = m.v 92 → ¬ m.v 11 = m.v 38 → ¬ m.v 12 = m.v 30 → ¬ m.v 14 = m.v 28 → False := by
  intro n113 n160 n409 n703 n1247 n1259 n1272 n1320 n1332 n1345 n1431 n1443 n1456 n2014 n2026 n2038 n2754 n2766 n2778
  have n82 : ¬ m.q 92 = 1 := (fun tmp => c101067 m tmp)
  exact c8989 m n82 n113 n160 n409 n703 n1247 n1259 n1272 n1320 n1332 n1345 n1431 n1443 n1456 n2014 n2026 n2038 n2754 n2766 n2778

theorem c101091 (m : Model) : ¬ m.q 95 = 1 → ¬ m.q 103 = 1 → ¬ m.q 231 = 1 → ¬ m.q 743 = 1 → ¬ m.v 15 = m.v 231 → ¬ m.v 31 = m.v 103 → ¬ m.v 39 = m.v 95 → ¬ m.v 12 = m.v 231 → ¬ m.v 28 = m.v 103 → ¬ m.v 39 = m.v 92 → ¬ m.v 11 = m.v 231 → ¬ m.v 28 = m.v 95 → ¬ m.v 31 = m.v 92 → ¬ m.v 11 = m.v 103 → ¬ m.v 12 = m.v 95 → ¬ m.v 15 = m.v 92 → ¬ m.v 11 = m.v 39 → ¬ m.v 12 = m.v 31 → ¬ m.v 15 = m.v 28 → False := by
  intro n129 n176 n424 n718 n1248 n1260 n1273 n1357 n1369 n1382 n1468 n1480 n1493 n2051 n2063 n2075 n2791 n2803 n2815
  have n82 : ¬ m.q 92 = 1 := (fun tmp => c101067 m tmp)
  exact c8990 m n82 n129 n176 n424 n718 n1248 n1260 n1273 n1357 n1369 n1382 n1468 n1480 n1493 n2051 n2063 n2075 n2791 n2803 n2815

theorem c101092 (m : Model) : ¬ m.q 157 = 1 → ¬ m.q 165 = 1 → ¬ m.q 229 = 1 → ¬ m.q 1253 = 1 → ¬ m.v 21 = m.v 229 → ¬ m.v 29 = m.v 165 → ¬ m.v 37 = m.v 157 → ¬ m.v 20 = m.v 229 → ¬ m.v 28 = m.v 165 → ¬ m.v 37 = m.v 156 → ¬ m.v 19 = m.v 229 → ¬ m.v 28 = m.v 157 → ¬ m.v 29 = m.v 156 → ¬ m.v 19 = m.v 165 → ¬ m.v 20 = m.v 157 → ¬ m.v 21 = m.v 156 → ¬ m.v 19 = m.v 37 → ¬ m.v 20 = m.v 29 → ¬ m.v 21 = m.v 28 → False := by
  intro n253 n298 n394 n838 n1616 n1628 n1641 n1653 n1665 n1678 n1764 n1776 n1789 n1986 n1998 n2011 n3087 n3099 n3111
  have n238 : ¬ m.q 156 = 1 := (fun tmp => c101075 m tmp)
  exact c8998 m n238 n253 n298 n394 n838 n1616 n1628 n1641 n1653 n1665 n1678 n1764 n1776 n1789 n1986 n1998 n2011 n3087 n3099 n3111

theorem c101093 (m : Model) : ¬ m.q 158 = 1 → ¬ m.q 166 = 1 → ¬ m.q 230 = 1 → ¬ m.q 1254 = 1 → ¬ m.v 22 = m.v 230 → ¬ m.v 30 = m.v 166 → ¬ m.v 38 = m.v 158 → ¬ m.v 20 = m.v 230 → ¬ m.v 28 = m.v 166 → ¬ m.v 38 = m.v 156 → ¬ m.v 19 = m.v 230 → ¬ m.v 28 = m.v 158 → ¬ m.v 30 = m.v 156 → ¬ m.v 19 = m.v 166 → ¬ m.v 20 = m.v 158 → ¬ m.v 22 = m.v 156 → ¬ m.v 19 = m.v 38 → ¬ m.v 20 = m.v 30 → ¬ m.v 22 = m.v 28 → False := by
  intro n268 n314 n409 n852 n1617 n1629 n1642 n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 n3148
  have n238 : ¬ m.q 156 = 1 := (fun tmp => c101075 m tmp)
  exact c8999 m n238 n268 n314 n409 n852 n1617 n1629 n1642 n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 n3148

theorem c101094 (m : Model) : ¬ m.q 159 = 1 → ¬ m.q 167 = 1 → ¬ m.q 231 = 1 → ¬ m.q 1255 = 1 → ¬ m.v 23 = m.v 231 → ¬ m.v 31 = m.v 167 → ¬ m.v 39 = m.v 159 → ¬ m.v 20 = m.v 231 → ¬ m.v 28 = m.v 167 → ¬ m.v 39 = m.v 156 → ¬ m.v 19 = m.v 231 → ¬ m.v 28 = m.v 159 → ¬ m.v 31 = m.v 156 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 159 → ¬ m.v 23 = m.v 156 → ¬ m.v 19 = m.v 39 → ¬ m.v 20 = m.v 31 → ¬ m.v 23 = m.v 28 → False := by
  intro n283 n330 n424 n866 n1618 n1630 n1643 n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185
  have n238 : ¬ m.q 156 = 1 := (fun tmp => c101075 m tmp)
  exact c9000 m n238 n283 n330 n424 n866 n1618 n1630 n1643 n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185

theorem c101095 (m : Model) : ¬ m.q 229 = 1 → ¬ m.q 231 = 1 → ¬ m.q 239 = 1 → ¬ m.q 303 = 1 → ¬ m.v 31 = m.v 303 → ¬ m.v 39 = m.v 239 → ¬ m.v 47 = m.v 231 → ¬ m.v 29 = m.v 303 → ¬ m.v 37 = m.v 239 → ¬ m.v 47 = m.v 229 → ¬ m.v 28 = m.v 303 → ¬ m.v 37 = m.v 231 → ¬ m.v 39 = m.v 229 → ¬ m.v 28 = m.v 239 → ¬ m.v 29 = m.v 231 → ¬ m.v 31 = m.v 229 → ¬ m.v 28 = m.v 47 → ¬ m.v 29 = m.v 39 → ¬ m.v 31 = m.v 37 → False := by
  intro n394 n424 n455 n502 n1988 n2000 n2013 n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 n3518
  have n996 : ¬ m.q 1839 = 1 := (fun tmp => c101016 m tmp)
  exact c9009 m n394 n424 n455 n502 n996 n1988 n2000 n2013 n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 n3518

theorem c101096 (m : Model) : ¬ m.q 230 = 1 → ¬ m.q 231 = 1 → ¬ m.q 247 = 1 → ¬ m.q 311 = 1 → ¬ m.v 31 = m.v 311 → ¬ m.v 39 = m.v 247 → ¬ m.v 55 = m.v 231 → ¬ m.v 30 = m.v 311 → ¬ m.v 38 = m.v 247 → ¬ m.v 55 = m.v 230 → ¬ m.v 28 = m.v 311 → ¬ m.v 38 = m.v 231 → ¬ m.v 39 = m.v 230 → ¬ m.v 28 = m.v 247 → ¬ m.v 30 = m.v 231 → ¬ m.v 31 = m.v 230 → ¬ m.v 28 = m.v 55 → ¬ m.v 30 = m.v 39 → ¬ m.v 31 = m.v 38 → False := by
  intro n409 n424 n471 n517 n2025 n2037 n2050 n2062 n2074 n2087 n2172 n2184 n2197 n2283 n2295 n2308 n3531 n3543 n3555
  have n1010 : ¬ m.q 1847 = 1 := (fun tmp => c101025 m tmp)
  exact c9010 m n409 n424 n471 n517 n1010 n2025 n2037 n2050 n2062 n2074 n2087 n2172 n2184 n2197 n2283 n2295 n2308 n3531 n3543 n3555

theorem c101097 (m : Model) : ¬ m.q 238 = 1 → ¬ m.q 239 = 1 → ¬ m.q 247 = 1 → ¬ m.q 375 = 1 → ¬ m.v 31 = m.v 375 → ¬ m.v 47 = m.v 247 → ¬ m.v 55 = m.v 239 → ¬ m.v 30 = m.v 375 → ¬ m.v 46 = m.v 247 → ¬ m.v 55 = m.v 238 → ¬ m.v 29 = m.v 375 → ¬ m.v 46 = m.v 239 → ¬ m.v 47 = m.v 238 → ¬ m.v 29 = m.v 247 → ¬ m.v 30 = m.v 239 → ¬ m.v 31 = m.v 238 → ¬ m.v 29 = m.v 55 → ¬ m.v 30 = m.v 47 → ¬ m.v 31 = m.v 46 → False := by
  intro n439 n455 n471 n533 n2099 n2111 n2124 n2136 n2148 n2161 n2173 n2185 n2198 n2320 n2332 n2345 n3568 n3580 n3592
  have n1024 : ¬ m.q 1911 = 1 := (fun tmp => c101034 m tmp)
  exact c9011 m n439 n455 n471 n533 n1024 n2099 n2111 n2124 n2136 n2148 n2161 n2173 n2185 n2198 n2320 n2332 n2345 n3568 n3580 n3592

theorem c101098 (m : Model) : ¬ m.q 302 = 1 → ¬ m.q 303 = 1 → ¬ m.q 311 = 1 → ¬ m.q 375 = 1 → ¬ m.v 39 = m.v 375 → ¬ m.v 47 = m.v 311 → ¬ m.v 55 = m.v 303 → ¬ m.v 38 = m.v 375 → ¬ m.v 46 = m.v 311 → ¬ m.v 55 = m.v 302 → ¬ m.v 37 = m.v 375 → ¬ m.v 46 = m.v 303 → ¬ m.v 47 = m.v 302 → ¬ m.v 37 = m.v 311 → ¬ m.v 38 = m.v 303 → ¬ m.v 39 = m.v 302 → ¬ m.v 37 = m.v 55 → ¬ m.v 38 = m.v 47 → ¬ m.v 39 = m.v 46 → False := by
  intro n487 n502 n517 n533 n2210 n2222 n2235 n2247 n2259 n2272 n2284 n2296 n2309 n2321 n2333 n2346 n3605 n3617 n3629
  have n1039 : ¬ m.q 2423 = 1 := (fun tmp => c101043 m tmp)
  exact c9012 m n487 n502 n517 n533 n1039 n2210 n2222 n2235 n2247 n2259 n2272 n2284 n2296 n2309 n2321 n2333 n2346 n3605 n3617 n3629

theorem c101099 (m : Model) : ¬ m.q 741 = 1 → ¬ m.q 743 = 1 → ¬ m.q 751 = 1 → ¬ m.q 815 = 1 → ¬ m.v 95 = m.v 303 → ¬ m.v 103 = m.v 239 → ¬ m.v 111 = m.v 231 → ¬ m.v 93 = m.v 303 → ¬ m.v 101 = m.v 239 → ¬ m.v 111 = m.v 229 → ¬ m.v 92 = m.v 303 → ¬ m.v 101 = m.v 231 → ¬ m.v 103 = m.v 229 → ¬ m.v 92 = m.v 239 → ¬ m.v 93 = m.v 231 → ¬ m.v 95 = m.v 229 → ¬ m.v 92 = m.v 111 → ¬ m.v 93 = m.v 103 → ¬ m.v 95 = m.v 101 → False := by
  intro n688 n718 n748 n793 n2728 n2740 n2753 n2801 n2813 n2826 n2875 n2887 n2900 n2986 n2998 n3011 n3503 n3515 n3528
  have n996 : ¬ m.q 1839 = 1 := (fun tmp => c101016 m tmp)
  exact c9024 m n688 n718 n748 n793 n996 n2728 n2740 n2753 n2801 n2813 n2826 n2875 n2887 n2900 n2986 n2998 n3011 n3503 n3515 n3528

theorem c101100 (m : Model) : ¬ m.q 742 = 1 → ¬ m.q 743 = 1 → ¬ m.q 759 = 1 → ¬ m.q 823 = 1 → ¬ m.v 95 = m.v 311 → ¬ m.v 103 = m.v 247 → ¬ m.v 119 = m.v 231 → ¬ m.v 94 = m.v 311 → ¬ m.v 102 = m.v 247 → ¬ m.v 119 = m.v 230 → ¬ m.v 92 = m.v 311 → ¬ m.v 102 = m.v 231 → ¬ m.v 103 = m.v 230 → ¬ m.v 92 = m.v 247 → ¬ m.v 94 = m.v 231 → ¬ m.v 95 = m.v 230 → ¬ m.v 92 = m.v 119 → ¬ m.v 94 = m.v 103 → ¬ m.v 95 = m.v 102 → False := by
  intro n703 n718 n763 n808 n2765 n2777 n2790 n2802 n2814 n2827 n2912 n2924 n2937 n3023 n3035 n3048 n3540 n3552 n3565
  have n1010 : ¬ m.q 1847 = 1 := (fun tmp => c101025 m tmp)
  exact c9025 m n703 n718 n763 n808 n1010 n2765 n2777 n2790 n2802 n2814 n2827 n2912 n2924 n2937 n3023 n3035 n3048 n3540 n3552 n3565

theorem c101101 (m : Model) : ¬ m.q 750 = 1 → ¬ m.q 751 = 1 → ¬ m.q 759 = 1 → ¬ m.q 887 = 1 → ¬ m.v 95 = m.v 375 → ¬ m.v 111 = m.v 247 → ¬ m.v 119 = m.v 239 → ¬ m.v 94 = m.v 375 → ¬ m.v 110 = m.v 247 → ¬ m.v 119 = m.v 238 → ¬ m.v 93 = m.v 375 → ¬ m.v 110 = m.v 239 → ¬ m.v 111 = m.v 238 → ¬ m.v 93 = m.v 247 → ¬ m.v 94 = m.v 239 → ¬ m.v 95 = m.v 238 → ¬ m.v 93 = m.v 119 → ¬ m.v 94 = m.v 111 → ¬ m.v 95 = m.v 110 → False := by
  intro n733 n748 n763 n823 n2839 n2851 n2864 n2876 n2888 n2901 n2913 n2925 n2938 n3060 n3072 n3085 n3577 n3589 n3602
  have n1024 : ¬ m.q 1911 = 1 := (fun tmp => c101034 m tmp)
  exact c9026 m n733 n748 n763 n823 n1024 n2839 n2851 n2864 n2876 n2888 n2901 n2913 n2925 n2938 n3060 n3072 n3085 n3577 n3589 n3602

theorem c101102 (m : Model) : ¬ m.q 814 = 1 → ¬ m.q 815 = 1 → ¬ m.q 823 = 1 → ¬ m.q 887 = 1 → ¬ m.v 103 = m.v 375 → ¬ m.v 111 = m.v 311 → ¬ m.v 119 = m.v 303 → ¬ m.v 102 = m.v 375 → ¬ m.v 110 = m.v 311 → ¬ m.v 119 = m.v 302 → ¬ m.v 101 = m.v 375 → ¬ m.v 110 = m.v 303 → ¬ m.v 111 = m.v 302 → ¬ m.v 101 = m.v 311 → ¬ m.v 102 = m.v 303 → ¬ m.v 103 = m.v 302 → ¬ m.v 101 = m.v 119 → ¬ m.v 102 = m.v 111 → ¬ m.v 103 = m.v 110 → False := by
  intro n778 n793 n808 n823 n2950 n2962 n2975 n2987 n2999 n3012 n3024 n3036 n3049 n3061 n3073 n3086 n3614 n3626 n3639
  have n1039 : ¬ m.q 2423 = 1 := (fun tmp => c101043 m tmp)
  exact c9027 m n778 n793 n808 n823 n1039 n2950 n2962 n2975 n2987 n2999 n3012 n3024 n3036 n3049 n3061 n3073 n3086 n3614 n3626 n3639

theorem c101103 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.q 1255 = 1 → ¬ m.q 1263 = 1 → ¬ m.q 1327 = 1 → ¬ m.v 159 = m.v 303 → ¬ m.v 167 = m.v 239 → ¬ m.v 175 = m.v 231 → ¬ m.v 157 = m.v 303 → ¬ m.v 165 = m.v 239 → ¬ m.v 175 = m.v 229 → ¬ m.v 156 = m.v 303 → ¬ m.v 165 = m.v 231 → ¬ m.v 167 = m.v 229 → ¬ m.v 156 = m.v 239 → ¬ m.v 157 = m.v 231 → ¬ m.v 159 = m.v 229 → ¬ m.v 156 = m.v 175 → ¬ m.v 157 = m.v 167 → ¬ m.v 159 = m.v 165 → False := by
  intro n838 n866 n894 n937 n3098 n3110 n3123 n3171 n3183 n3196 n3245 n3257 n3270 n3356 n3368 n3381 n3504 n3516 n3529
  have n996 : ¬ m.q 1839 = 1 := (fun tmp => c101016 m tmp)
  exact c9029 m n838 n866 n894 n937 n996 n3098 n3110 n3123 n3171 n3183 n3196 n3245 n3257 n3270 n3356 n3368 n3381 n3504 n3516 n3529

theorem c101104 (m : Model) : ¬ m.q 1254 = 1 → ¬ m.q 1255 = 1 → ¬ m.q 1271 = 1 → ¬ m.q 1335 = 1 → ¬ m.v 159 = m.v 311 → ¬ m.v 167 = m.v 247 → ¬ m.v 183 = m.v 231 → ¬ m.v 158 = m.v 311 → ¬ m.v 166 = m.v 247 → ¬ m.v 183 = m.v 230 → ¬ m.v 156 = m.v 311 → ¬ m.v 166 = m.v 231 → ¬ m.v 167 = m.v 230 → ¬ m.v 156 = m.v 247 → ¬ m.v 158 = m.v 231 → ¬ m.v 159 = m.v 230 → ¬ m.v 156 = m.v 183 → ¬ m.v 158 = m.v 167 → ¬ m.v 159 = m.v 166 → False := by
  intro n852 n866 n908 n952 n3135 n3147 n3160 n3172 n3184 n3197 n3282 n3294 n3307 n3393 n3405 n3418 n3541 n3553 n3566
  have n1010 : ¬ m.q 1847 = 1 := (fun tmp => c101025 m tmp)
  exact c9030 m n852 n866 n908 n952 n1010 n3135 n3147 n3160 n3172 n3184 n3197 n3282 n3294 n3307 n3393 n3405 n3418 n3541 n3553 n3566

theorem c101105 (m : Model) : ¬ m.q 1262 = 1 → ¬ m.q 1263 = 1 → ¬ m.q 1271 = 1 → ¬ m.q 1399 = 1 → ¬ m.v 159 = m.v 375 → ¬ m.v 175 = m.v 247 → ¬ m.v 183 = m.v 239 → ¬ m.v 158 = m.v 375 → ¬ m.v 174 = m.v 247 → ¬ m.v 183 = m.v 238 → ¬ m.v 157 = m.v 375 → ¬ m.v 174 = m.v 239 → ¬ m.v 175 = m.v 238 → ¬ m.v 157 = m.v 247 → ¬ m.v 158 = m.v 239 → ¬ m.v 159 = m.v 238 → ¬ m.v 157 = m.v 183 → ¬ m.v 158 = m.v 175 → ¬ m.v 159 = m.v 174 → False := by
  intro n880 n894 n908 n967 n3209 n3221 n3234 n3246 n3258 n3271 n3283 n3295 n3308 n3430 n3442 n3455 n3578 n3590 n3603
  have n1024 : ¬ m.q 1911 = 1 := (fun tmp => c101034 m tmp)
  exact c9031 m n880 n894 n908 n967 n1024 n3209 n3221 n3234 n3246 n3258 n3271 n3283 n3295 n3308 n3430 n3442 n3455 n3578 n3590 n3603

theorem c101106 (m : Model) : ¬ m.q 1326 = 1 → ¬ m.q 1327 = 1 → ¬ m.q 1335 = 1 → ¬ m.q 1399 = 1 → ¬ m.v 167 = m.v 375 → ¬ m.v 175 = m.v 311 → ¬ m.v 183 = m.v 303 → ¬ m.v 166 = m.v 375 → ¬ m.v 174 = m.v 311 → ¬ m.v 183 = m.v 302 → ¬ m.v 165 = m.v 375 → ¬ m.v 174 = m.v 303 → ¬ m.v 175 = m.v 302 → ¬ m.v 165 = m.v 311 → ¬ m.v 166 = m.v 303 → ¬ m.v 167 = m.v 302 → ¬ m.v 165 = m.v 183 → ¬ m.v 166 = m.v 175 → ¬ m.v 167 = m.v 174 → False := by
  intro n922 n937 n952 n967 n3320 n3332 n3345 n3357 n3369 n3382 n3394 n3406 n3419 n3431 n3443 n3456 n3615 n3627 n3640
  have n1039 : ¬ m.q 2423 = 1 := (fun tmp => c101043 m tmp)
  exact c9032 m n922 n937 n952 n967 n1039 n3320 n3332 n3345 n3357 n3369 n3382 n3394 n3406 n3419 n3431 n3443 n3456 n3615 n3627 n3640

theorem c101107 (m : Model) : ¬ m.q 1838 = 1 → ¬ m.v 231 = m.v 375 → ¬ m.v 239 = m.v 311 → ¬ m.v 247 = m.v 303 → ¬ m.v 230 = m.v 375 → ¬ m.v 238 = m.v 311 → ¬ m.v 247 = m.v 302 → ¬ m.v 229 = m.v 375 → ¬ m.v 238 = m.v 303 → ¬ m.v 239 = m.v 302 → ¬ m.v 229 = m.v 311 → ¬ m.v 230 = m.v 303 → ¬ m.v 231 = m.v 302 → ¬ m.v 229 = m.v 247 → ¬ m.v 230 = m.v 239 → ¬ m.v 231 = m.v 238 → False := by
  intro n982 n3468 n3480 n3493 n3505 n3517 n3530 n3542 n3554 n3567 n3579 n3591 n3604 n3616 n3628 n3641
  have n996 : ¬ m.q 1839 = 1 := (fun tmp => c101016 m tmp)
  have n1010 : ¬ m.q 1847 = 1 := (fun tmp => c101025 m tmp)
  have n1024 : ¬ m.q 1911 = 1 := (fun tmp => c101034 m tmp)
  have n1039 : ¬ m.q 2423 = 1 := (fun tmp => c101043 m tmp)
  exact c9033 m n982 n996 n1010 n1024 n1039 n3468 n3480 n3493 n3505 n3517 n3530 n3542 n3554 n3567 n3579 n3591 n3604 n3616 n3628 n3641

theorem c101108 (m : Model) : ¬ m.v 11 ≤ m.v 10 → False := by
  intro n16
  have n17 : ¬ m.v 10 ≤ m.v 11 := (fun tmp => c101057 m tmp)
  exact neg_total n17 n16

theorem c101109 (m : Model) : ¬ m.v 12 ≤ m.v 10 → False := by
  intro n32
  have n33 : ¬ m.v 10 ≤ m.v 12 := (fun tmp => c101065 m tmp)
  exact neg_total n33 n32

theorem c101110 (m : Model) : ¬ m.v 19 ≤ m.v 10 → False := by
  intro n14
  have n15 : ¬ m.v 10 ≤ m.v 19 := (fun tmp => c101056 m tmp)
  exact neg_total n15 n14

theorem c101111 (m : Model) : ¬ m.v 20 ≤ m.v 10 → False := by
  intro n30
  have n31 : ¬ m.v 10 ≤ m.v 20 := (fun tmp => c101064 m tmp)
  exact neg_total n31 n30

theorem c101112 (m : Model) : ¬ m.v 83 ≤ m.v 10 → False := by
  intro n10
  have n11 : ¬ m.v 10 ≤ m.v 83 := (fun tmp => c101054 m tmp)
  exact neg_total n11 n10

theorem c101113 (m : Model) : ¬ m.v 84 ≤ m.v 10 → False := by
  intro n26
  have n27 : ¬ m.v 10 ≤ m.v 84 := (fun tmp => c101062 m tmp)
  exact neg_total n27 n26

theorem c101114 (m : Model) : ¬ m.v 12 ≤ m.v 11 → False := by
  intro n94
  have n95 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c101073 m tmp)
  exact neg_total n95 n94

theorem c101115 (m : Model) : ¬ m.v 19 ≤ m.v 11 → False := by
  intro n12
  have n13 : ¬ m.v 11 ≤ m.v 19 := (fun tmp => c101055 m tmp)
  exact neg_total n13 n12

theorem c101116 (m : Model) : ¬ m.v 28 ≤ m.v 11 → False := by
  intro n92
  have n93 : ¬ m.v 11 ≤ m.v 28 := (fun tmp => c101072 m tmp)
  exact neg_total n93 n92

theorem c101117 (m : Model) : ¬ m.v 83 ≤ m.v 11 → False := by
  intro n8
  have n9 : ¬ m.v 11 ≤ m.v 83 := (fun tmp => c101053 m tmp)
  exact neg_total n9 n8

theorem c101118 (m : Model) : ¬ m.v 92 ≤ m.v 11 → False := by
  intro n88
  have n89 : ¬ m.v 11 ≤ m.v 92 := (fun tmp => c101070 m tmp)
  exact neg_total n89 n88

theorem c101119 (m : Model) : ¬ m.v 20 ≤ m.v 12 → False := by
  intro n28
  have n29 : ¬ m.v 12 ≤ m.v 20 := (fun tmp => c101063 m tmp)
  exact neg_total n29 n28

theorem c101120 (m : Model) : ¬ m.v 28 ≤ m.v 12 → False := by
  intro n90
  have n91 : ¬ m.v 12 ≤ m.v 28 := (fun tmp => c101071 m tmp)
  exact neg_total n91 n90

theorem c101121 (m : Model) : ¬ m.v 84 ≤ m.v 12 → False := by
  intro n24
  have n25 : ¬ m.v 12 ≤ m.v 84 := (fun tmp => c101061 m tmp)
  exact neg_total n25 n24

theorem c101122 (m : Model) : ¬ m.v 92 ≤ m.v 12 → False := by
  intro n86
  have n87 : ¬ m.v 12 ≤ m.v 92 := (fun tmp => c101069 m tmp)
  exact neg_total n87 n86

theorem c101123 (m : Model) : ¬ m.v 20 ≤ m.v 19 → False := by
  intro n250
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_total n251 n250

theorem c101124 (m : Model) : ¬ m.v 28 ≤ m.v 19 → False := by
  intro n248
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_total n249 n248

theorem c101125 (m : Model) : ¬ m.v 83 ≤ m.v 19 → False := by
  intro n6
  have n7 : ¬ m.v 19 ≤ m.v 83 := (fun tmp => c101052 m tmp)
  exact neg_total n7 n6

theorem c101126 (m : Model) : ¬ m.v 156 ≤ m.v 19 → False := by
  intro n244
  have n245 : ¬ m.v 19 ≤ m.v 156 := (fun tmp => c101078 m tmp)
  exact neg_total n245 n244

theorem c101127 (m : Model) : ¬ m.v 28 ≤ m.v 20 → False := by
  intro n246
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_total n247 n246

theorem c101128 (m : Model) : ¬ m.v 84 ≤ m.v 20 → False := by
  intro n22
  have n23 : ¬ m.v 20 ≤ m.v 84 := (fun tmp => c101060 m tmp)
  exact neg_total n23 n22

theorem c101129 (m : Model) : ¬ m.v 156 ≤ m.v 20 → False := by
  intro n242
  have n243 : ¬ m.v 20 ≤ m.v 156 := (fun tmp => c101077 m tmp)
  exact neg_total n243 n242

theorem c101130 (m : Model) : ¬ m.v 92 ≤ m.v 28 → False := by
  intro n84
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_total n85 n84

theorem c101131 (m : Model) : ¬ m.v 156 ≤ m.v 28 → False := by
  intro n240
  have n241 : ¬ m.v 28 ≤ m.v 156 := (fun tmp => c101076 m tmp)
  exact neg_total n241 n240

theorem c101132 (m : Model) : ¬ m.v 229 ≤ m.v 231 → False := by
  intro n1008
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_total n1008 n1007

theorem c101133 (m : Model) : ¬ m.v 229 ≤ m.v 239 → False := by
  intro n1006
  have n1005 : ¬ m.v 239 ≤ m.v 229 := (fun tmp => c101022 m tmp)
  exact neg_total n1006 n1005

theorem c101134 (m : Model) : ¬ m.v 229 ≤ m.v 303 → False := by
  intro n1002
  have n1001 : ¬ m.v 303 ≤ m.v 229 := (fun tmp => c101020 m tmp)
  exact neg_total n1002 n1001

theorem c101135 (m : Model) : ¬ m.v 230 ≤ m.v 231 → False := by
  intro n1022
  have n1021 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c101032 m tmp)
  exact neg_total n1022 n1021

theorem c101136 (m : Model) : ¬ m.v 230 ≤ m.v 247 → False := by
  intro n1020
  have n1019 : ¬ m.v 247 ≤ m.v 230 := (fun tmp => c101031 m tmp)
  exact neg_total n1020 n1019

theorem c101137 (m : Model) : ¬ m.v 230 ≤ m.v 311 → False := by
  intro n1016
  have n1015 : ¬ m.v 311 ≤ m.v 230 := (fun tmp => c101029 m tmp)
  exact neg_total n1016 n1015

theorem c101138 (m : Model) : ¬ m.v 231 ≤ m.v 239 → False := by
  intro n1004
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_total n1004 n1003

theorem c101139 (m : Model) : ¬ m.v 231 ≤ m.v 247 → False := by
  intro n1018
  have n1017 : ¬ m.v 247 ≤ m.v 231 := (fun tmp => c101030 m tmp)
  exact neg_total n1018 n1017

theorem c101140 (m : Model) : ¬ m.v 231 ≤ m.v 303 → False := by
  intro n1000
  have n999 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c101019 m tmp)
  exact neg_total n1000 n999

theorem c101141 (m : Model) : ¬ m.v 231 ≤ m.v 311 → False := by
  intro n1014
  have n1013 : ¬ m.v 311 ≤ m.v 231 := (fun tmp => c101028 m tmp)
  exact neg_total n1014 n1013

theorem c101142 (m : Model) : ¬ m.v 238 ≤ m.v 239 → False := by
  intro n1037
  have n1036 : ¬ m.v 239 ≤ m.v 238 := (fun tmp => c101041 m tmp)
  exact neg_total n1037 n1036

theorem c101143 (m : Model) : ¬ m.v 238 ≤ m.v 247 → False := by
  intro n1035
  have n1034 : ¬ m.v 247 ≤ m.v 238 := (fun tmp => c101040 m tmp)
  exact neg_total n1035 n1034

theorem c101144 (m : Model) : ¬ m.v 238 ≤ m.v 375 → False := by
  intro n1031
  have n1030 : ¬ m.v 375 ≤ m.v 238 := (fun tmp => c101038 m tmp)
  exact neg_total n1031 n1030

theorem c101145 (m : Model) : ¬ m.v 239 ≤ m.v 247 → False := by
  intro n1033
  have n1032 : ¬ m.v 247 ≤ m.v 239 := (fun tmp => c101039 m tmp)
  exact neg_total n1033 n1032

theorem c101146 (m : Model) : ¬ m.v 239 ≤ m.v 303 → False := by
  intro n998
  have n997 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c101018 m tmp)
  exact neg_total n998 n997

theorem c101147 (m : Model) : ¬ m.v 239 ≤ m.v 375 → False := by
  intro n1029
  have n1028 : ¬ m.v 375 ≤ m.v 239 := (fun tmp => c101037 m tmp)
  exact neg_total n1029 n1028

theorem c101148 (m : Model) : ¬ m.v 247 ≤ m.v 311 → False := by
  intro n1012
  have n1011 : ¬ m.v 311 ≤ m.v 247 := (fun tmp => c101027 m tmp)
  exact neg_total n1012 n1011

theorem c101149 (m : Model) : ¬ m.v 247 ≤ m.v 375 → False := by
  intro n1027
  have n1026 : ¬ m.v 375 ≤ m.v 247 := (fun tmp => c101036 m tmp)
  exact neg_total n1027 n1026

theorem c101150 (m : Model) : ¬ m.v 302 ≤ m.v 303 → False := by
  intro n1051
  have n1050 : ¬ m.v 303 ≤ m.v 302 := (fun tmp => c101049 m tmp)
  exact neg_total n1051 n1050

theorem c101153 (m : Model) : ¬ m.v 303 ≤ m.v 311 → False := by
  intro n1047
  have n1046 : ¬ m.v 311 ≤ m.v 303 := (fun tmp => c101047 m tmp)
  exact neg_total n1047 n1046

theorem c101154 (m : Model) : ¬ m.v 303 ≤ m.v 375 → False := by
  intro n1043
  have n1042 : ¬ m.v 375 ≤ m.v 303 := (fun tmp => c101045 m tmp)
  exact neg_total n1043 n1042

theorem c101155 (m : Model) : ¬ m.v 311 ≤ m.v 375 → False := by
  intro n1041
  have n1040 : ¬ m.v 375 ≤ m.v 311 := (fun tmp => c101044 m tmp)
  exact neg_total n1041 n1040

theorem c101192 (m : Model) : m.v 10 ≤ m.v 28 → False := by
  intro p2348
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  have n17 : ¬ m.v 10 ≤ m.v 11 := (fun tmp => c101057 m tmp)
  exact neg_trans p2348 p92 n17

theorem c101193 (m : Model) : m.v 10 = m.v 28 → False := by
  intro p2347
  have n2348 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c101192 m tmp)
  exact neg_eq_left p2347 n2348

theorem c101194 (m : Model) : ¬ m.v 28 ≤ m.v 10 → False := by
  intro n2349
  have n2348 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c101192 m tmp)
  exact neg_total n2348 n2349

theorem c101211 (m : Model) : m.v 10 ≤ m.v 31 → m.v 31 ≤ m.v 28 → False := by
  intro p2459 p436
  have n2348 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c101192 m tmp)
  exact neg_trans p2459 p436 n2348

theorem c101229 (m : Model) : m.v 10 ≤ m.v 39 → m.v 39 ≤ m.v 28 → False := by
  intro p2570 p434
  have n2348 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c101192 m tmp)
  exact neg_trans p2570 p434 n2348

theorem c101264 (m : Model) : m.v 10 ≤ m.v 92 → False := by
  intro p1608
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  have n17 : ¬ m.v 10 ≤ m.v 11 := (fun tmp => c101057 m tmp)
  exact neg_trans p1608 p88 n17

theorem c101265 (m : Model) : m.v 10 = m.v 92 → False := by
  intro p1607
  have n1608 : ¬ m.v 10 ≤ m.v 92 := (fun tmp => c101264 m tmp)
  exact neg_eq_left p1607 n1608

theorem c101266 (m : Model) : ¬ m.v 92 ≤ m.v 10 → False := by
  intro n1609
  have n1608 : ¬ m.v 10 ≤ m.v 92 := (fun tmp => c101264 m tmp)
  exact neg_total n1608 n1609

theorem c101326 (m : Model) : m.v 10 ≤ m.v 156 → False := by
  intro p1238
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  have n15 : ¬ m.v 10 ≤ m.v 19 := (fun tmp => c101056 m tmp)
  exact neg_trans p1238 p244 n15

theorem c101327 (m : Model) : m.v 10 = m.v 156 → False := by
  intro p1237
  have n1238 : ¬ m.v 10 ≤ m.v 156 := (fun tmp => c101326 m tmp)
  exact neg_eq_left p1237 n1238

theorem c101328 (m : Model) : ¬ m.v 156 ≤ m.v 10 → False := by
  intro n1239
  have n1238 : ¬ m.v 10 ≤ m.v 156 := (fun tmp => c101326 m tmp)
  exact neg_total n1238 n1239

theorem c101344 (m : Model) : m.v 10 ≤ m.v 158 → m.v 158 ≤ m.v 156 → False := by
  intro p1312 p863
  have n1238 : ¬ m.v 10 ≤ m.v 156 := (fun tmp => c101326 m tmp)
  exact neg_trans p1312 p863 n1238

theorem c101364 (m : Model) : m.v 10 ≤ m.v 166 → m.v 166 ≤ m.v 28 → False := by
  intro p1423 p1697
  have n2348 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c101192 m tmp)
  exact neg_trans p1423 p1697 n2348

theorem c101399 (m : Model) : m.v 10 ≤ m.v 30 → ¬ m.v 11 ≤ m.v 30 → False := by
  intro p2422 n125
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p16 p2422 n125

theorem c101400 (m : Model) : m.v 10 ≤ m.v 31 → ¬ m.v 11 ≤ m.v 31 → False := by
  intro p2459 n141
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p16 p2459 n141

theorem c101410 (m : Model) : m.v 10 ≤ m.v 93 → ¬ m.v 11 ≤ m.v 93 → False := by
  intro p1645 n105
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p16 p1645 n105

theorem c101411 (m : Model) : m.v 10 ≤ m.v 94 → ¬ m.v 11 ≤ m.v 94 → False := by
  intro p1682 n121
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p16 p1682 n121

theorem c101412 (m : Model) : m.v 10 ≤ m.v 95 → ¬ m.v 11 ≤ m.v 95 → False := by
  intro p1719 n137
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p16 p1719 n137

theorem c101437 (m : Model) : m.v 11 ≤ m.v 20 → False := by
  intro p2360
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  have n95 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c101073 m tmp)
  exact neg_trans p2360 p28 n95

theorem c101438 (m : Model) : m.v 11 = m.v 20 → False := by
  intro p2359
  have n2360 : ¬ m.v 11 ≤ m.v 20 := (fun tmp => c101437 m tmp)
  exact neg_eq_left p2359 n2360

theorem c101439 (m : Model) : ¬ m.v 20 ≤ m.v 11 → False := by
  intro n2361
  have n2360 : ¬ m.v 11 ≤ m.v 20 := (fun tmp => c101437 m tmp)
  exact neg_total n2360 n2361

theorem c101453 (m : Model) : m.v 11 ≤ m.v 23 → m.v 23 ≤ m.v 28 → False := by
  intro p2471 p3186
  have n93 : ¬ m.v 11 ≤ m.v 28 := (fun tmp => c101072 m tmp)
  exact neg_trans p2471 p3186 n93

theorem c101469 (m : Model) : m.v 11 ≤ m.v 31 → m.v 31 ≤ m.v 20 → False := by
  intro p141 p3175
  have n2360 : ¬ m.v 11 ≤ m.v 20 := (fun tmp => c101437 m tmp)
  exact neg_trans p141 p3175 n2360

theorem c101470 (m : Model) : m.v 11 ≤ m.v 31 → m.v 31 ≤ m.v 28 → False := by
  intro p141 p436
  have n93 : ¬ m.v 11 ≤ m.v 28 := (fun tmp => c101072 m tmp)
  exact neg_trans p141 p436 n93

theorem c101486 (m : Model) : m.v 11 ≤ m.v 39 → m.v 39 ≤ m.v 28 → False := by
  intro p2792 p434
  have n93 : ¬ m.v 11 ≤ m.v 28 := (fun tmp => c101072 m tmp)
  exact neg_trans p2792 p434 n93

theorem c101500 (m : Model) : m.v 11 ≤ m.v 84 → False := by
  intro p1620
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  have n95 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c101073 m tmp)
  exact neg_trans p1620 p24 n95

theorem c101501 (m : Model) : m.v 11 = m.v 84 → False := by
  intro p1619
  have n1620 : ¬ m.v 11 ≤ m.v 84 := (fun tmp => c101500 m tmp)
  exact neg_eq_left p1619 n1620

theorem c101502 (m : Model) : ¬ m.v 84 ≤ m.v 11 → False := by
  intro n1621
  have n1620 : ¬ m.v 11 ≤ m.v 84 := (fun tmp => c101500 m tmp)
  exact neg_total n1620 n1621

theorem c101570 (m : Model) : m.v 11 ≤ m.v 156 → False := by
  intro p1090
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  have n13 : ¬ m.v 11 ≤ m.v 19 := (fun tmp => c101055 m tmp)
  exact neg_trans p1090 p244 n13

theorem c101571 (m : Model) : m.v 11 = m.v 156 → False := by
  intro p1089
  have n1090 : ¬ m.v 11 ≤ m.v 156 := (fun tmp => c101570 m tmp)
  exact neg_eq_left p1089 n1090

theorem c101572 (m : Model) : ¬ m.v 156 ≤ m.v 11 → False := by
  intro n1091
  have n1090 : ¬ m.v 11 ≤ m.v 156 := (fun tmp => c101570 m tmp)
  exact neg_total n1090 n1091

theorem c101586 (m : Model) : m.v 11 ≤ m.v 158 → m.v 158 ≤ m.v 156 → False := by
  intro p1164 p863
  have n1090 : ¬ m.v 11 ≤ m.v 156 := (fun tmp => c101570 m tmp)
  exact neg_trans p1164 p863 n1090

theorem c101612 (m : Model) : m.v 11 ≤ m.v 230 → ¬ m.v 11 ≤ m.v 231 → False := by
  intro p1425 n1462
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1425 p1022 n1462

theorem c101617 (m : Model) : m.v 11 ≤ m.v 231 → m.v 231 ≤ m.v 28 → False := by
  intro p1462 p430
  have n93 : ¬ m.v 11 ≤ m.v 28 := (fun tmp => c101072 m tmp)
  exact neg_trans p1462 p430 n93

theorem c101643 (m : Model) : m.v 10 ≤ m.v 14 → ¬ m.v 12 ≤ m.v 14 → False := by
  intro p65 n174
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p65 n174

theorem c101644 (m : Model) : m.v 10 ≤ m.v 15 → ¬ m.v 12 ≤ m.v 15 → False := by
  intro p80 n190
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p80 n190

theorem c101652 (m : Model) : m.v 10 ≤ m.v 38 → ¬ m.v 12 ≤ m.v 38 → False := by
  intro p2533 n172
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p2533 n172

theorem c101653 (m : Model) : m.v 10 ≤ m.v 39 → ¬ m.v 12 ≤ m.v 39 → False := by
  intro p2570 n188
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p2570 n188

theorem c101663 (m : Model) : m.v 10 ≤ m.v 101 → ¬ m.v 12 ≤ m.v 101 → False := by
  intro p1756 n152
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p1756 n152

theorem c101664 (m : Model) : m.v 10 ≤ m.v 102 → ¬ m.v 12 ≤ m.v 102 → False := by
  intro p1793 n168
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p1793 n168

theorem c101665 (m : Model) : m.v 10 ≤ m.v 103 → ¬ m.v 12 ≤ m.v 103 → False := by
  intro p1830 n184
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p32 p1830 n184

theorem c101682 (m : Model) : m.v 11 ≤ m.v 38 → ¬ m.v 12 ≤ m.v 38 → False := by
  intro p2755 n172
  have p94 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101114 m tmp)
  exact neg_trans p94 p2755 n172

theorem c101692 (m : Model) : m.v 11 ≤ m.v 95 → ¬ m.v 12 ≤ m.v 95 → False := by
  intro p137 n2064
  have p94 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101114 m tmp)
  exact neg_trans p94 p137 n2064

theorem c101693 (m : Model) : m.v 11 ≤ m.v 101 → ¬ m.v 12 ≤ m.v 101 → False := by
  intro p1978 n152
  have p94 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101114 m tmp)
  exact neg_trans p94 p1978 n152

theorem c101743 (m : Model) : m.v 12 ≤ m.v 39 → m.v 39 ≤ m.v 28 → False := by
  intro p188 p434
  have n91 : ¬ m.v 12 ≤ m.v 28 := (fun tmp => c101071 m tmp)
  exact neg_trans p188 p434 n91

theorem c101794 (m : Model) : m.v 12 ≤ m.v 156 → False := by
  intro p1053
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  have n29 : ¬ m.v 12 ≤ m.v 20 := (fun tmp => c101063 m tmp)
  exact neg_trans p1053 p242 n29

theorem c101795 (m : Model) : m.v 12 = m.v 156 → False := by
  intro p1052
  have n1053 : ¬ m.v 12 ≤ m.v 156 := (fun tmp => c101794 m tmp)
  exact neg_eq_left p1052 n1053

theorem c101796 (m : Model) : ¬ m.v 156 ≤ m.v 12 → False := by
  intro n1054
  have n1053 : ¬ m.v 12 ≤ m.v 156 := (fun tmp => c101794 m tmp)
  exact neg_total n1053 n1054

theorem c101817 (m : Model) : m.v 12 ≤ m.v 229 → ¬ m.v 12 ≤ m.v 231 → False := by
  intro p1277 n1351
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1277 p1008 n1351

theorem c101824 (m : Model) : m.v 12 ≤ m.v 230 → ¬ m.v 12 ≤ m.v 231 → False := by
  intro p1314 n1351
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1314 p1022 n1351

theorem c101827 (m : Model) : m.v 12 ≤ m.v 231 → m.v 231 ≤ m.v 28 → False := by
  intro p1351 p430
  have n91 : ¬ m.v 12 ≤ m.v 28 := (fun tmp => c101071 m tmp)
  exact neg_trans p1351 p430 n91

theorem c101851 (m : Model) : m.v 13 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 10 → False := by
  intro p110 n48
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p110 p16 n48

theorem c101859 (m : Model) : m.v 13 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 19 → False := by
  intro p2520 n2409
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p2520 p250 n2409

theorem c101863 (m : Model) : m.v 13 ≤ m.v 28 → ¬ m.v 13 ≤ m.v 19 → False := by
  intro p2742 n2409
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p2742 p248 n2409

theorem c101864 (m : Model) : m.v 13 ≤ m.v 28 → ¬ m.v 13 ≤ m.v 20 → False := by
  intro p2742 n2520
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p2742 p246 n2520

theorem c101867 (m : Model) : m.v 13 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 19 → False := by
  intro p1669 n2409
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p1669 p6 n2409

theorem c101871 (m : Model) : m.v 13 ≤ m.v 84 → ¬ m.v 13 ≤ m.v 20 → False := by
  intro p1780 n2520
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p1780 p22 n2520

theorem c101875 (m : Model) : m.v 13 ≤ m.v 92 → ¬ m.v 13 ≤ m.v 28 → False := by
  intro p2002 n2742
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p2002 p84 n2742

theorem c101886 (m : Model) : m.v 14 ≤ m.v 12 → ¬ m.v 14 ≤ m.v 10 → False := by
  intro p173 n64
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p173 p32 n64

theorem c101887 (m : Model) : m.v 14 ≤ m.v 12 → ¬ m.v 14 ≤ m.v 11 → False := by
  intro p173 n126
  have p94 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101114 m tmp)
  exact neg_trans p173 p94 n126

theorem c101901 (m : Model) : m.v 14 ≤ m.v 83 → ¬ m.v 14 ≤ m.v 19 → False := by
  intro p1706 n2446
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p1706 p6 n2446

theorem c101909 (m : Model) : m.v 14 ≤ m.v 92 → ¬ m.v 14 ≤ m.v 28 → False := by
  intro p2039 n2779
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p2039 p84 n2779

theorem c101919 (m : Model) : m.v 15 ≤ m.v 11 → ¬ m.v 15 ≤ m.v 10 → False := by
  intro p142 n79
  have p16 : m.v 11 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101108 m tmp)
  exact neg_trans p142 p16 n79

theorem c101920 (m : Model) : m.v 15 ≤ m.v 12 → ¬ m.v 15 ≤ m.v 10 → False := by
  intro p189 n79
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p189 p32 n79

theorem c101921 (m : Model) : m.v 15 ≤ m.v 12 → ¬ m.v 15 ≤ m.v 11 → False := by
  intro p189 n142
  have p94 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101114 m tmp)
  exact neg_trans p189 p94 n142

theorem c101922 (m : Model) : m.v 15 ≤ m.v 19 → ¬ m.v 15 ≤ m.v 10 → False := by
  intro p2483 n79
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p2483 p14 n79

theorem c101943 (m : Model) : m.v 15 ≤ m.v 92 → ¬ m.v 15 ≤ m.v 28 → False := by
  intro p2076 n2816
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p2076 p84 n2816

theorem c101958 (m : Model) : m.v 10 ≤ m.v 15 → ¬ m.v 19 ≤ m.v 15 → False := by
  intro p80 n2484
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p80 n2484

theorem c101959 (m : Model) : m.v 10 ≤ m.v 21 → ¬ m.v 19 ≤ m.v 21 → False := by
  intro p47 n266
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p47 n266

theorem c101962 (m : Model) : m.v 10 ≤ m.v 29 → ¬ m.v 19 ≤ m.v 29 → False := by
  intro p2385 n264
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p2385 n264

theorem c101963 (m : Model) : m.v 10 ≤ m.v 30 → ¬ m.v 19 ≤ m.v 30 → False := by
  intro p2422 n279
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p2422 n279

theorem c101964 (m : Model) : m.v 10 ≤ m.v 31 → ¬ m.v 19 ≤ m.v 31 → False := by
  intro p2459 n294
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p2459 n294

theorem c101977 (m : Model) : m.v 10 ≤ m.v 157 → ¬ m.v 19 ≤ m.v 157 → False := by
  intro p1275 n260
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p1275 n260

theorem c101978 (m : Model) : m.v 10 ≤ m.v 158 → ¬ m.v 19 ≤ m.v 158 → False := by
  intro p1312 n275
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p1312 n275

theorem c101979 (m : Model) : m.v 10 ≤ m.v 159 → ¬ m.v 19 ≤ m.v 159 → False := by
  intro p1349 n290
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p14 p1349 n290

theorem c101988 (m : Model) : m.v 11 ≤ m.v 15 → ¬ m.v 19 ≤ m.v 15 → False := by
  intro p143 n2484
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p143 n2484

theorem c101989 (m : Model) : m.v 11 ≤ m.v 21 → ¬ m.v 19 ≤ m.v 21 → False := by
  intro p2397 n266
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p2397 n266

theorem c101990 (m : Model) : m.v 11 ≤ m.v 22 → ¬ m.v 19 ≤ m.v 22 → False := by
  intro p2434 n281
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p2434 n281

theorem c101991 (m : Model) : m.v 11 ≤ m.v 23 → ¬ m.v 19 ≤ m.v 23 → False := by
  intro p2471 n296
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p2471 n296

theorem c102006 (m : Model) : m.v 11 ≤ m.v 95 → ¬ m.v 19 ≤ m.v 95 → False := by
  intro p137 n1213
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p137 n1213

theorem c102007 (m : Model) : m.v 11 ≤ m.v 157 → ¬ m.v 19 ≤ m.v 157 → False := by
  intro p1127 n260
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p1127 n260

theorem c102008 (m : Model) : m.v 11 ≤ m.v 158 → ¬ m.v 19 ≤ m.v 158 → False := by
  intro p1164 n275
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p1164 n275

theorem c102009 (m : Model) : m.v 11 ≤ m.v 159 → ¬ m.v 19 ≤ m.v 159 → False := by
  intro p1201 n290
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p12 p1201 n290

theorem c102017 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 20 → False := by
  intro p2410 p2520
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_trans p2410 p2520 n251

theorem c102018 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 28 → False := by
  intro p2410 p2742
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p2410 p2742 n249

theorem c102019 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 83 → False := by
  intro p2410 p1669
  have n7 : ¬ m.v 19 ≤ m.v 83 := (fun tmp => c101052 m tmp)
  exact neg_trans p2410 p1669 n7

theorem c102020 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 20 → False := by
  intro p2447 p2557
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_trans p2447 p2557 n251

theorem c102021 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 28 → False := by
  intro p2447 p2779
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p2447 p2779 n249

theorem c102022 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 83 → False := by
  intro p2447 p1706
  have n7 : ¬ m.v 19 ≤ m.v 83 := (fun tmp => c101052 m tmp)
  exact neg_trans p2447 p1706 n7

theorem c102023 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 20 → False := by
  intro p2484 p2594
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_trans p2484 p2594 n251

theorem c102035 (m : Model) : m.v 19 ≤ m.v 23 → m.v 23 ≤ m.v 28 → False := by
  intro p296 p3186
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p296 p3186 n249

theorem c102057 (m : Model) : m.v 19 ≤ m.v 39 → m.v 39 ≤ m.v 28 → False := by
  intro p3162 p434
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p3162 p434 n249

theorem c102062 (m : Model) : m.v 19 ≤ m.v 47 → m.v 47 ≤ m.v 28 → False := by
  intro p3236 p3496
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p3236 p3496 n249

theorem c102064 (m : Model) : m.v 19 ≤ m.v 55 → m.v 55 ≤ m.v 28 → False := by
  intro p3273 p3533
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p3273 p3533 n249

theorem c102066 (m : Model) : m.v 19 ≤ m.v 84 → False := by
  intro p1250
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_trans p1250 p22 n251

theorem c102067 (m : Model) : m.v 19 = m.v 84 → False := by
  intro p1249
  have n1250 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c102066 m tmp)
  exact neg_eq_left p1249 n1250

theorem c102068 (m : Model) : ¬ m.v 84 ≤ m.v 19 → False := by
  intro n1251
  have n1250 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c102066 m tmp)
  exact neg_total n1250 n1251

theorem c102083 (m : Model) : m.v 19 ≤ m.v 92 → False := by
  intro p1102
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p1102 p84 n249

theorem c102084 (m : Model) : m.v 19 = m.v 92 → False := by
  intro p1101
  have n1102 : ¬ m.v 19 ≤ m.v 92 := (fun tmp => c102083 m tmp)
  exact neg_eq_left p1101 n1102

theorem c102085 (m : Model) : ¬ m.v 92 ≤ m.v 19 → False := by
  intro n1103
  have n1102 : ¬ m.v 19 ≤ m.v 92 := (fun tmp => c102083 m tmp)
  exact neg_total n1102 n1103

theorem c102101 (m : Model) : m.v 19 ≤ m.v 157 → m.v 157 ≤ m.v 20 → False := by
  intro p260 p1993
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_trans p260 p1993 n251

theorem c102102 (m : Model) : m.v 19 ≤ m.v 157 → m.v 157 ≤ m.v 28 → False := by
  intro p260 p1771
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p260 p1771 n249

theorem c102107 (m : Model) : m.v 19 ≤ m.v 158 → m.v 158 ≤ m.v 20 → False := by
  intro p275 p2030
  have n251 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c101081 m tmp)
  exact neg_trans p275 p2030 n251

theorem c102155 (m : Model) : m.v 19 ≤ m.v 229 → ¬ m.v 19 ≤ m.v 231 → False := by
  intro p1758 n1832
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1758 p1008 n1832

theorem c102163 (m : Model) : m.v 19 ≤ m.v 230 → ¬ m.v 19 ≤ m.v 231 → False := by
  intro p1795 n1832
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1795 p1022 n1832

theorem c102166 (m : Model) : m.v 19 ≤ m.v 231 → m.v 231 ≤ m.v 28 → False := by
  intro p1832 p430
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p1832 p430 n249

theorem c102171 (m : Model) : m.v 19 ≤ m.v 231 → ¬ m.v 19 ≤ m.v 239 → False := by
  intro p1832 n1906
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1832 p1004 n1906

theorem c102179 (m : Model) : m.v 19 ≤ m.v 239 → m.v 239 ≤ m.v 28 → False := by
  intro p1906 p2242
  have n249 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c101080 m tmp)
  exact neg_trans p1906 p2242 n249

theorem c102186 (m : Model) : m.v 19 ≤ m.v 247 → m.v 247 ≤ m.v 92 → False := by
  intro p1943 p3019
  have n1102 : ¬ m.v 19 ≤ m.v 92 := (fun tmp => c102083 m tmp)
  exact neg_trans p1943 p3019 n1102

theorem c102191 (m : Model) : m.v 10 ≤ m.v 21 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p47 n312
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p47 n312

theorem c102192 (m : Model) : m.v 10 ≤ m.v 22 → ¬ m.v 20 ≤ m.v 22 → False := by
  intro p63 n328
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p63 n328

theorem c102193 (m : Model) : m.v 10 ≤ m.v 23 → ¬ m.v 20 ≤ m.v 23 → False := by
  intro p78 n344
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p78 n344

theorem c102197 (m : Model) : m.v 10 ≤ m.v 37 → ¬ m.v 20 ≤ m.v 37 → False := by
  intro p2496 n310
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p2496 n310

theorem c102198 (m : Model) : m.v 10 ≤ m.v 38 → ¬ m.v 20 ≤ m.v 38 → False := by
  intro p2533 n326
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p2533 n326

theorem c102199 (m : Model) : m.v 10 ≤ m.v 39 → ¬ m.v 20 ≤ m.v 39 → False := by
  intro p2570 n342
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p2570 n342

theorem c102212 (m : Model) : m.v 10 ≤ m.v 165 → ¬ m.v 20 ≤ m.v 165 → False := by
  intro p1386 n306
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p1386 n306

theorem c102213 (m : Model) : m.v 10 ≤ m.v 166 → ¬ m.v 20 ≤ m.v 166 → False := by
  intro p1423 n322
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p1423 n322

theorem c102214 (m : Model) : m.v 10 ≤ m.v 167 → ¬ m.v 20 ≤ m.v 167 → False := by
  intro p1460 n338
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p30 p1460 n338

theorem c102221 (m : Model) : m.v 11 ≤ m.v 21 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p2397 n312
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p2397 n312

theorem c102222 (m : Model) : m.v 11 ≤ m.v 22 → ¬ m.v 20 ≤ m.v 22 → False := by
  intro p2434 n328
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p2434 n328

theorem c102223 (m : Model) : m.v 11 ≤ m.v 23 → ¬ m.v 20 ≤ m.v 23 → False := by
  intro p2471 n344
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p2471 n344

theorem c102226 (m : Model) : m.v 11 ≤ m.v 31 → ¬ m.v 20 ≤ m.v 31 → False := by
  intro p141 n3174
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p141 n3174

theorem c102227 (m : Model) : m.v 11 ≤ m.v 37 → ¬ m.v 20 ≤ m.v 37 → False := by
  intro p2718 n310
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p2718 n310

theorem c102228 (m : Model) : m.v 11 ≤ m.v 38 → ¬ m.v 20 ≤ m.v 38 → False := by
  intro p2755 n326
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p2755 n326

theorem c102243 (m : Model) : m.v 11 ≤ m.v 230 → ¬ m.v 20 ≤ m.v 230 → False := by
  intro p1425 n1684
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p2361 p1425 n1684

theorem c102248 (m : Model) : m.v 12 ≤ m.v 21 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p2508 n312
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p2508 n312

theorem c102249 (m : Model) : m.v 12 ≤ m.v 22 → ¬ m.v 20 ≤ m.v 22 → False := by
  intro p2545 n328
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p2545 n328

theorem c102250 (m : Model) : m.v 12 ≤ m.v 23 → ¬ m.v 20 ≤ m.v 23 → False := by
  intro p2582 n344
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p2582 n344

theorem c102254 (m : Model) : m.v 12 ≤ m.v 37 → ¬ m.v 20 ≤ m.v 37 → False := by
  intro p156 n310
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p156 n310

theorem c102267 (m : Model) : m.v 12 ≤ m.v 165 → ¬ m.v 20 ≤ m.v 165 → False := by
  intro p1129 n306
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p1129 n306

theorem c102268 (m : Model) : m.v 12 ≤ m.v 166 → ¬ m.v 20 ≤ m.v 166 → False := by
  intro p1166 n322
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p1166 n322

theorem c102269 (m : Model) : m.v 12 ≤ m.v 167 → ¬ m.v 20 ≤ m.v 167 → False := by
  intro p1203 n338
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p1203 n338

theorem c102271 (m : Model) : m.v 12 ≤ m.v 230 → ¬ m.v 20 ≤ m.v 230 → False := by
  intro p1314 n1684
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p28 p1314 n1684

theorem c102276 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 28 → False := by
  intro p2521 p2742
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p2521 p2742 n247

theorem c102278 (m : Model) : m.v 20 ≤ m.v 14 → m.v 14 ≤ m.v 28 → False := by
  intro p2558 p2779
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p2558 p2779 n247

theorem c102280 (m : Model) : m.v 20 ≤ m.v 15 → m.v 15 ≤ m.v 28 → False := by
  intro p2595 p2816
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p2595 p2816 n247

theorem c102282 (m : Model) : m.v 19 ≤ m.v 13 → ¬ m.v 20 ≤ m.v 13 → False := by
  intro p2410 n2521
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p2410 n2521

theorem c102283 (m : Model) : m.v 19 ≤ m.v 14 → ¬ m.v 20 ≤ m.v 14 → False := by
  intro p2447 n2558
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p2447 n2558

theorem c102284 (m : Model) : m.v 19 ≤ m.v 15 → ¬ m.v 20 ≤ m.v 15 → False := by
  intro p2484 n2595
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p2484 n2595

theorem c102285 (m : Model) : m.v 19 ≤ m.v 21 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p266 n312
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p266 n312

theorem c102286 (m : Model) : m.v 19 ≤ m.v 22 → ¬ m.v 20 ≤ m.v 22 → False := by
  intro p281 n328
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p281 n328

theorem c102288 (m : Model) : m.v 19 ≤ m.v 29 → ¬ m.v 20 ≤ m.v 29 → False := by
  intro p264 n3100
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p264 n3100

theorem c102291 (m : Model) : m.v 19 ≤ m.v 37 → ¬ m.v 20 ≤ m.v 37 → False := by
  intro p3088 n310
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p3088 n310

theorem c102292 (m : Model) : m.v 19 ≤ m.v 38 → ¬ m.v 20 ≤ m.v 38 → False := by
  intro p3125 n326
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p3125 n326

theorem c102293 (m : Model) : m.v 19 ≤ m.v 39 → ¬ m.v 20 ≤ m.v 39 → False := by
  intro p3162 n342
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p3162 n342

theorem c102303 (m : Model) : m.v 19 ≤ m.v 165 → ¬ m.v 20 ≤ m.v 165 → False := by
  intro p1980 n306
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p1980 n306

theorem c102304 (m : Model) : m.v 19 ≤ m.v 166 → ¬ m.v 20 ≤ m.v 166 → False := by
  intro p2017 n322
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p2017 n322

theorem c102305 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 20 ≤ m.v 167 → False := by
  intro p2054 n338
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p250 p2054 n338

theorem c102318 (m : Model) : m.v 20 ≤ m.v 23 → m.v 23 ≤ m.v 28 → False := by
  intro p344 p3186
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p344 p3186 n247

theorem c102325 (m : Model) : m.v 20 ≤ m.v 31 → m.v 31 ≤ m.v 28 → False := by
  intro p3174 p436
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p3174 p436 n247

theorem c102333 (m : Model) : m.v 20 ≤ m.v 39 → m.v 39 ≤ m.v 28 → False := by
  intro p342 p434
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p342 p434 n247

theorem c102337 (m : Model) : m.v 20 ≤ m.v 47 → m.v 47 ≤ m.v 28 → False := by
  intro p3347 p3496
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p3347 p3496 n247

theorem c102348 (m : Model) : m.v 20 ≤ m.v 92 → False := by
  intro p1065
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p1065 p84 n247

theorem c102349 (m : Model) : m.v 20 = m.v 92 → False := by
  intro p1064
  have n1065 : ¬ m.v 20 ≤ m.v 92 := (fun tmp => c102348 m tmp)
  exact neg_eq_left p1064 n1065

theorem c102350 (m : Model) : ¬ m.v 92 ≤ m.v 20 → False := by
  intro n1066
  have n1065 : ¬ m.v 20 ≤ m.v 92 := (fun tmp => c102348 m tmp)
  exact neg_total n1065 n1066

theorem c102403 (m : Model) : m.v 20 ≤ m.v 230 → ¬ m.v 20 ≤ m.v 231 → False := by
  intro p1684 n1721
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1684 p1022 n1721

theorem c102405 (m : Model) : m.v 20 ≤ m.v 231 → m.v 231 ≤ m.v 28 → False := by
  intro p1721 p430
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p1721 p430 n247

theorem c102409 (m : Model) : m.v 20 ≤ m.v 231 → ¬ m.v 20 ≤ m.v 303 → False := by
  intro p1721 n1908
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1721 p1000 n1908

theorem c102417 (m : Model) : m.v 20 ≤ m.v 303 → m.v 303 ≤ m.v 28 → False := by
  intro p1908 p2131
  have n247 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c101079 m tmp)
  exact neg_trans p1908 p2131 n247

theorem c102429 (m : Model) : m.v 21 ≤ m.v 19 → ¬ m.v 21 ≤ m.v 10 → False := by
  intro p265 n46
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p265 p14 n46

theorem c102430 (m : Model) : m.v 21 ≤ m.v 19 → ¬ m.v 21 ≤ m.v 11 → False := by
  intro p265 n2398
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p265 p12 n2398

theorem c102432 (m : Model) : m.v 21 ≤ m.v 20 → ¬ m.v 21 ≤ m.v 11 → False := by
  intro p311 n2398
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p311 p2361 n2398

theorem c102433 (m : Model) : m.v 21 ≤ m.v 20 → ¬ m.v 21 ≤ m.v 12 → False := by
  intro p311 n2509
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p311 p28 n2509

theorem c102438 (m : Model) : m.v 21 ≤ m.v 28 → ¬ m.v 21 ≤ m.v 19 → False := by
  intro p3112 n265
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p3112 p248 n265

theorem c102451 (m : Model) : m.v 21 ≤ m.v 156 → ¬ m.v 21 ≤ m.v 19 → False := by
  intro p2005 n265
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p2005 p244 n265

theorem c102466 (m : Model) : m.v 22 ≤ m.v 19 → ¬ m.v 22 ≤ m.v 10 → False := by
  intro p280 n62
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p280 p14 n62

theorem c102468 (m : Model) : m.v 22 ≤ m.v 20 → ¬ m.v 22 ≤ m.v 10 → False := by
  intro p327 n62
  have p30 : m.v 20 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101111 m tmp)
  exact neg_trans p327 p30 n62

theorem c102469 (m : Model) : m.v 22 ≤ m.v 20 → ¬ m.v 22 ≤ m.v 11 → False := by
  intro p327 n2435
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p327 p2361 n2435

theorem c102470 (m : Model) : m.v 22 ≤ m.v 20 → ¬ m.v 22 ≤ m.v 12 → False := by
  intro p327 n2546
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p327 p28 n2546

theorem c102471 (m : Model) : m.v 22 ≤ m.v 20 → ¬ m.v 22 ≤ m.v 19 → False := by
  intro p327 n280
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p327 p250 n280

theorem c102475 (m : Model) : m.v 22 ≤ m.v 28 → ¬ m.v 22 ≤ m.v 19 → False := by
  intro p3149 n280
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p3149 p248 n280

theorem c102485 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 22 ≤ m.v 10 → False := by
  intro p2042 n62
  have p1239 : m.v 156 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101328 m tmp)
  exact neg_trans p2042 p1239 n62

theorem c102486 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 22 ≤ m.v 11 → False := by
  intro p2042 n2435
  have p1091 : m.v 156 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101572 m tmp)
  exact neg_trans p2042 p1091 n2435

theorem c102487 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 22 ≤ m.v 12 → False := by
  intro p2042 n2546
  have p1054 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101796 m tmp)
  exact neg_trans p2042 p1054 n2546

theorem c102488 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 22 ≤ m.v 19 → False := by
  intro p2042 n280
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p2042 p244 n280

theorem c102489 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 22 ≤ m.v 20 → False := by
  intro p2042 n327
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p2042 p242 n327

theorem c102490 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 22 ≤ m.v 28 → False := by
  intro p2042 n3149
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p2042 p240 n3149

theorem c102504 (m : Model) : m.v 23 ≤ m.v 19 → ¬ m.v 23 ≤ m.v 11 → False := by
  intro p295 n2472
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p295 p12 n2472

theorem c102506 (m : Model) : m.v 23 ≤ m.v 20 → ¬ m.v 23 ≤ m.v 11 → False := by
  intro p343 n2472
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p343 p2361 n2472

theorem c102507 (m : Model) : m.v 23 ≤ m.v 20 → ¬ m.v 23 ≤ m.v 12 → False := by
  intro p343 n2583
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p343 p28 n2583

theorem c102508 (m : Model) : m.v 23 ≤ m.v 20 → ¬ m.v 23 ≤ m.v 19 → False := by
  intro p343 n295
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p343 p250 n295

theorem c102509 (m : Model) : m.v 23 ≤ m.v 28 → ¬ m.v 23 ≤ m.v 10 → False := by
  intro p3186 n77
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p3186 p2349 n77

theorem c102510 (m : Model) : m.v 23 ≤ m.v 28 → ¬ m.v 23 ≤ m.v 11 → False := by
  intro p3186 n2472
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p3186 p92 n2472

theorem c102512 (m : Model) : m.v 23 ≤ m.v 28 → ¬ m.v 23 ≤ m.v 19 → False := by
  intro p3186 n295
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p3186 p248 n295

theorem c102513 (m : Model) : m.v 23 ≤ m.v 28 → ¬ m.v 23 ≤ m.v 20 → False := by
  intro p3186 n343
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p3186 p246 n343

theorem c102525 (m : Model) : m.v 23 ≤ m.v 156 → ¬ m.v 23 ≤ m.v 19 → False := by
  intro p2079 n295
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p2079 p244 n295

theorem c102526 (m : Model) : m.v 23 ≤ m.v 156 → ¬ m.v 23 ≤ m.v 20 → False := by
  intro p2079 n343
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p2079 p242 n343

theorem c102527 (m : Model) : m.v 23 ≤ m.v 156 → ¬ m.v 23 ≤ m.v 28 → False := by
  intro p2079 n3186
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p2079 p240 n3186

theorem c102547 (m : Model) : m.v 10 ≤ m.v 30 → ¬ m.v 28 ≤ m.v 30 → False := by
  intro p2422 n422
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p2349 p2422 n422

theorem c102549 (m : Model) : m.v 10 ≤ m.v 37 → ¬ m.v 28 ≤ m.v 37 → False := by
  intro p2496 n405
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p2349 p2496 n405

theorem c102550 (m : Model) : m.v 10 ≤ m.v 38 → ¬ m.v 28 ≤ m.v 38 → False := by
  intro p2533 n420
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p2349 p2533 n420

theorem c102551 (m : Model) : m.v 10 ≤ m.v 39 → ¬ m.v 28 ≤ m.v 39 → False := by
  intro p2570 n435
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p2349 p2570 n435

theorem c102556 (m : Model) : m.v 10 ≤ m.v 94 → ¬ m.v 28 ≤ m.v 94 → False := by
  intro p1682 n1437
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p2349 p1682 n1437

theorem c102563 (m : Model) : m.v 10 ≤ m.v 159 → ¬ m.v 28 ≤ m.v 159 → False := by
  intro p1349 n1844
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p2349 p1349 n1844

theorem c102569 (m : Model) : m.v 11 ≤ m.v 15 → ¬ m.v 28 ≤ m.v 15 → False := by
  intro p143 n2817
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p143 n2817

theorem c102574 (m : Model) : m.v 11 ≤ m.v 30 → ¬ m.v 28 ≤ m.v 30 → False := by
  intro p125 n422
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p125 n422

theorem c102575 (m : Model) : m.v 11 ≤ m.v 31 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p141 n437
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p141 n437

theorem c102576 (m : Model) : m.v 11 ≤ m.v 37 → ¬ m.v 28 ≤ m.v 37 → False := by
  intro p2718 n405
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p2718 n405

theorem c102577 (m : Model) : m.v 11 ≤ m.v 38 → ¬ m.v 28 ≤ m.v 38 → False := by
  intro p2755 n420
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p2755 n420

theorem c102578 (m : Model) : m.v 11 ≤ m.v 39 → ¬ m.v 28 ≤ m.v 39 → False := by
  intro p2792 n435
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p2792 n435

theorem c102583 (m : Model) : m.v 11 ≤ m.v 94 → ¬ m.v 28 ≤ m.v 94 → False := by
  intro p121 n1437
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p121 n1437

theorem c102592 (m : Model) : m.v 11 ≤ m.v 230 → ¬ m.v 28 ≤ m.v 230 → False := by
  intro p1425 n416
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p1425 n416

theorem c102593 (m : Model) : m.v 11 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 231 → False := by
  intro p1462 n431
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p92 p1462 n431

theorem c102603 (m : Model) : m.v 12 ≤ m.v 29 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p2730 n407
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p2730 n407

theorem c102604 (m : Model) : m.v 12 ≤ m.v 30 → ¬ m.v 28 ≤ m.v 30 → False := by
  intro p2767 n422
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p2767 n422

theorem c102605 (m : Model) : m.v 12 ≤ m.v 31 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p2804 n437
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p2804 n437

theorem c102607 (m : Model) : m.v 12 ≤ m.v 38 → ¬ m.v 28 ≤ m.v 38 → False := by
  intro p172 n420
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p172 n420

theorem c102608 (m : Model) : m.v 12 ≤ m.v 39 → ¬ m.v 28 ≤ m.v 39 → False := by
  intro p188 n435
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p188 n435

theorem c102623 (m : Model) : m.v 12 ≤ m.v 230 → ¬ m.v 28 ≤ m.v 230 → False := by
  intro p1314 n416
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p1314 n416

theorem c102624 (m : Model) : m.v 12 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 231 → False := by
  intro p1351 n431
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p90 p1351 n431

theorem c102631 (m : Model) : m.v 19 ≤ m.v 13 → ¬ m.v 28 ≤ m.v 13 → False := by
  intro p2410 n2743
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p2410 n2743

theorem c102634 (m : Model) : m.v 19 ≤ m.v 21 → ¬ m.v 28 ≤ m.v 21 → False := by
  intro p266 n3113
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p266 n3113

theorem c102636 (m : Model) : m.v 19 ≤ m.v 23 → ¬ m.v 28 ≤ m.v 23 → False := by
  intro p296 n3187
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p296 n3187

theorem c102637 (m : Model) : m.v 19 ≤ m.v 29 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p264 n407
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p264 n407

theorem c102639 (m : Model) : m.v 19 ≤ m.v 31 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p294 n437
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p294 n437

theorem c102640 (m : Model) : m.v 19 ≤ m.v 37 → ¬ m.v 28 ≤ m.v 37 → False := by
  intro p3088 n405
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p3088 n405

theorem c102641 (m : Model) : m.v 19 ≤ m.v 38 → ¬ m.v 28 ≤ m.v 38 → False := by
  intro p3125 n420
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p3125 n420

theorem c102642 (m : Model) : m.v 19 ≤ m.v 39 → ¬ m.v 28 ≤ m.v 39 → False := by
  intro p3162 n435
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p3162 n435

theorem c102644 (m : Model) : m.v 19 ≤ m.v 47 → ¬ m.v 28 ≤ m.v 47 → False := by
  intro p3236 n3495
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p3236 n3495

theorem c102645 (m : Model) : m.v 19 ≤ m.v 55 → ¬ m.v 28 ≤ m.v 55 → False := by
  intro p3273 n3532
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p3273 n3532

theorem c102647 (m : Model) : m.v 19 ≤ m.v 94 → ¬ m.v 28 ≤ m.v 94 → False := by
  intro p1176 n1437
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p1176 n1437

theorem c102656 (m : Model) : m.v 19 ≤ m.v 230 → ¬ m.v 28 ≤ m.v 230 → False := by
  intro p1795 n416
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p1795 n416

theorem c102657 (m : Model) : m.v 19 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 231 → False := by
  intro p1832 n431
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p248 p1832 n431

theorem c102667 (m : Model) : m.v 20 ≤ m.v 29 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p3100 n407
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p3100 n407

theorem c102668 (m : Model) : m.v 20 ≤ m.v 30 → ¬ m.v 28 ≤ m.v 30 → False := by
  intro p3137 n422
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p3137 n422

theorem c102669 (m : Model) : m.v 20 ≤ m.v 31 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p3174 n437
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p3174 n437

theorem c102672 (m : Model) : m.v 20 ≤ m.v 39 → ¬ m.v 28 ≤ m.v 39 → False := by
  intro p342 n435
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p342 n435

theorem c102676 (m : Model) : m.v 20 ≤ m.v 83 → ¬ m.v 28 ≤ m.v 83 → False := by
  intro p1262 n1114
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p1262 n1114

theorem c102687 (m : Model) : m.v 20 ≤ m.v 230 → ¬ m.v 28 ≤ m.v 230 → False := by
  intro p1684 n416
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p1684 n416

theorem c102688 (m : Model) : m.v 20 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 231 → False := by
  intro p1721 n431
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p246 p1721 n431

theorem c102692 (m : Model) : m.v 28 ≤ m.v 21 → m.v 21 ≤ m.v 156 → False := by
  intro p3113 p2005
  have n241 : ¬ m.v 28 ≤ m.v 156 := (fun tmp => c101076 m tmp)
  exact neg_trans p3113 p2005 n241

theorem c102693 (m : Model) : m.v 28 ≤ m.v 22 → m.v 22 ≤ m.v 156 → False := by
  intro p3150 p2042
  have n241 : ¬ m.v 28 ≤ m.v 156 := (fun tmp => c101076 m tmp)
  exact neg_trans p3150 p2042 n241

theorem c102702 (m : Model) : m.v 28 ≤ m.v 37 → m.v 37 ≤ m.v 156 → False := by
  intro p405 p1672
  have n241 : ¬ m.v 28 ≤ m.v 156 := (fun tmp => c101076 m tmp)
  exact neg_trans p405 p1672 n241

theorem c102703 (m : Model) : m.v 28 ≤ m.v 38 → m.v 38 ≤ m.v 92 → False := by
  intro p420 p1339
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p420 p1339 n85

theorem c102705 (m : Model) : m.v 28 ≤ m.v 39 → m.v 39 ≤ m.v 92 → False := by
  intro p435 p1376
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p435 p1376 n85

theorem c102727 (m : Model) : m.v 28 ≤ m.v 159 → m.v 159 ≤ m.v 92 → False := by
  intro p1844 p2585
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p1844 p2585 n85

theorem c102731 (m : Model) : m.v 28 ≤ m.v 166 → m.v 166 ≤ m.v 92 → False := by
  intro p1696 p2437
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p1696 p2437 n85

theorem c102735 (m : Model) : m.v 28 ≤ m.v 229 → m.v 229 ≤ m.v 92 → False := by
  intro p401 p694
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p401 p694 n85

theorem c102739 (m : Model) : m.v 28 ≤ m.v 229 → ¬ m.v 28 ≤ m.v 303 → False := by
  intro p401 n2130
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p401 p1002 n2130

theorem c102745 (m : Model) : m.v 28 ≤ m.v 231 → m.v 231 ≤ m.v 92 → False := by
  intro p431 p724
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p431 p724 n85

theorem c102747 (m : Model) : m.v 28 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 239 → False := by
  intro p431 n2241
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p431 p1004 n2241

theorem c102748 (m : Model) : m.v 28 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 247 → False := by
  intro p431 n2278
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p431 p1018 n2278

theorem c102749 (m : Model) : m.v 28 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 303 → False := by
  intro p431 n2130
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p431 p1000 n2130

theorem c102750 (m : Model) : m.v 28 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 311 → False := by
  intro p431 n2167
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p431 p1014 n2167

theorem c102761 (m : Model) : m.v 28 ≤ m.v 247 → ¬ m.v 28 ≤ m.v 311 → False := by
  intro p2278 n2167
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p2278 p1012 n2167

theorem c102769 (m : Model) : m.v 28 ≤ m.v 311 → m.v 311 ≤ m.v 92 → False := by
  intro p2167 p2908
  have n85 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c101068 m tmp)
  exact neg_trans p2167 p2908 n85

theorem c102774 (m : Model) : m.v 29 ≤ m.v 19 → ¬ m.v 29 ≤ m.v 10 → False := by
  intro p263 n2386
  have p14 : m.v 19 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101110 m tmp)
  exact neg_trans p263 p14 n2386

theorem c102775 (m : Model) : m.v 29 ≤ m.v 19 → ¬ m.v 29 ≤ m.v 11 → False := by
  intro p263 n108
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p263 p12 n108

theorem c102779 (m : Model) : m.v 29 ≤ m.v 20 → ¬ m.v 29 ≤ m.v 19 → False := by
  intro p3101 n263
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p3101 p250 n263

theorem c102797 (m : Model) : m.v 29 ≤ m.v 156 → ¬ m.v 29 ≤ m.v 19 → False := by
  intro p1783 n263
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p1783 p244 n263

theorem c102801 (m : Model) : m.v 29 ≤ m.v 229 → ¬ m.v 29 ≤ m.v 239 → False := by
  intro p399 n463
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p399 p1006 n463

theorem c102802 (m : Model) : m.v 29 ≤ m.v 229 → ¬ m.v 29 ≤ m.v 303 → False := by
  intro p399 n2056
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p399 p1002 n2056

theorem c102805 (m : Model) : m.v 29 ≤ m.v 231 → ¬ m.v 29 ≤ m.v 239 → False := by
  intro p2253 n463
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p2253 p1004 n463

theorem c102826 (m : Model) : m.v 30 ≤ m.v 20 → ¬ m.v 30 ≤ m.v 19 → False := by
  intro p3138 n278
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p3138 p250 n278

theorem c102830 (m : Model) : m.v 30 ≤ m.v 28 → ¬ m.v 30 ≤ m.v 19 → False := by
  intro p421 n278
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p421 p248 n278

theorem c102831 (m : Model) : m.v 30 ≤ m.v 28 → ¬ m.v 30 ≤ m.v 20 → False := by
  intro p421 n3138
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p421 p246 n3138

theorem c102840 (m : Model) : m.v 30 ≤ m.v 92 → ¬ m.v 30 ≤ m.v 28 → False := by
  intro p1450 n421
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p1450 p84 n421

theorem c102844 (m : Model) : m.v 30 ≤ m.v 156 → ¬ m.v 30 ≤ m.v 19 → False := by
  intro p1820 n278
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p1820 p244 n278

theorem c102846 (m : Model) : m.v 30 ≤ m.v 156 → ¬ m.v 30 ≤ m.v 28 → False := by
  intro p1820 n421
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p1820 p240 n421

theorem c102873 (m : Model) : m.v 31 ≤ m.v 20 → ¬ m.v 31 ≤ m.v 19 → False := by
  intro p3175 n293
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p3175 p250 n293

theorem c102875 (m : Model) : m.v 31 ≤ m.v 28 → ¬ m.v 31 ≤ m.v 11 → False := by
  intro p436 n140
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p436 p92 n140

theorem c102877 (m : Model) : m.v 31 ≤ m.v 28 → ¬ m.v 31 ≤ m.v 19 → False := by
  intro p436 n293
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p436 p248 n293

theorem c102878 (m : Model) : m.v 31 ≤ m.v 28 → ¬ m.v 31 ≤ m.v 20 → False := by
  intro p436 n3175
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p436 p246 n3175

theorem c102887 (m : Model) : m.v 31 ≤ m.v 92 → ¬ m.v 31 ≤ m.v 28 → False := by
  intro p1487 n436
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p1487 p84 n436

theorem c102891 (m : Model) : m.v 31 ≤ m.v 156 → ¬ m.v 31 ≤ m.v 19 → False := by
  intro p1857 n293
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p1857 p244 n293

theorem c102893 (m : Model) : m.v 31 ≤ m.v 156 → ¬ m.v 31 ≤ m.v 28 → False := by
  intro p1857 n436
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p1857 p240 n436

theorem c102895 (m : Model) : m.v 31 ≤ m.v 229 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro p2266 n461
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p2266 p1006 n461

theorem c102901 (m : Model) : m.v 31 ≤ m.v 231 → ¬ m.v 31 ≤ m.v 247 → False := by
  intro p429 n477
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p429 p1018 n477

theorem c102902 (m : Model) : m.v 31 ≤ m.v 231 → ¬ m.v 31 ≤ m.v 303 → False := by
  intro p429 n1984
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p429 p1000 n1984

theorem c102904 (m : Model) : m.v 31 ≤ m.v 238 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro p2340 n461
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p2340 p1037 n461

theorem c102908 (m : Model) : m.v 31 ≤ m.v 239 → ¬ m.v 31 ≤ m.v 303 → False := by
  intro p461 n1984
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p461 p998 n1984

theorem c102921 (m : Model) : m.v 37 ≤ m.v 20 → ¬ m.v 37 ≤ m.v 11 → False := by
  intro p309 n2719
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p309 p2361 n2719

theorem c102922 (m : Model) : m.v 37 ≤ m.v 20 → ¬ m.v 37 ≤ m.v 12 → False := by
  intro p309 n155
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p309 p28 n155

theorem c102944 (m : Model) : m.v 37 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 20 → False := by
  intro p1672 n309
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p1672 p242 n309

theorem c102946 (m : Model) : m.v 37 ≤ m.v 229 → ¬ m.v 37 ≤ m.v 231 → False := by
  intro p397 n2142
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p397 p1008 n2142

theorem c102947 (m : Model) : m.v 37 ≤ m.v 229 → ¬ m.v 37 ≤ m.v 239 → False := by
  intro p397 n2068
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p397 p1006 n2068

theorem c102952 (m : Model) : m.v 37 ≤ m.v 231 → ¬ m.v 37 ≤ m.v 303 → False := by
  intro p2142 n509
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p2142 p1000 n509

theorem c102956 (m : Model) : m.v 37 ≤ m.v 239 → ¬ m.v 37 ≤ m.v 303 → False := by
  intro p2068 n509
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p2068 p998 n509

theorem c102965 (m : Model) : m.v 38 ≤ m.v 12 → ¬ m.v 38 ≤ m.v 10 → False := by
  intro p171 n2534
  have p32 : m.v 12 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101109 m tmp)
  exact neg_trans p171 p32 n2534

theorem c102970 (m : Model) : m.v 38 ≤ m.v 20 → ¬ m.v 38 ≤ m.v 11 → False := by
  intro p325 n2756
  have p2361 : m.v 20 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101439 m tmp)
  exact neg_trans p325 p2361 n2756

theorem c102971 (m : Model) : m.v 38 ≤ m.v 20 → ¬ m.v 38 ≤ m.v 12 → False := by
  intro p325 n171
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p325 p28 n171

theorem c102972 (m : Model) : m.v 38 ≤ m.v 20 → ¬ m.v 38 ≤ m.v 19 → False := by
  intro p325 n3126
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p325 p250 n3126

theorem c102988 (m : Model) : m.v 38 ≤ m.v 92 → ¬ m.v 38 ≤ m.v 28 → False := by
  intro p1339 n419
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p1339 p84 n419

theorem c102993 (m : Model) : m.v 38 ≤ m.v 156 → ¬ m.v 38 ≤ m.v 20 → False := by
  intro p1709 n325
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p1709 p242 n325

theorem c102994 (m : Model) : m.v 38 ≤ m.v 156 → ¬ m.v 38 ≤ m.v 28 → False := by
  intro p1709 n419
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p1709 p240 n419

theorem c103015 (m : Model) : m.v 39 ≤ m.v 12 → ¬ m.v 39 ≤ m.v 11 → False := by
  intro p187 n2793
  have p94 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101114 m tmp)
  exact neg_trans p187 p94 n2793

theorem c103023 (m : Model) : m.v 39 ≤ m.v 28 → ¬ m.v 39 ≤ m.v 11 → False := by
  intro p434 n2793
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p434 p92 n2793

theorem c103024 (m : Model) : m.v 39 ≤ m.v 28 → ¬ m.v 39 ≤ m.v 12 → False := by
  intro p434 n187
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p434 p90 n187

theorem c103025 (m : Model) : m.v 39 ≤ m.v 28 → ¬ m.v 39 ≤ m.v 19 → False := by
  intro p434 n3163
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p434 p248 n3163

theorem c103026 (m : Model) : m.v 39 ≤ m.v 28 → ¬ m.v 39 ≤ m.v 20 → False := by
  intro p434 n341
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p434 p246 n341

theorem c103037 (m : Model) : m.v 39 ≤ m.v 92 → ¬ m.v 39 ≤ m.v 28 → False := by
  intro p1376 n434
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p1376 p84 n434

theorem c103040 (m : Model) : m.v 39 ≤ m.v 156 → ¬ m.v 39 ≤ m.v 12 → False := by
  intro p1746 n187
  have p1054 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101796 m tmp)
  exact neg_trans p1746 p1054 n187

theorem c103042 (m : Model) : m.v 39 ≤ m.v 156 → ¬ m.v 39 ≤ m.v 20 → False := by
  intro p1746 n341
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p1746 p242 n341

theorem c103043 (m : Model) : m.v 39 ≤ m.v 156 → ¬ m.v 39 ≤ m.v 28 → False := by
  intro p1746 n434
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p1746 p240 n434

theorem c103046 (m : Model) : m.v 39 ≤ m.v 229 → ¬ m.v 39 ≤ m.v 303 → False := by
  intro p2155 n507
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p2155 p1002 n507

theorem c103050 (m : Model) : m.v 39 ≤ m.v 231 → ¬ m.v 39 ≤ m.v 239 → False := by
  intro p427 n1996
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p427 p1004 n1996

theorem c103051 (m : Model) : m.v 39 ≤ m.v 231 → ¬ m.v 39 ≤ m.v 247 → False := by
  intro p427 n2033
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p427 p1018 n2033

theorem c103055 (m : Model) : m.v 39 ≤ m.v 239 → ¬ m.v 39 ≤ m.v 303 → False := by
  intro p1996 n507
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p1996 p998 n507

theorem c103083 (m : Model) : m.v 46 ≤ m.v 238 → ¬ m.v 46 ≤ m.v 239 → False := by
  intro p443 n2181
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p443 p1037 n2181

theorem c103109 (m : Model) : m.v 47 ≤ m.v 28 → ¬ m.v 47 ≤ m.v 19 → False := by
  intro p3496 n3237
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p3496 p248 n3237

theorem c103110 (m : Model) : m.v 47 ≤ m.v 28 → ¬ m.v 47 ≤ m.v 20 → False := by
  intro p3496 n3348
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p3496 p246 n3348

theorem c103113 (m : Model) : m.v 47 ≤ m.v 229 → ¬ m.v 47 ≤ m.v 303 → False := by
  intro p2081 n505
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p2081 p1002 n505

theorem c103116 (m : Model) : m.v 47 ≤ m.v 231 → ¬ m.v 47 ≤ m.v 303 → False := by
  intro p2009 n505
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p2009 p1000 n505

theorem c103121 (m : Model) : m.v 47 ≤ m.v 239 → ¬ m.v 47 ≤ m.v 247 → False := by
  intro p459 n2107
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p459 p1033 n2107

theorem c103122 (m : Model) : m.v 47 ≤ m.v 239 → ¬ m.v 47 ≤ m.v 303 → False := by
  intro p459 n505
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p459 p998 n505

theorem c103129 (m : Model) : m.v 47 ≤ m.v 303 → ¬ m.v 47 ≤ m.v 311 → False := by
  intro p505 n2218
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p505 p1047 n2218

theorem c103130 (m : Model) : m.v 47 ≤ m.v 303 → ¬ m.v 47 ≤ m.v 375 → False := by
  intro p505 n538
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p505 p1043 n538

theorem c103177 (m : Model) : m.v 10 ≤ m.v 86 → ¬ m.v 83 ≤ m.v 86 → False := by
  intro p59 n588
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p10 p59 n588

theorem c103178 (m : Model) : m.v 10 ≤ m.v 87 → ¬ m.v 83 ≤ m.v 87 → False := by
  intro p74 n602
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p10 p74 n602

theorem c103180 (m : Model) : m.v 10 ≤ m.v 94 → ¬ m.v 83 ≤ m.v 94 → False := by
  intro p1682 n586
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p10 p1682 n586

theorem c103181 (m : Model) : m.v 10 ≤ m.v 95 → ¬ m.v 83 ≤ m.v 95 → False := by
  intro p1719 n600
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p10 p1719 n600

theorem c103189 (m : Model) : m.v 10 ≤ m.v 158 → ¬ m.v 83 ≤ m.v 158 → False := by
  intro p1312 n582
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p10 p1312 n582

theorem c103190 (m : Model) : m.v 10 ≤ m.v 159 → ¬ m.v 83 ≤ m.v 159 → False := by
  intro p1349 n596
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p10 p1349 n596

theorem c103207 (m : Model) : m.v 11 ≤ m.v 86 → ¬ m.v 83 ≤ m.v 86 → False := by
  intro p1694 n588
  have p8 : m.v 83 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101117 m tmp)
  exact neg_trans p8 p1694 n588

theorem c103208 (m : Model) : m.v 11 ≤ m.v 87 → ¬ m.v 83 ≤ m.v 87 → False := by
  intro p1731 n602
  have p8 : m.v 83 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101117 m tmp)
  exact neg_trans p8 p1731 n602

theorem c103219 (m : Model) : m.v 11 ≤ m.v 158 → ¬ m.v 83 ≤ m.v 158 → False := by
  intro p1164 n582
  have p8 : m.v 83 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101117 m tmp)
  exact neg_trans p8 p1164 n582

theorem c103220 (m : Model) : m.v 11 ≤ m.v 159 → ¬ m.v 83 ≤ m.v 159 → False := by
  intro p1201 n596
  have p8 : m.v 83 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101117 m tmp)
  exact neg_trans p8 p1201 n596

theorem c103227 (m : Model) : m.v 19 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := by
  intro p2373 n1633
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p2373 n1633

theorem c103228 (m : Model) : m.v 19 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := by
  intro p2410 n1670
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p2410 n1670

theorem c103230 (m : Model) : m.v 19 ≤ m.v 15 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p2484 n1744
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p2484 n1744

theorem c103238 (m : Model) : m.v 19 ≤ m.v 86 → ¬ m.v 83 ≤ m.v 86 → False := by
  intro p1324 n588
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p1324 n588

theorem c103239 (m : Model) : m.v 19 ≤ m.v 87 → ¬ m.v 83 ≤ m.v 87 → False := by
  intro p1361 n602
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p1361 n602

theorem c103241 (m : Model) : m.v 19 ≤ m.v 94 → ¬ m.v 83 ≤ m.v 94 → False := by
  intro p1176 n586
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p1176 n586

theorem c103242 (m : Model) : m.v 19 ≤ m.v 95 → ¬ m.v 83 ≤ m.v 95 → False := by
  intro p1213 n600
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p1213 n600

theorem c103251 (m : Model) : m.v 19 ≤ m.v 183 → ¬ m.v 83 ≤ m.v 183 → False := by
  intro p2165 n2905
  have p6 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101125 m tmp)
  exact neg_trans p6 p2165 n2905

theorem c103258 (m : Model) : m.v 83 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 12 → False := by
  intro p1263 n1633
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p1263 p28 n1633

theorem c103259 (m : Model) : m.v 83 ≤ m.v 28 → ¬ m.v 83 ≤ m.v 12 → False := by
  intro p1115 n1633
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p1115 p90 n1633

theorem c103287 (m : Model) : m.v 10 ≤ m.v 85 → ¬ m.v 84 ≤ m.v 85 → False := by
  intro p43 n616
  have p26 : m.v 84 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101113 m tmp)
  exact neg_trans p26 p43 n616

theorem c103288 (m : Model) : m.v 10 ≤ m.v 86 → ¬ m.v 84 ≤ m.v 86 → False := by
  intro p59 n630
  have p26 : m.v 84 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101113 m tmp)
  exact neg_trans p26 p59 n630

theorem c103289 (m : Model) : m.v 10 ≤ m.v 87 → ¬ m.v 84 ≤ m.v 87 → False := by
  intro p74 n644
  have p26 : m.v 84 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101113 m tmp)
  exact neg_trans p26 p74 n644

theorem c103294 (m : Model) : m.v 10 ≤ m.v 102 → ¬ m.v 84 ≤ m.v 102 → False := by
  intro p1793 n628
  have p26 : m.v 84 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101113 m tmp)
  exact neg_trans p26 p1793 n628

theorem c103303 (m : Model) : m.v 10 ≤ m.v 166 → ¬ m.v 84 ≤ m.v 166 → False := by
  intro p1423 n624
  have p26 : m.v 84 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101113 m tmp)
  exact neg_trans p26 p1423 n624

theorem c103318 (m : Model) : m.v 11 ≤ m.v 86 → ¬ m.v 84 ≤ m.v 86 → False := by
  intro p1694 n630
  have p1621 : m.v 84 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101502 m tmp)
  exact neg_trans p1621 p1694 n630

theorem c103324 (m : Model) : m.v 11 ≤ m.v 102 → ¬ m.v 84 ≤ m.v 102 → False := by
  intro p2015 n628
  have p1621 : m.v 84 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101502 m tmp)
  exact neg_trans p1621 p2015 n628

theorem c103325 (m : Model) : m.v 11 ≤ m.v 103 → ¬ m.v 84 ≤ m.v 103 → False := by
  intro p2052 n642
  have p1621 : m.v 84 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101502 m tmp)
  exact neg_trans p1621 p2052 n642

theorem c103346 (m : Model) : m.v 12 ≤ m.v 86 → ¬ m.v 84 ≤ m.v 86 → False := by
  intro p1805 n630
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  exact neg_trans p24 p1805 n630

theorem c103353 (m : Model) : m.v 12 ≤ m.v 103 → ¬ m.v 84 ≤ m.v 103 → False := by
  intro p184 n642
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  exact neg_trans p24 p184 n642

theorem c103358 (m : Model) : m.v 12 ≤ m.v 166 → ¬ m.v 84 ≤ m.v 166 → False := by
  intro p1166 n624
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  exact neg_trans p24 p1166 n624

theorem c103366 (m : Model) : m.v 19 ≤ m.v 13 → ¬ m.v 84 ≤ m.v 13 → False := by
  intro p2410 n1781
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p2410 n1781

theorem c103367 (m : Model) : m.v 19 ≤ m.v 14 → ¬ m.v 84 ≤ m.v 14 → False := by
  intro p2447 n1818
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p2447 n1818

theorem c103376 (m : Model) : m.v 19 ≤ m.v 86 → ¬ m.v 84 ≤ m.v 86 → False := by
  intro p1324 n630
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p1324 n630

theorem c103377 (m : Model) : m.v 19 ≤ m.v 87 → ¬ m.v 84 ≤ m.v 87 → False := by
  intro p1361 n644
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p1361 n644

theorem c103385 (m : Model) : m.v 19 ≤ m.v 166 → ¬ m.v 84 ≤ m.v 166 → False := by
  intro p2017 n624
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p2017 n624

theorem c103386 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 84 ≤ m.v 167 → False := by
  intro p2054 n638
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p2054 n638

theorem c103389 (m : Model) : m.v 19 ≤ m.v 183 → ¬ m.v 84 ≤ m.v 183 → False := by
  intro p2165 n3016
  have p1251 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102068 m tmp)
  exact neg_trans p1251 p2165 n3016

theorem c103393 (m : Model) : m.v 20 ≤ m.v 13 → ¬ m.v 84 ≤ m.v 13 → False := by
  intro p2521 n1781
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p22 p2521 n1781

theorem c103403 (m : Model) : m.v 20 ≤ m.v 85 → ¬ m.v 84 ≤ m.v 85 → False := by
  intro p1398 n616
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p22 p1398 n616

theorem c103404 (m : Model) : m.v 20 ≤ m.v 86 → ¬ m.v 84 ≤ m.v 86 → False := by
  intro p1435 n630
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p22 p1435 n630

theorem c103407 (m : Model) : m.v 20 ≤ m.v 102 → ¬ m.v 84 ≤ m.v 102 → False := by
  intro p1178 n628
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p22 p1178 n628

theorem c103485 (m : Model) : m.v 86 ≤ m.v 84 → ¬ m.v 86 ≤ m.v 12 → False := by
  intro p629 n1806
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  exact neg_trans p629 p24 n1806

theorem c103516 (m : Model) : m.v 87 ≤ m.v 83 → ¬ m.v 87 ≤ m.v 10 → False := by
  intro p601 n73
  have p10 : m.v 83 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101112 m tmp)
  exact neg_trans p601 p10 n73

theorem c103521 (m : Model) : m.v 87 ≤ m.v 84 → ¬ m.v 87 ≤ m.v 12 → False := by
  intro p643 n1843
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  exact neg_trans p643 p24 n1843

theorem c103523 (m : Model) : m.v 87 ≤ m.v 84 → ¬ m.v 87 ≤ m.v 20 → False := by
  intro p643 n1473
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p643 p22 n1473

theorem c103559 (m : Model) : m.v 10 ≤ m.v 94 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro p1682 n716
  have p1609 : m.v 92 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101266 m tmp)
  exact neg_trans p1609 p1682 n716

theorem c103560 (m : Model) : m.v 10 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p1719 n731
  have p1609 : m.v 92 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101266 m tmp)
  exact neg_trans p1609 p1719 n731

theorem c103562 (m : Model) : m.v 10 ≤ m.v 102 → ¬ m.v 92 ≤ m.v 102 → False := by
  intro p1793 n714
  have p1609 : m.v 92 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101266 m tmp)
  exact neg_trans p1609 p1793 n714

theorem c103585 (m : Model) : m.v 11 ≤ m.v 93 → ¬ m.v 92 ≤ m.v 93 → False := by
  intro p105 n701
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p88 p105 n701

theorem c103586 (m : Model) : m.v 11 ≤ m.v 94 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro p121 n716
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p88 p121 n716

theorem c103587 (m : Model) : m.v 11 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p137 n731
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p88 p137 n731

theorem c103589 (m : Model) : m.v 11 ≤ m.v 102 → ¬ m.v 92 ≤ m.v 102 → False := by
  intro p2015 n714
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p88 p2015 n714

theorem c103590 (m : Model) : m.v 11 ≤ m.v 103 → ¬ m.v 92 ≤ m.v 103 → False := by
  intro p2052 n729
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p88 p2052 n729

theorem c103598 (m : Model) : m.v 11 ≤ m.v 230 → ¬ m.v 92 ≤ m.v 230 → False := by
  intro p1425 n710
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p88 p1425 n710

theorem c103616 (m : Model) : m.v 12 ≤ m.v 93 → ¬ m.v 92 ≤ m.v 93 → False := by
  intro p1990 n701
  have p86 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101122 m tmp)
  exact neg_trans p86 p1990 n701

theorem c103618 (m : Model) : m.v 12 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p2064 n731
  have p86 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101122 m tmp)
  exact neg_trans p86 p2064 n731

theorem c103620 (m : Model) : m.v 12 ≤ m.v 102 → ¬ m.v 92 ≤ m.v 102 → False := by
  intro p168 n714
  have p86 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101122 m tmp)
  exact neg_trans p86 p168 n714

theorem c103621 (m : Model) : m.v 12 ≤ m.v 103 → ¬ m.v 92 ≤ m.v 103 → False := by
  intro p184 n729
  have p86 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101122 m tmp)
  exact neg_trans p86 p184 n729

theorem c103629 (m : Model) : m.v 12 ≤ m.v 230 → ¬ m.v 92 ≤ m.v 230 → False := by
  intro p1314 n710
  have p86 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101122 m tmp)
  exact neg_trans p86 p1314 n710

theorem c103635 (m : Model) : m.v 19 ≤ m.v 14 → ¬ m.v 92 ≤ m.v 14 → False := by
  intro p2447 n2040
  have p1103 : m.v 92 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102085 m tmp)
  exact neg_trans p1103 p2447 n2040

theorem c103647 (m : Model) : m.v 19 ≤ m.v 94 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro p1176 n716
  have p1103 : m.v 92 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102085 m tmp)
  exact neg_trans p1103 p1176 n716

theorem c103648 (m : Model) : m.v 19 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p1213 n731
  have p1103 : m.v 92 ≤ m.v 19 := Classical.byContradiction (fun tmp => c102085 m tmp)
  exact neg_trans p1103 p1213 n731

theorem c103675 (m : Model) : m.v 20 ≤ m.v 102 → ¬ m.v 92 ≤ m.v 102 → False := by
  intro p1178 n714
  have p1066 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c102350 m tmp)
  exact neg_trans p1066 p1178 n714

theorem c103676 (m : Model) : m.v 20 ≤ m.v 103 → ¬ m.v 92 ≤ m.v 103 → False := by
  intro p1215 n729
  have p1066 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c102350 m tmp)
  exact neg_trans p1066 p1215 n729

theorem c103692 (m : Model) : m.v 28 ≤ m.v 29 → ¬ m.v 92 ≤ m.v 29 → False := by
  intro p407 n1414
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p407 n1414

theorem c103695 (m : Model) : m.v 28 ≤ m.v 37 → ¬ m.v 92 ≤ m.v 37 → False := by
  intro p405 n1303
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p405 n1303

theorem c103700 (m : Model) : m.v 28 ≤ m.v 93 → ¬ m.v 92 ≤ m.v 93 → False := by
  intro p1400 n701
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p1400 n701

theorem c103701 (m : Model) : m.v 28 ≤ m.v 94 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro p1437 n716
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p1437 n716

theorem c103702 (m : Model) : m.v 28 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p1474 n731
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p1474 n731

theorem c103703 (m : Model) : m.v 28 ≤ m.v 101 → ¬ m.v 92 ≤ m.v 101 → False := by
  intro p1289 n699
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p1289 n699

theorem c103704 (m : Model) : m.v 28 ≤ m.v 102 → ¬ m.v 92 ≤ m.v 102 → False := by
  intro p1326 n714
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p1326 n714

theorem c103705 (m : Model) : m.v 28 ≤ m.v 103 → ¬ m.v 92 ≤ m.v 103 → False := by
  intro p1363 n729
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p1363 n729

theorem c103719 (m : Model) : m.v 28 ≤ m.v 303 → ¬ m.v 92 ≤ m.v 303 → False := by
  intro p2130 n2870
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p2130 n2870

theorem c103720 (m : Model) : m.v 28 ≤ m.v 311 → ¬ m.v 92 ≤ m.v 311 → False := by
  intro p2167 n2907
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p84 p2167 n2907

theorem c103724 (m : Model) : m.v 92 ≤ m.v 230 → ¬ m.v 92 ≤ m.v 231 → False := by
  intro p710 n725
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p710 p1022 n725

theorem c103725 (m : Model) : m.v 92 ≤ m.v 230 → ¬ m.v 92 ≤ m.v 247 → False := by
  intro p710 n3018
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p710 p1020 n3018

theorem c103759 (m : Model) : m.v 93 ≤ m.v 92 → ¬ m.v 93 ≤ m.v 28 → False := by
  intro p700 n1401
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p700 p84 n1401

theorem c103766 (m : Model) : m.v 93 ≤ m.v 229 → ¬ m.v 93 ≤ m.v 239 → False := by
  intro p693 n755
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p693 p1006 n755

theorem c103770 (m : Model) : m.v 93 ≤ m.v 231 → ¬ m.v 93 ≤ m.v 239 → False := by
  intro p2993 n755
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p2993 p1004 n755

theorem c103788 (m : Model) : m.v 94 ≤ m.v 28 → ¬ m.v 94 ≤ m.v 10 → False := by
  intro p1438 n1683
  have p2349 : m.v 28 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101194 m tmp)
  exact neg_trans p1438 p2349 n1683

theorem c103789 (m : Model) : m.v 94 ≤ m.v 28 → ¬ m.v 94 ≤ m.v 11 → False := by
  intro p1438 n120
  have p92 : m.v 28 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101116 m tmp)
  exact neg_trans p1438 p92 n120

theorem c103803 (m : Model) : m.v 94 ≤ m.v 92 → ¬ m.v 94 ≤ m.v 28 → False := by
  intro p715 n1438
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p715 p84 n1438

theorem c103811 (m : Model) : m.v 94 ≤ m.v 230 → ¬ m.v 94 ≤ m.v 231 → False := by
  intro p708 n3030
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p708 p1022 n3030

theorem c103854 (m : Model) : m.v 95 ≤ m.v 229 → ¬ m.v 95 ≤ m.v 239 → False := by
  intro p3006 n753
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p3006 p1006 n753

theorem c103856 (m : Model) : m.v 95 ≤ m.v 230 → ¬ m.v 95 ≤ m.v 231 → False := by
  intro p3043 n723
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p3043 p1022 n723

theorem c103893 (m : Model) : m.v 101 ≤ m.v 92 → ¬ m.v 101 ≤ m.v 20 → False := by
  intro p698 n1142
  have p1066 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c102350 m tmp)
  exact neg_trans p698 p1066 n1142

theorem c103900 (m : Model) : m.v 101 ≤ m.v 229 → ¬ m.v 101 ≤ m.v 231 → False := by
  intro p691 n2882
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p691 p1008 n2882

theorem c103902 (m : Model) : m.v 101 ≤ m.v 229 → ¬ m.v 101 ≤ m.v 303 → False := by
  intro p691 n800
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p691 p1002 n800

theorem c103906 (m : Model) : m.v 101 ≤ m.v 231 → ¬ m.v 101 ≤ m.v 303 → False := by
  intro p2882 n800
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p2882 p1000 n800

theorem c103910 (m : Model) : m.v 101 ≤ m.v 239 → ¬ m.v 101 ≤ m.v 303 → False := by
  intro p2808 n800
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p2808 p998 n800

theorem c103915 (m : Model) : m.v 101 ≤ m.v 303 → ¬ m.v 101 ≤ m.v 311 → False := by
  intro p800 n3057
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p800 p1047 n3057

theorem c103933 (m : Model) : m.v 102 ≤ m.v 84 → ¬ m.v 102 ≤ m.v 20 → False := by
  intro p627 n1179
  have p22 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101128 m tmp)
  exact neg_trans p627 p22 n1179

theorem c103936 (m : Model) : m.v 102 ≤ m.v 92 → ¬ m.v 102 ≤ m.v 12 → False := by
  intro p713 n167
  have p86 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101122 m tmp)
  exact neg_trans p713 p86 n167

theorem c103938 (m : Model) : m.v 102 ≤ m.v 92 → ¬ m.v 102 ≤ m.v 28 → False := by
  intro p713 n1327
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p713 p84 n1327

theorem c103946 (m : Model) : m.v 102 ≤ m.v 230 → ¬ m.v 102 ≤ m.v 231 → False := by
  intro p706 n2919
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p706 p1022 n2919

theorem c103990 (m : Model) : m.v 103 ≤ m.v 229 → ¬ m.v 103 ≤ m.v 303 → False := by
  intro p2895 n798
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p2895 p1002 n798

theorem c103995 (m : Model) : m.v 103 ≤ m.v 231 → ¬ m.v 103 ≤ m.v 247 → False := by
  intro p721 n2773
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p721 p1018 n2773

theorem c103996 (m : Model) : m.v 103 ≤ m.v 231 → ¬ m.v 103 ≤ m.v 303 → False := by
  intro p721 n798
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p721 p1000 n798

theorem c103999 (m : Model) : m.v 103 ≤ m.v 239 → ¬ m.v 103 ≤ m.v 303 → False := by
  intro p2736 n798
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p2736 p998 n798

theorem c104024 (m : Model) : m.v 110 ≤ m.v 238 → ¬ m.v 110 ≤ m.v 239 → False := by
  intro p736 n2921
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p736 p1037 n2921

theorem c104051 (m : Model) : m.v 111 ≤ m.v 229 → ¬ m.v 111 ≤ m.v 303 → False := by
  intro p2821 n796
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p2821 p1002 n796

theorem c104054 (m : Model) : m.v 111 ≤ m.v 231 → ¬ m.v 111 ≤ m.v 303 → False := by
  intro p2749 n796
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p2749 p1000 n796

theorem c104059 (m : Model) : m.v 111 ≤ m.v 239 → ¬ m.v 111 ≤ m.v 247 → False := by
  intro p751 n2847
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p751 p1033 n2847

theorem c104081 (m : Model) : m.v 119 ≤ m.v 230 → ¬ m.v 119 ≤ m.v 231 → False := by
  intro p2823 n2786
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p2823 p1022 n2786

theorem c104096 (m : Model) : m.v 119 ≤ m.v 302 → ¬ m.v 119 ≤ m.v 303 → False := by
  intro p3008 n2971
  have p1051 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101150 m tmp)
  exact neg_trans p3008 p1051 n2971

theorem c104121 (m : Model) : m.v 10 ≤ m.v 158 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro p1312 n864
  have p1239 : m.v 156 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101328 m tmp)
  exact neg_trans p1239 p1312 n864

theorem c104122 (m : Model) : m.v 10 ≤ m.v 159 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p1349 n878
  have p1239 : m.v 156 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101328 m tmp)
  exact neg_trans p1239 p1349 n878

theorem c104134 (m : Model) : m.v 11 ≤ m.v 31 → ¬ m.v 156 ≤ m.v 31 → False := by
  intro p141 n1858
  have p1091 : m.v 156 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101572 m tmp)
  exact neg_trans p1091 p141 n1858

theorem c104148 (m : Model) : m.v 11 ≤ m.v 158 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro p1164 n864
  have p1091 : m.v 156 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101572 m tmp)
  exact neg_trans p1091 p1164 n864

theorem c104149 (m : Model) : m.v 11 ≤ m.v 159 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p1201 n878
  have p1091 : m.v 156 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101572 m tmp)
  exact neg_trans p1091 p1201 n878

theorem c104152 (m : Model) : m.v 11 ≤ m.v 231 → ¬ m.v 156 ≤ m.v 231 → False := by
  intro p1462 n872
  have p1091 : m.v 156 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101572 m tmp)
  exact neg_trans p1091 p1462 n872

theorem c104177 (m : Model) : m.v 12 ≤ m.v 167 → ¬ m.v 156 ≤ m.v 167 → False := by
  intro p1203 n876
  have p1054 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101796 m tmp)
  exact neg_trans p1054 p1203 n876

theorem c104180 (m : Model) : m.v 12 ≤ m.v 231 → ¬ m.v 156 ≤ m.v 231 → False := by
  intro p1351 n872
  have p1054 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101796 m tmp)
  exact neg_trans p1054 p1351 n872

theorem c104184 (m : Model) : m.v 19 ≤ m.v 21 → ¬ m.v 156 ≤ m.v 21 → False := by
  intro p266 n2006
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p244 p266 n2006

theorem c104199 (m : Model) : m.v 19 ≤ m.v 157 → ¬ m.v 156 ≤ m.v 157 → False := by
  intro p260 n850
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p244 p260 n850

theorem c104200 (m : Model) : m.v 19 ≤ m.v 158 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro p275 n864
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p244 p275 n864

theorem c104201 (m : Model) : m.v 19 ≤ m.v 159 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p290 n878
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p244 p290 n878

theorem c104204 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 156 ≤ m.v 167 → False := by
  intro p2054 n876
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p244 p2054 n876

theorem c104210 (m : Model) : m.v 19 ≤ m.v 231 → ¬ m.v 156 ≤ m.v 231 → False := by
  intro p1832 n872
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p244 p1832 n872

theorem c104230 (m : Model) : m.v 20 ≤ m.v 157 → ¬ m.v 156 ≤ m.v 157 → False := by
  intro p1992 n850
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p242 p1992 n850

theorem c104231 (m : Model) : m.v 20 ≤ m.v 158 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro p2029 n864
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p242 p2029 n864

theorem c104232 (m : Model) : m.v 20 ≤ m.v 159 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p2066 n878
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p242 p2066 n878

theorem c104235 (m : Model) : m.v 20 ≤ m.v 167 → ¬ m.v 156 ≤ m.v 167 → False := by
  intro p338 n876
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p242 p338 n876

theorem c104241 (m : Model) : m.v 20 ≤ m.v 231 → ¬ m.v 156 ≤ m.v 231 → False := by
  intro p1721 n872
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p242 p1721 n872

theorem c104245 (m : Model) : m.v 28 ≤ m.v 21 → ¬ m.v 156 ≤ m.v 21 → False := by
  intro p3113 n2006
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p3113 n2006

theorem c104246 (m : Model) : m.v 28 ≤ m.v 22 → ¬ m.v 156 ≤ m.v 22 → False := by
  intro p3150 n2043
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p3150 n2043

theorem c104248 (m : Model) : m.v 28 ≤ m.v 29 → ¬ m.v 156 ≤ m.v 29 → False := by
  intro p407 n1784
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p407 n1784

theorem c104251 (m : Model) : m.v 28 ≤ m.v 37 → ¬ m.v 156 ≤ m.v 37 → False := by
  intro p405 n1673
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p405 n1673

theorem c104252 (m : Model) : m.v 28 ≤ m.v 38 → ¬ m.v 156 ≤ m.v 38 → False := by
  intro p420 n1710
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p420 n1710

theorem c104262 (m : Model) : m.v 28 ≤ m.v 157 → ¬ m.v 156 ≤ m.v 157 → False := by
  intro p1770 n850
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p1770 n850

theorem c104263 (m : Model) : m.v 28 ≤ m.v 158 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro p1807 n864
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p1807 n864

theorem c104264 (m : Model) : m.v 28 ≤ m.v 159 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p1844 n878
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p1844 n878

theorem c104265 (m : Model) : m.v 28 ≤ m.v 165 → ¬ m.v 156 ≤ m.v 165 → False := by
  intro p1659 n848
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p1659 n848

theorem c104267 (m : Model) : m.v 28 ≤ m.v 167 → ¬ m.v 156 ≤ m.v 167 → False := by
  intro p1733 n876
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p240 p1733 n876

theorem c104280 (m : Model) : m.v 156 ≤ m.v 230 → ¬ m.v 156 ≤ m.v 231 → False := by
  intro p858 n872
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p858 p1022 n872

theorem c104300 (m : Model) : m.v 157 ≤ m.v 20 → ¬ m.v 157 ≤ m.v 19 → False := by
  intro p1993 n259
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p1993 p250 n259

theorem c104303 (m : Model) : m.v 157 ≤ m.v 28 → ¬ m.v 157 ≤ m.v 19 → False := by
  intro p1771 n259
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p1771 p248 n259

theorem c104319 (m : Model) : m.v 157 ≤ m.v 156 → ¬ m.v 157 ≤ m.v 19 → False := by
  intro p849 n259
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p849 p244 n259

theorem c104321 (m : Model) : m.v 157 ≤ m.v 156 → ¬ m.v 157 ≤ m.v 28 → False := by
  intro p849 n1771
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p849 p240 n1771

theorem c104323 (m : Model) : m.v 157 ≤ m.v 229 → ¬ m.v 157 ≤ m.v 239 → False := by
  intro p842 n900
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p842 p1006 n900

theorem c104345 (m : Model) : m.v 158 ≤ m.v 20 → ¬ m.v 158 ≤ m.v 19 → False := by
  intro p2030 n274
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p2030 p250 n274

theorem c104348 (m : Model) : m.v 158 ≤ m.v 28 → ¬ m.v 158 ≤ m.v 19 → False := by
  intro p1808 n274
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p1808 p248 n274

theorem c104364 (m : Model) : m.v 158 ≤ m.v 156 → ¬ m.v 158 ≤ m.v 19 → False := by
  intro p863 n274
  have p244 : m.v 156 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101126 m tmp)
  exact neg_trans p863 p244 n274

theorem c104365 (m : Model) : m.v 158 ≤ m.v 156 → ¬ m.v 158 ≤ m.v 20 → False := by
  intro p863 n2030
  have p242 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101129 m tmp)
  exact neg_trans p863 p242 n2030

theorem c104366 (m : Model) : m.v 158 ≤ m.v 156 → ¬ m.v 158 ≤ m.v 28 → False := by
  intro p863 n1808
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p863 p240 n1808

theorem c104390 (m : Model) : m.v 159 ≤ m.v 20 → ¬ m.v 159 ≤ m.v 19 → False := by
  intro p2067 n289
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p2067 p250 n289

theorem c104393 (m : Model) : m.v 159 ≤ m.v 28 → ¬ m.v 159 ≤ m.v 19 → False := by
  intro p1845 n289
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p1845 p248 n289

theorem c104420 (m : Model) : m.v 159 ≤ m.v 231 → ¬ m.v 159 ≤ m.v 303 → False := by
  intro p870 n3094
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p870 p1000 n3094

theorem c104441 (m : Model) : m.v 165 ≤ m.v 28 → ¬ m.v 165 ≤ m.v 20 → False := by
  intro p1660 n305
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p1660 p246 n305

theorem c104454 (m : Model) : m.v 165 ≤ m.v 156 → ¬ m.v 165 ≤ m.v 12 → False := by
  intro p847 n1130
  have p1054 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101796 m tmp)
  exact neg_trans p847 p1054 n1130

theorem c104458 (m : Model) : m.v 165 ≤ m.v 229 → ¬ m.v 165 ≤ m.v 231 → False := by
  intro p840 n3252
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p840 p1008 n3252

theorem c104459 (m : Model) : m.v 165 ≤ m.v 229 → ¬ m.v 165 ≤ m.v 239 → False := by
  intro p840 n3178
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p840 p1006 n3178

theorem c104473 (m : Model) : m.v 165 ≤ m.v 303 → ¬ m.v 165 ≤ m.v 311 → False := by
  intro p944 n3427
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p944 p1047 n3427

theorem c104479 (m : Model) : m.v 166 ≤ m.v 20 → ¬ m.v 166 ≤ m.v 12 → False := by
  intro p321 n1167
  have p28 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101119 m tmp)
  exact neg_trans p321 p28 n1167

theorem c104480 (m : Model) : m.v 166 ≤ m.v 20 → ¬ m.v 166 ≤ m.v 19 → False := by
  intro p321 n2018
  have p250 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101123 m tmp)
  exact neg_trans p321 p250 n2018

theorem c104484 (m : Model) : m.v 166 ≤ m.v 28 → ¬ m.v 166 ≤ m.v 20 → False := by
  intro p1697 n321
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p1697 p246 n321

theorem c104488 (m : Model) : m.v 166 ≤ m.v 84 → ¬ m.v 166 ≤ m.v 12 → False := by
  intro p623 n1167
  have p24 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101121 m tmp)
  exact neg_trans p623 p24 n1167

theorem c104503 (m : Model) : m.v 166 ≤ m.v 230 → ¬ m.v 166 ≤ m.v 231 → False := by
  intro p854 n3289
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p854 p1022 n3289

theorem c104540 (m : Model) : m.v 167 ≤ m.v 156 → ¬ m.v 167 ≤ m.v 12 → False := by
  intro p875 n1204
  have p1054 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101796 m tmp)
  exact neg_trans p875 p1054 n1204

theorem c104543 (m : Model) : m.v 167 ≤ m.v 156 → ¬ m.v 167 ≤ m.v 28 → False := by
  intro p875 n1734
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p875 p240 n1734

theorem c104550 (m : Model) : m.v 167 ≤ m.v 231 → ¬ m.v 167 ≤ m.v 239 → False := by
  intro p868 n3106
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p868 p1004 n3106

theorem c104580 (m : Model) : m.v 174 ≤ m.v 238 → ¬ m.v 174 ≤ m.v 239 → False := by
  intro p882 n3291
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p882 p1037 n3291

theorem c104623 (m : Model) : m.v 175 ≤ m.v 303 → ¬ m.v 175 ≤ m.v 311 → False := by
  intro p940 n3328
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p940 p1047 n3328

theorem c104624 (m : Model) : m.v 175 ≤ m.v 303 → ¬ m.v 175 ≤ m.v 375 → False := by
  intro p940 n972
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p940 p1043 n972

theorem c104637 (m : Model) : m.v 183 ≤ m.v 230 → ¬ m.v 183 ≤ m.v 231 → False := by
  intro p3193 n3156
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p3193 p1022 n3156

theorem c104644 (m : Model) : m.v 183 ≤ m.v 238 → ¬ m.v 183 ≤ m.v 239 → False := by
  intro p3267 n3230
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p3267 p1037 n3230

theorem c104648 (m : Model) : m.v 183 ≤ m.v 239 → ¬ m.v 183 ≤ m.v 303 → False := by
  intro p3230 n3341
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p3230 p998 n3341

theorem c104652 (m : Model) : m.v 183 ≤ m.v 302 → ¬ m.v 183 ≤ m.v 303 → False := by
  intro p3378 n3341
  have p1051 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101150 m tmp)
  exact neg_trans p3378 p1051 n3341

theorem c104659 (m : Model) : m.v 229 ≤ m.v 19 → ¬ m.v 229 ≤ m.v 11 → False := by
  intro p1759 n1389
  have p12 : m.v 19 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101115 m tmp)
  exact neg_trans p1759 p12 n1389

theorem c104677 (m : Model) : m.v 229 ≤ m.v 92 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro p694 n400
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p694 p84 n400

theorem c104682 (m : Model) : m.v 229 ≤ m.v 156 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro p843 n400
  have p240 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101131 m tmp)
  exact neg_trans p843 p240 n400

theorem c104687 (m : Model) : m.v 231 ≤ m.v 19 → ¬ m.v 229 ≤ m.v 19 → False := by
  intro p1833 n1759
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p1833 n1759

theorem c104690 (m : Model) : m.v 231 ≤ m.v 29 → ¬ m.v 229 ≤ m.v 29 → False := by
  intro p2254 n398
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p2254 n398

theorem c104692 (m : Model) : m.v 231 ≤ m.v 31 → ¬ m.v 229 ≤ m.v 31 → False := by
  intro p428 n2267
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p428 n2267

theorem c104693 (m : Model) : m.v 231 ≤ m.v 37 → ¬ m.v 229 ≤ m.v 37 → False := by
  intro p2143 n396
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p2143 n396

theorem c104696 (m : Model) : m.v 231 ≤ m.v 47 → ¬ m.v 229 ≤ m.v 47 → False := by
  intro p2010 n2082
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p2010 n2082

theorem c104700 (m : Model) : m.v 231 ≤ m.v 93 → ¬ m.v 229 ≤ m.v 93 → False := by
  intro p2994 n692
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p2994 n692

theorem c104703 (m : Model) : m.v 231 ≤ m.v 101 → ¬ m.v 229 ≤ m.v 101 → False := by
  intro p2883 n690
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p2883 n690

theorem c104706 (m : Model) : m.v 231 ≤ m.v 111 → ¬ m.v 229 ≤ m.v 111 → False := by
  intro p2750 n2822
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p2750 n2822

theorem c104707 (m : Model) : m.v 231 ≤ m.v 156 → ¬ m.v 229 ≤ m.v 156 → False := by
  intro p871 n843
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p871 n843

theorem c104708 (m : Model) : m.v 231 ≤ m.v 157 → ¬ m.v 229 ≤ m.v 157 → False := by
  intro p3364 n841
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p3364 n841

theorem c104711 (m : Model) : m.v 231 ≤ m.v 165 → ¬ m.v 229 ≤ m.v 165 → False := by
  intro p3253 n839
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p3253 n839

theorem c104713 (m : Model) : m.v 231 ≤ m.v 167 → ¬ m.v 229 ≤ m.v 167 → False := by
  intro p867 n3266
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  exact neg_trans p1008 p867 n3266

theorem c104716 (m : Model) : ¬ m.v 229 ≤ m.v 247 → False := by
  intro n3612
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p1008 p1018 n3612

theorem c104718 (m : Model) : ¬ m.v 229 ≤ m.v 311 → False := by
  intro n3575
  have p1008 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101132 m tmp)
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p1008 p1014 n3575

theorem c104723 (m : Model) : m.v 239 ≤ m.v 19 → ¬ m.v 229 ≤ m.v 19 → False := by
  intro p1907 n1759
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p1907 n1759

theorem c104725 (m : Model) : m.v 239 ≤ m.v 28 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro p2242 n400
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p2242 n400

theorem c104726 (m : Model) : m.v 239 ≤ m.v 29 → ¬ m.v 229 ≤ m.v 29 → False := by
  intro p462 n398
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p462 n398

theorem c104729 (m : Model) : m.v 239 ≤ m.v 37 → ¬ m.v 229 ≤ m.v 37 → False := by
  intro p2069 n396
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p2069 n396

theorem c104735 (m : Model) : m.v 239 ≤ m.v 92 → ¬ m.v 229 ≤ m.v 92 → False := by
  intro p2982 n694
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p2982 n694

theorem c104736 (m : Model) : m.v 239 ≤ m.v 93 → ¬ m.v 229 ≤ m.v 93 → False := by
  intro p754 n692
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p754 n692

theorem c104739 (m : Model) : m.v 239 ≤ m.v 101 → ¬ m.v 229 ≤ m.v 101 → False := by
  intro p2809 n690
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p2809 n690

theorem c104742 (m : Model) : m.v 239 ≤ m.v 111 → ¬ m.v 229 ≤ m.v 111 → False := by
  intro p750 n2822
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p750 n2822

theorem c104743 (m : Model) : m.v 239 ≤ m.v 156 → ¬ m.v 229 ≤ m.v 156 → False := by
  intro p3352 n843
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p3352 n843

theorem c104744 (m : Model) : m.v 239 ≤ m.v 157 → ¬ m.v 229 ≤ m.v 157 → False := by
  intro p899 n841
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p899 n841

theorem c104746 (m : Model) : m.v 239 ≤ m.v 159 → ¬ m.v 229 ≤ m.v 159 → False := by
  intro p897 n3377
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p897 n3377

theorem c104747 (m : Model) : m.v 239 ≤ m.v 165 → ¬ m.v 229 ≤ m.v 165 → False := by
  intro p3179 n839
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p3179 n839

theorem c104750 (m : Model) : m.v 239 ≤ m.v 175 → ¬ m.v 229 ≤ m.v 175 → False := by
  intro p895 n3192
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  exact neg_trans p1006 p895 n3192

theorem c104753 (m : Model) : ¬ m.v 229 ≤ m.v 375 → False := by
  intro n3538
  have p1006 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101133 m tmp)
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1006 p1029 n3538

theorem c104756 (m : Model) : m.v 247 ≤ m.v 28 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro p2279 n400
  have p3612 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c104716 m tmp)
  exact neg_trans p3612 p2279 n400

theorem c104757 (m : Model) : m.v 247 ≤ m.v 29 → ¬ m.v 229 ≤ m.v 29 → False := by
  intro p2316 n398
  have p3612 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c104716 m tmp)
  exact neg_trans p3612 p2316 n398

theorem c104765 (m : Model) : m.v 247 ≤ m.v 92 → ¬ m.v 229 ≤ m.v 92 → False := by
  intro p3019 n694
  have p3612 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c104716 m tmp)
  exact neg_trans p3612 p3019 n694

theorem c104766 (m : Model) : m.v 247 ≤ m.v 93 → ¬ m.v 229 ≤ m.v 93 → False := by
  intro p3056 n692
  have p3612 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c104716 m tmp)
  exact neg_trans p3612 p3056 n692

theorem c104773 (m : Model) : m.v 247 ≤ m.v 156 → ¬ m.v 229 ≤ m.v 156 → False := by
  intro p3389 n843
  have p3612 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c104716 m tmp)
  exact neg_trans p3612 p3389 n843

theorem c104774 (m : Model) : m.v 247 ≤ m.v 157 → ¬ m.v 229 ≤ m.v 157 → False := by
  intro p3426 n841
  have p3612 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c104716 m tmp)
  exact neg_trans p3612 p3426 n841

theorem c104786 (m : Model) : m.v 303 ≤ m.v 28 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro p2131 n400
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p2131 n400

theorem c104787 (m : Model) : m.v 303 ≤ m.v 29 → ¬ m.v 229 ≤ m.v 29 → False := by
  intro p2057 n398
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p2057 n398

theorem c104789 (m : Model) : m.v 303 ≤ m.v 37 → ¬ m.v 229 ≤ m.v 37 → False := by
  intro p508 n396
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p508 n396

theorem c104796 (m : Model) : m.v 303 ≤ m.v 92 → ¬ m.v 229 ≤ m.v 92 → False := by
  intro p2871 n694
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p2871 n694

theorem c104797 (m : Model) : m.v 303 ≤ m.v 93 → ¬ m.v 229 ≤ m.v 93 → False := by
  intro p2797 n692
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p2797 n692

theorem c104804 (m : Model) : m.v 303 ≤ m.v 156 → ¬ m.v 229 ≤ m.v 156 → False := by
  intro p3241 n843
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p3241 n843

theorem c104805 (m : Model) : m.v 303 ≤ m.v 157 → ¬ m.v 229 ≤ m.v 157 → False := by
  intro p3167 n841
  have p1002 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101134 m tmp)
  exact neg_trans p1002 p3167 n841

theorem c104816 (m : Model) : m.v 311 ≤ m.v 28 → ¬ m.v 229 ≤ m.v 28 → False := by
  intro p2168 n400
  have p3575 : m.v 229 ≤ m.v 311 := Classical.byContradiction (fun tmp => c104718 m tmp)
  exact neg_trans p3575 p2168 n400

theorem c104819 (m : Model) : m.v 311 ≤ m.v 37 → ¬ m.v 229 ≤ m.v 37 → False := by
  intro p2318 n396
  have p3575 : m.v 229 ≤ m.v 311 := Classical.byContradiction (fun tmp => c104718 m tmp)
  exact neg_trans p3575 p2318 n396

theorem c104825 (m : Model) : m.v 311 ≤ m.v 92 → ¬ m.v 229 ≤ m.v 92 → False := by
  intro p2908 n694
  have p3575 : m.v 229 ≤ m.v 311 := Classical.byContradiction (fun tmp => c104718 m tmp)
  exact neg_trans p3575 p2908 n694

theorem c104833 (m : Model) : m.v 311 ≤ m.v 156 → ¬ m.v 229 ≤ m.v 156 → False := by
  intro p3278 n843
  have p3575 : m.v 229 ≤ m.v 311 := Classical.byContradiction (fun tmp => c104718 m tmp)
  exact neg_trans p3575 p3278 n843

theorem c104844 (m : Model) : m.v 375 ≤ m.v 29 → ¬ m.v 229 ≤ m.v 29 → False := by
  intro p2170 n398
  have p3538 : m.v 229 ≤ m.v 375 := Classical.byContradiction (fun tmp => c104753 m tmp)
  exact neg_trans p3538 p2170 n398

theorem c104847 (m : Model) : m.v 375 ≤ m.v 37 → ¬ m.v 229 ≤ m.v 37 → False := by
  intro p2281 n396
  have p3538 : m.v 229 ≤ m.v 375 := Classical.byContradiction (fun tmp => c104753 m tmp)
  exact neg_trans p3538 p2281 n396

theorem c104853 (m : Model) : m.v 375 ≤ m.v 93 → ¬ m.v 229 ≤ m.v 93 → False := by
  intro p2910 n692
  have p3538 : m.v 229 ≤ m.v 375 := Classical.byContradiction (fun tmp => c104753 m tmp)
  exact neg_trans p3538 p2910 n692

theorem c104861 (m : Model) : m.v 375 ≤ m.v 157 → ¬ m.v 229 ≤ m.v 157 → False := by
  intro p3280 n841
  have p3538 : m.v 229 ≤ m.v 375 := Classical.byContradiction (fun tmp => c104753 m tmp)
  exact neg_trans p3538 p3280 n841

theorem c104876 (m : Model) : m.v 230 ≤ m.v 28 → ¬ m.v 230 ≤ m.v 12 → False := by
  intro p415 n1315
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p415 p90 n1315

theorem c104877 (m : Model) : m.v 230 ≤ m.v 28 → ¬ m.v 230 ≤ m.v 19 → False := by
  intro p415 n1796
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p415 p248 n1796

theorem c104878 (m : Model) : m.v 230 ≤ m.v 28 → ¬ m.v 230 ≤ m.v 20 → False := by
  intro p415 n1685
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p415 p246 n1685

theorem c104885 (m : Model) : m.v 230 ≤ m.v 92 → ¬ m.v 230 ≤ m.v 11 → False := by
  intro p709 n1426
  have p88 : m.v 92 ≤ m.v 11 := Classical.byContradiction (fun tmp => c101118 m tmp)
  exact neg_trans p709 p88 n1426

theorem c104904 (m : Model) : m.v 231 ≤ m.v 30 → ¬ m.v 230 ≤ m.v 30 → False := by
  intro p2291 n413
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p2291 n413

theorem c104907 (m : Model) : m.v 231 ≤ m.v 38 → ¬ m.v 230 ≤ m.v 38 → False := by
  intro p2180 n411
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p2180 n411

theorem c104908 (m : Model) : m.v 231 ≤ m.v 39 → ¬ m.v 230 ≤ m.v 39 → False := by
  intro p426 n2193
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p426 n2193

theorem c104909 (m : Model) : m.v 231 ≤ m.v 55 → ¬ m.v 230 ≤ m.v 55 → False := by
  intro p2047 n2084
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p2047 n2084

theorem c104914 (m : Model) : m.v 231 ≤ m.v 94 → ¬ m.v 230 ≤ m.v 94 → False := by
  intro p3031 n707
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p3031 n707

theorem c104917 (m : Model) : m.v 231 ≤ m.v 102 → ¬ m.v 230 ≤ m.v 102 → False := by
  intro p2920 n705
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p2920 n705

theorem c104922 (m : Model) : m.v 231 ≤ m.v 158 → ¬ m.v 230 ≤ m.v 158 → False := by
  intro p3401 n855
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p3401 n855

theorem c104925 (m : Model) : m.v 231 ≤ m.v 166 → ¬ m.v 230 ≤ m.v 166 → False := by
  intro p3290 n853
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p3290 n853

theorem c104927 (m : Model) : m.v 231 ≤ m.v 183 → ¬ m.v 230 ≤ m.v 183 → False := by
  intro p3157 n3194
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  exact neg_trans p1022 p3157 n3194

theorem c104929 (m : Model) : ¬ m.v 230 ≤ m.v 239 → False := by
  intro n3624
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1022 p1004 n3624

theorem c104931 (m : Model) : ¬ m.v 230 ≤ m.v 303 → False := by
  intro n3587
  have p1022 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c101135 m tmp)
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1022 p1000 n3587

theorem c104938 (m : Model) : m.v 239 ≤ m.v 30 → ¬ m.v 230 ≤ m.v 30 → False := by
  intro p2328 n413
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p2328 n413

theorem c104943 (m : Model) : m.v 239 ≤ m.v 55 → ¬ m.v 230 ≤ m.v 55 → False := by
  intro p2121 n2084
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p2121 n2084

theorem c104945 (m : Model) : m.v 239 ≤ m.v 92 → ¬ m.v 230 ≤ m.v 92 → False := by
  intro p2982 n709
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p2982 n709

theorem c104947 (m : Model) : m.v 239 ≤ m.v 94 → ¬ m.v 230 ≤ m.v 94 → False := by
  intro p3068 n707
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p3068 n707

theorem c104949 (m : Model) : m.v 239 ≤ m.v 101 → ¬ m.v 230 ≤ m.v 101 → False := by
  intro p2809 n2846
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p2809 n2846

theorem c104953 (m : Model) : m.v 239 ≤ m.v 156 → ¬ m.v 230 ≤ m.v 156 → False := by
  intro p3352 n857
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p3352 n857

theorem c104955 (m : Model) : m.v 239 ≤ m.v 158 → ¬ m.v 230 ≤ m.v 158 → False := by
  intro p3438 n855
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p3438 n855

theorem c104956 (m : Model) : m.v 239 ≤ m.v 159 → ¬ m.v 230 ≤ m.v 159 → False := by
  intro p897 n3414
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p897 n3414

theorem c104957 (m : Model) : m.v 239 ≤ m.v 165 → ¬ m.v 230 ≤ m.v 165 → False := by
  intro p3179 n3216
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p3624 p3179 n3216

theorem c104962 (m : Model) : ¬ m.v 230 ≤ m.v 375 → False := by
  intro n3501
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p3624 p1029 n3501

theorem c104967 (m : Model) : m.v 247 ≤ m.v 28 → ¬ m.v 230 ≤ m.v 28 → False := by
  intro p2279 n415
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p1020 p2279 n415

theorem c104969 (m : Model) : m.v 247 ≤ m.v 30 → ¬ m.v 230 ≤ m.v 30 → False := by
  intro p478 n413
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p1020 p478 n413

theorem c104971 (m : Model) : m.v 247 ≤ m.v 38 → ¬ m.v 230 ≤ m.v 38 → False := by
  intro p2071 n411
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p1020 p2071 n411

theorem c104977 (m : Model) : m.v 247 ≤ m.v 92 → ¬ m.v 230 ≤ m.v 92 → False := by
  intro p3019 n709
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p1020 p3019 n709

theorem c104979 (m : Model) : m.v 247 ≤ m.v 94 → ¬ m.v 230 ≤ m.v 94 → False := by
  intro p769 n707
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p1020 p769 n707

theorem c104985 (m : Model) : m.v 247 ≤ m.v 156 → ¬ m.v 230 ≤ m.v 156 → False := by
  intro p3389 n857
  have p1020 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101136 m tmp)
  exact neg_trans p1020 p3389 n857

theorem c105001 (m : Model) : m.v 303 ≤ m.v 38 → ¬ m.v 230 ≤ m.v 38 → False := by
  intro p2330 n411
  have p3587 : m.v 230 ≤ m.v 303 := Classical.byContradiction (fun tmp => c104931 m tmp)
  exact neg_trans p3587 p2330 n411

theorem c105006 (m : Model) : m.v 303 ≤ m.v 92 → ¬ m.v 230 ≤ m.v 92 → False := by
  intro p2871 n709
  have p3587 : m.v 230 ≤ m.v 303 := Classical.byContradiction (fun tmp => c104931 m tmp)
  exact neg_trans p3587 p2871 n709

theorem c105014 (m : Model) : m.v 303 ≤ m.v 156 → ¬ m.v 230 ≤ m.v 156 → False := by
  intro p3241 n857
  have p3587 : m.v 230 ≤ m.v 303 := Classical.byContradiction (fun tmp => c104931 m tmp)
  exact neg_trans p3587 p3241 n857

theorem c105021 (m : Model) : m.v 303 ≤ m.v 183 → ¬ m.v 230 ≤ m.v 183 → False := by
  intro p3342 n3194
  have p3587 : m.v 230 ≤ m.v 303 := Classical.byContradiction (fun tmp => c104931 m tmp)
  exact neg_trans p3587 p3342 n3194

theorem c105027 (m : Model) : m.v 311 ≤ m.v 28 → ¬ m.v 230 ≤ m.v 28 → False := by
  intro p2168 n415
  have p1016 : m.v 230 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101137 m tmp)
  exact neg_trans p1016 p2168 n415

theorem c105028 (m : Model) : m.v 311 ≤ m.v 30 → ¬ m.v 230 ≤ m.v 30 → False := by
  intro p2059 n413
  have p1016 : m.v 230 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101137 m tmp)
  exact neg_trans p1016 p2059 n413

theorem c105037 (m : Model) : m.v 311 ≤ m.v 92 → ¬ m.v 230 ≤ m.v 92 → False := by
  intro p2908 n709
  have p1016 : m.v 230 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101137 m tmp)
  exact neg_trans p1016 p2908 n709

theorem c105045 (m : Model) : m.v 311 ≤ m.v 156 → ¬ m.v 230 ≤ m.v 156 → False := by
  intro p3278 n857
  have p1016 : m.v 230 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101137 m tmp)
  exact neg_trans p1016 p3278 n857

theorem c105058 (m : Model) : m.v 375 ≤ m.v 30 → ¬ m.v 230 ≤ m.v 30 → False := by
  intro p2133 n413
  have p3501 : m.v 230 ≤ m.v 375 := Classical.byContradiction (fun tmp => c104962 m tmp)
  exact neg_trans p3501 p2133 n413

theorem c105067 (m : Model) : m.v 375 ≤ m.v 94 → ¬ m.v 230 ≤ m.v 94 → False := by
  intro p2873 n707
  have p3501 : m.v 230 ≤ m.v 375 := Classical.byContradiction (fun tmp => c104962 m tmp)
  exact neg_trans p3501 p2873 n707

theorem c105097 (m : Model) : m.v 231 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 12 → False := by
  intro p430 n1352
  have p90 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c101120 m tmp)
  exact neg_trans p430 p90 n1352

theorem c105098 (m : Model) : m.v 231 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 19 → False := by
  intro p430 n1833
  have p248 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101124 m tmp)
  exact neg_trans p430 p248 n1833

theorem c105099 (m : Model) : m.v 231 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 20 → False := by
  intro p430 n1722
  have p246 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101127 m tmp)
  exact neg_trans p430 p246 n1722

theorem c105100 (m : Model) : m.v 231 ≤ m.v 28 → m.v 28 ≤ m.v 229 → False := by
  intro p430 p401
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p430 p401 n1007

theorem c105106 (m : Model) : m.v 231 ≤ m.v 31 → m.v 31 ≤ m.v 229 → False := by
  intro p428 p2266
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p428 p2266 n1007

theorem c105107 (m : Model) : m.v 231 ≤ m.v 31 → m.v 31 ≤ m.v 230 → False := by
  intro p428 p2303
  have n1021 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c101032 m tmp)
  exact neg_trans p428 p2303 n1021

theorem c105108 (m : Model) : m.v 231 ≤ m.v 37 → m.v 37 ≤ m.v 229 → False := by
  intro p2143 p397
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p2143 p397 n1007

theorem c105109 (m : Model) : m.v 231 ≤ m.v 37 → m.v 37 ≤ m.v 230 → False := by
  intro p2143 p2105
  have n1021 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c101032 m tmp)
  exact neg_trans p2143 p2105 n1021

theorem c105112 (m : Model) : m.v 231 ≤ m.v 39 → m.v 39 ≤ m.v 229 → False := by
  intro p426 p2155
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p426 p2155 n1007

theorem c105114 (m : Model) : m.v 231 ≤ m.v 47 → m.v 47 ≤ m.v 229 → False := by
  intro p2010 p2081
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p2010 p2081 n1007

theorem c105152 (m : Model) : m.v 231 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p871 p844
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p871 p844 n1007

theorem c105175 (m : Model) : m.v 239 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 28 → False := by
  intro p2242 n430
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p2242 n430

theorem c105176 (m : Model) : m.v 239 ≤ m.v 29 → ¬ m.v 231 ≤ m.v 29 → False := by
  intro p462 n2254
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p462 n2254

theorem c105180 (m : Model) : m.v 239 ≤ m.v 39 → ¬ m.v 231 ≤ m.v 39 → False := by
  intro p1997 n426
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p1997 n426

theorem c105181 (m : Model) : m.v 239 ≤ m.v 47 → ¬ m.v 231 ≤ m.v 47 → False := by
  intro p458 n2010
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p458 n2010

theorem c105185 (m : Model) : m.v 239 ≤ m.v 92 → ¬ m.v 231 ≤ m.v 92 → False := by
  intro p2982 n724
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p2982 n724

theorem c105190 (m : Model) : m.v 239 ≤ m.v 103 → ¬ m.v 231 ≤ m.v 103 → False := by
  intro p2737 n720
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p2737 n720

theorem c105191 (m : Model) : m.v 239 ≤ m.v 111 → ¬ m.v 231 ≤ m.v 111 → False := by
  intro p750 n2750
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p750 n2750

theorem c105193 (m : Model) : m.v 239 ≤ m.v 156 → ¬ m.v 231 ≤ m.v 156 → False := by
  intro p3352 n871
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p3352 n871

theorem c105198 (m : Model) : m.v 239 ≤ m.v 167 → ¬ m.v 231 ≤ m.v 167 → False := by
  intro p3107 n867
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p3107 n867

theorem c105199 (m : Model) : m.v 239 ≤ m.v 175 → ¬ m.v 231 ≤ m.v 175 → False := by
  intro p895 n3120
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  exact neg_trans p1004 p895 n3120

theorem c105201 (m : Model) : m.v 239 ≤ m.v 230 → False := by
  intro p3625
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  have n1021 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c101032 m tmp)
  exact neg_trans p1004 p3625 n1021

theorem c105202 (m : Model) : m.v 230 = m.v 239 → False := by
  intro p3628
  have n3625 : ¬ m.v 239 ≤ m.v 230 := (fun tmp => c105201 m tmp)
  exact neg_eq_right p3628 n3625

theorem c105204 (m : Model) : ¬ m.v 231 ≤ m.v 375 → False := by
  intro n3464
  have p1004 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101138 m tmp)
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1004 p1029 n3464

theorem c105209 (m : Model) : m.v 247 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 28 → False := by
  intro p2279 n430
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p1018 p2279 n430

theorem c105214 (m : Model) : m.v 247 ≤ m.v 39 → ¬ m.v 231 ≤ m.v 39 → False := by
  intro p2034 n426
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p1018 p2034 n426

theorem c105219 (m : Model) : m.v 247 ≤ m.v 92 → ¬ m.v 231 ≤ m.v 92 → False := by
  intro p3019 n724
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p1018 p3019 n724

theorem c105224 (m : Model) : m.v 247 ≤ m.v 103 → ¬ m.v 231 ≤ m.v 103 → False := by
  intro p2774 n720
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p1018 p2774 n720

theorem c105227 (m : Model) : m.v 247 ≤ m.v 156 → ¬ m.v 231 ≤ m.v 156 → False := by
  intro p3389 n871
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p1018 p3389 n871

theorem c105235 (m : Model) : m.v 247 ≤ m.v 229 → False := by
  intro p3613
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p1018 p3613 n1007

theorem c105236 (m : Model) : m.v 229 = m.v 247 → False := by
  intro p3616
  have n3613 : ¬ m.v 247 ≤ m.v 229 := (fun tmp => c105235 m tmp)
  exact neg_eq_right p3616 n3613

theorem c105244 (m : Model) : m.v 303 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 28 → False := by
  intro p2131 n430
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p2131 n430

theorem c105246 (m : Model) : m.v 303 ≤ m.v 31 → ¬ m.v 231 ≤ m.v 31 → False := by
  intro p1985 n428
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p1985 n428

theorem c105254 (m : Model) : m.v 303 ≤ m.v 92 → ¬ m.v 231 ≤ m.v 92 → False := by
  intro p2871 n724
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p2871 n724

theorem c105256 (m : Model) : m.v 303 ≤ m.v 95 → ¬ m.v 231 ≤ m.v 95 → False := by
  intro p2725 n722
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p2725 n722

theorem c105262 (m : Model) : m.v 303 ≤ m.v 156 → ¬ m.v 231 ≤ m.v 156 → False := by
  intro p3241 n871
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p3241 n871

theorem c105264 (m : Model) : m.v 303 ≤ m.v 159 → ¬ m.v 231 ≤ m.v 159 → False := by
  intro p3095 n869
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p3095 n869

theorem c105269 (m : Model) : m.v 303 ≤ m.v 183 → ¬ m.v 231 ≤ m.v 183 → False := by
  intro p3342 n3157
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  exact neg_trans p1000 p3342 n3157

theorem c105270 (m : Model) : m.v 303 ≤ m.v 230 → False := by
  intro p3588
  have p1000 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101140 m tmp)
  have n1021 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c101032 m tmp)
  exact neg_trans p1000 p3588 n1021

theorem c105271 (m : Model) : m.v 230 = m.v 303 → False := by
  intro p3591
  have n3588 : ¬ m.v 303 ≤ m.v 230 := (fun tmp => c105270 m tmp)
  exact neg_eq_right p3591 n3588

theorem c105277 (m : Model) : m.v 311 ≤ m.v 28 → ¬ m.v 231 ≤ m.v 28 → False := by
  intro p2168 n430
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p1014 p2168 n430

theorem c105279 (m : Model) : m.v 311 ≤ m.v 31 → ¬ m.v 231 ≤ m.v 31 → False := by
  intro p2022 n428
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p1014 p2022 n428

theorem c105287 (m : Model) : m.v 311 ≤ m.v 92 → ¬ m.v 231 ≤ m.v 92 → False := by
  intro p2908 n724
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p1014 p2908 n724

theorem c105289 (m : Model) : m.v 311 ≤ m.v 95 → ¬ m.v 231 ≤ m.v 95 → False := by
  intro p2762 n722
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p1014 p2762 n722

theorem c105295 (m : Model) : m.v 311 ≤ m.v 156 → ¬ m.v 231 ≤ m.v 156 → False := by
  intro p3278 n871
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  exact neg_trans p1014 p3278 n871

theorem c105303 (m : Model) : m.v 311 ≤ m.v 229 → False := by
  intro p3576
  have p1014 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101141 m tmp)
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p1014 p3576 n1007

theorem c105304 (m : Model) : m.v 229 = m.v 311 → False := by
  intro p3579
  have n3576 : ¬ m.v 311 ≤ m.v 229 := (fun tmp => c105303 m tmp)
  exact neg_eq_right p3579 n3576

theorem c105310 (m : Model) : m.v 375 ≤ m.v 31 → ¬ m.v 231 ≤ m.v 31 → False := by
  intro p2096 n428
  have p3464 : m.v 231 ≤ m.v 375 := Classical.byContradiction (fun tmp => c105204 m tmp)
  exact neg_trans p3464 p2096 n428

theorem c105319 (m : Model) : m.v 375 ≤ m.v 95 → ¬ m.v 231 ≤ m.v 95 → False := by
  intro p2836 n722
  have p3464 : m.v 231 ≤ m.v 375 := Classical.byContradiction (fun tmp => c105204 m tmp)
  exact neg_trans p3464 p2836 n722

theorem c105333 (m : Model) : m.v 375 ≤ m.v 229 → False := by
  intro p3539
  have p3464 : m.v 231 ≤ m.v 375 := Classical.byContradiction (fun tmp => c105204 m tmp)
  have n1007 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c101023 m tmp)
  exact neg_trans p3464 p3539 n1007

theorem c105334 (m : Model) : m.v 229 = m.v 375 → False := by
  intro p3542
  have n3539 : ¬ m.v 375 ≤ m.v 229 := (fun tmp => c105333 m tmp)
  exact neg_eq_right p3542 n3539

theorem c105335 (m : Model) : m.v 375 ≤ m.v 230 → False := by
  intro p3502
  have p3464 : m.v 231 ≤ m.v 375 := Classical.byContradiction (fun tmp => c105204 m tmp)
  have n1021 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c101032 m tmp)
  exact neg_trans p3464 p3502 n1021

theorem c105336 (m : Model) : m.v 230 = m.v 375 → False := by
  intro p3505
  have n3502 : ¬ m.v 375 ≤ m.v 230 := (fun tmp => c105335 m tmp)
  exact neg_eq_right p3505 n3502

theorem c105365 (m : Model) : m.v 239 ≤ m.v 46 → ¬ m.v 238 ≤ m.v 46 → False := by
  intro p2182 n442
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p2182 n442

theorem c105366 (m : Model) : m.v 239 ≤ m.v 47 → ¬ m.v 238 ≤ m.v 47 → False := by
  intro p458 n2195
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p458 n2195

theorem c105367 (m : Model) : m.v 239 ≤ m.v 55 → ¬ m.v 238 ≤ m.v 55 → False := by
  intro p2121 n2158
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p2121 n2158

theorem c105372 (m : Model) : m.v 239 ≤ m.v 94 → ¬ m.v 238 ≤ m.v 94 → False := by
  intro p3068 n737
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p3068 n737

theorem c105375 (m : Model) : m.v 239 ≤ m.v 110 → ¬ m.v 238 ≤ m.v 110 → False := by
  intro p2922 n735
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p2922 n735

theorem c105383 (m : Model) : m.v 239 ≤ m.v 174 → ¬ m.v 238 ≤ m.v 174 → False := by
  intro p3292 n881
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p3292 n881

theorem c105384 (m : Model) : m.v 239 ≤ m.v 175 → ¬ m.v 238 ≤ m.v 175 → False := by
  intro p895 n3305
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p895 n3305

theorem c105385 (m : Model) : m.v 239 ≤ m.v 183 → ¬ m.v 238 ≤ m.v 183 → False := by
  intro p3231 n3268
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  exact neg_trans p1037 p3231 n3268

theorem c105387 (m : Model) : ¬ m.v 238 ≤ m.v 303 → False := by
  intro n3550
  have p1037 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c101142 m tmp)
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p1037 p998 n3550

theorem c105398 (m : Model) : m.v 247 ≤ m.v 46 → ¬ m.v 238 ≤ m.v 46 → False := by
  intro p2145 n442
  have p1035 : m.v 238 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101143 m tmp)
  exact neg_trans p1035 p2145 n442

theorem c105404 (m : Model) : m.v 247 ≤ m.v 93 → ¬ m.v 238 ≤ m.v 93 → False := by
  intro p3056 n739
  have p1035 : m.v 238 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101143 m tmp)
  exact neg_trans p1035 p3056 n739

theorem c105408 (m : Model) : m.v 247 ≤ m.v 110 → ¬ m.v 238 ≤ m.v 110 → False := by
  intro p2885 n735
  have p1035 : m.v 238 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101143 m tmp)
  exact neg_trans p1035 p2885 n735

theorem c105412 (m : Model) : m.v 247 ≤ m.v 157 → ¬ m.v 238 ≤ m.v 157 → False := by
  intro p3426 n885
  have p1035 : m.v 238 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101143 m tmp)
  exact neg_trans p1035 p3426 n885

theorem c105420 (m : Model) : ¬ m.v 238 ≤ m.v 311 → False := by
  intro n3513
  have p1035 : m.v 238 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101143 m tmp)
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1035 p1012 n3513

theorem c105424 (m : Model) : m.v 303 ≤ m.v 29 → ¬ m.v 238 ≤ m.v 29 → False := by
  intro p2057 n446
  have p3550 : m.v 238 ≤ m.v 303 := Classical.byContradiction (fun tmp => c105387 m tmp)
  exact neg_trans p3550 p2057 n446

theorem c105430 (m : Model) : m.v 303 ≤ m.v 55 → ¬ m.v 238 ≤ m.v 55 → False := by
  intro p2232 n2158
  have p3550 : m.v 238 ≤ m.v 303 := Classical.byContradiction (fun tmp => c105387 m tmp)
  exact neg_trans p3550 p2232 n2158

theorem c105433 (m : Model) : m.v 303 ≤ m.v 93 → ¬ m.v 238 ≤ m.v 93 → False := by
  intro p2797 n739
  have p3550 : m.v 238 ≤ m.v 303 := Classical.byContradiction (fun tmp => c105387 m tmp)
  exact neg_trans p3550 p2797 n739

theorem c105441 (m : Model) : m.v 303 ≤ m.v 157 → ¬ m.v 238 ≤ m.v 157 → False := by
  intro p3167 n885
  have p3550 : m.v 238 ≤ m.v 303 := Classical.byContradiction (fun tmp => c105387 m tmp)
  exact neg_trans p3550 p3167 n885

theorem c105447 (m : Model) : m.v 303 ≤ m.v 183 → ¬ m.v 238 ≤ m.v 183 → False := by
  intro p3342 n3268
  have p3550 : m.v 238 ≤ m.v 303 := Classical.byContradiction (fun tmp => c105387 m tmp)
  exact neg_trans p3550 p3342 n3268

theorem c105451 (m : Model) : m.v 311 ≤ m.v 30 → ¬ m.v 238 ≤ m.v 30 → False := by
  intro p2059 n444
  have p3513 : m.v 238 ≤ m.v 311 := Classical.byContradiction (fun tmp => c105420 m tmp)
  exact neg_trans p3513 p2059 n444

theorem c105489 (m : Model) : m.v 375 ≤ m.v 93 → ¬ m.v 238 ≤ m.v 93 → False := by
  intro p2910 n739
  have p1031 : m.v 238 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101144 m tmp)
  exact neg_trans p1031 p2910 n739

theorem c105497 (m : Model) : m.v 375 ≤ m.v 157 → ¬ m.v 238 ≤ m.v 157 → False := by
  intro p3280 n885
  have p1031 : m.v 238 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101144 m tmp)
  exact neg_trans p1031 p3280 n885

theorem c105516 (m : Model) : m.v 239 ≤ m.v 19 → m.v 19 ≤ m.v 231 → False := by
  intro p1907 p1832
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p1907 p1832 n1003

theorem c105525 (m : Model) : m.v 239 ≤ m.v 28 → m.v 28 ≤ m.v 231 → False := by
  intro p2242 p431
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p2242 p431 n1003

theorem c105527 (m : Model) : m.v 239 ≤ m.v 29 → m.v 29 ≤ m.v 229 → False := by
  intro p462 p399
  have n1005 : ¬ m.v 239 ≤ m.v 229 := (fun tmp => c101022 m tmp)
  exact neg_trans p462 p399 n1005

theorem c105538 (m : Model) : m.v 239 ≤ m.v 31 → m.v 31 ≤ m.v 238 → False := by
  intro p460 p2340
  have n1036 : ¬ m.v 239 ≤ m.v 238 := (fun tmp => c101041 m tmp)
  exact neg_trans p460 p2340 n1036

theorem c105545 (m : Model) : m.v 239 ≤ m.v 39 → m.v 39 ≤ m.v 231 → False := by
  intro p1997 p427
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p1997 p427 n1003

theorem c105552 (m : Model) : m.v 239 ≤ m.v 55 → m.v 55 ≤ m.v 230 → False := by
  intro p2121 p2083
  have n3625 : ¬ m.v 239 ≤ m.v 230 := (fun tmp => c105201 m tmp)
  exact neg_trans p2121 p2083 n3625

theorem c105566 (m : Model) : m.v 239 ≤ m.v 92 → ¬ m.v 239 ≤ m.v 28 → False := by
  intro p2982 n2242
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p2982 p84 n2242

theorem c105568 (m : Model) : m.v 239 ≤ m.v 92 → m.v 92 ≤ m.v 230 → False := by
  intro p2982 p710
  have n3625 : ¬ m.v 239 ≤ m.v 230 := (fun tmp => c105201 m tmp)
  exact neg_trans p2982 p710 n3625

theorem c105581 (m : Model) : m.v 239 ≤ m.v 95 → m.v 95 ≤ m.v 231 → False := by
  intro p752 p723
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p752 p723 n1003

theorem c105597 (m : Model) : m.v 239 ≤ m.v 119 → m.v 119 ≤ m.v 231 → False := by
  intro p2861 p2786
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p2861 p2786 n1003

theorem c105603 (m : Model) : m.v 239 ≤ m.v 156 → m.v 156 ≤ m.v 230 → False := by
  intro p3352 p858
  have n3625 : ¬ m.v 239 ≤ m.v 230 := (fun tmp => c105201 m tmp)
  exact neg_trans p3352 p858 n3625

theorem c105629 (m : Model) : m.v 239 ≤ m.v 175 → m.v 175 ≤ m.v 231 → False := by
  intro p895 p3119
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p895 p3119 n1003

theorem c105632 (m : Model) : m.v 239 ≤ m.v 183 → m.v 183 ≤ m.v 231 → False := by
  intro p3231 p3156
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p3231 p3156 n1003

theorem c105639 (m : Model) : m.v 247 ≤ m.v 29 → ¬ m.v 239 ≤ m.v 29 → False := by
  intro p2316 n462
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p1033 p2316 n462

theorem c105644 (m : Model) : m.v 247 ≤ m.v 47 → ¬ m.v 239 ≤ m.v 47 → False := by
  intro p2108 n458
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p1033 p2108 n458

theorem c105649 (m : Model) : m.v 247 ≤ m.v 93 → ¬ m.v 239 ≤ m.v 93 → False := by
  intro p3056 n754
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p1033 p3056 n754

theorem c105654 (m : Model) : m.v 247 ≤ m.v 111 → ¬ m.v 239 ≤ m.v 111 → False := by
  intro p2848 n750
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p1033 p2848 n750

theorem c105657 (m : Model) : m.v 247 ≤ m.v 157 → ¬ m.v 239 ≤ m.v 157 → False := by
  intro p3426 n899
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p1033 p3426 n899

theorem c105665 (m : Model) : ¬ m.v 239 ≤ m.v 311 → False := by
  intro n3476
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1033 p1012 n3476

theorem c105675 (m : Model) : m.v 303 ≤ m.v 29 → ¬ m.v 239 ≤ m.v 29 → False := by
  intro p2057 n462
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p2057 n462

theorem c105676 (m : Model) : m.v 303 ≤ m.v 31 → ¬ m.v 239 ≤ m.v 31 → False := by
  intro p1985 n460
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p1985 n460

theorem c105685 (m : Model) : m.v 303 ≤ m.v 93 → ¬ m.v 239 ≤ m.v 93 → False := by
  intro p2797 n754
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p2797 n754

theorem c105686 (m : Model) : m.v 303 ≤ m.v 95 → ¬ m.v 239 ≤ m.v 95 → False := by
  intro p2725 n752
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p2725 n752

theorem c105688 (m : Model) : m.v 303 ≤ m.v 103 → ¬ m.v 239 ≤ m.v 103 → False := by
  intro p797 n2737
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p797 n2737

theorem c105693 (m : Model) : m.v 303 ≤ m.v 157 → ¬ m.v 239 ≤ m.v 157 → False := by
  intro p3167 n899
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p3167 n899

theorem c105694 (m : Model) : m.v 303 ≤ m.v 159 → ¬ m.v 239 ≤ m.v 159 → False := by
  intro p3095 n897
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p3095 n897

theorem c105699 (m : Model) : m.v 303 ≤ m.v 183 → ¬ m.v 239 ≤ m.v 183 → False := by
  intro p3342 n3231
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  exact neg_trans p998 p3342 n3231

theorem c105700 (m : Model) : m.v 303 ≤ m.v 238 → False := by
  intro p3551
  have p998 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101146 m tmp)
  have n1036 : ¬ m.v 239 ≤ m.v 238 := (fun tmp => c101041 m tmp)
  exact neg_trans p998 p3551 n1036

theorem c105701 (m : Model) : m.v 238 = m.v 303 → False := by
  intro p3554
  have n3551 : ¬ m.v 303 ≤ m.v 238 := (fun tmp => c105700 m tmp)
  exact neg_eq_right p3554 n3551

theorem c105706 (m : Model) : m.v 311 ≤ m.v 31 → ¬ m.v 239 ≤ m.v 31 → False := by
  intro p2022 n460
  have p3476 : m.v 239 ≤ m.v 311 := Classical.byContradiction (fun tmp => c105665 m tmp)
  exact neg_trans p3476 p2022 n460

theorem c105715 (m : Model) : m.v 311 ≤ m.v 95 → ¬ m.v 239 ≤ m.v 95 → False := by
  intro p2762 n752
  have p3476 : m.v 239 ≤ m.v 311 := Classical.byContradiction (fun tmp => c105665 m tmp)
  exact neg_trans p3476 p2762 n752

theorem c105729 (m : Model) : m.v 311 ≤ m.v 238 → False := by
  intro p3514
  have p3476 : m.v 239 ≤ m.v 311 := Classical.byContradiction (fun tmp => c105665 m tmp)
  have n1036 : ¬ m.v 239 ≤ m.v 238 := (fun tmp => c101041 m tmp)
  exact neg_trans p3476 p3514 n1036

theorem c105730 (m : Model) : m.v 238 = m.v 311 → False := by
  intro p3517
  have n3514 : ¬ m.v 311 ≤ m.v 238 := (fun tmp => c105729 m tmp)
  exact neg_eq_right p3517 n3514

theorem c105735 (m : Model) : m.v 375 ≤ m.v 29 → ¬ m.v 239 ≤ m.v 29 → False := by
  intro p2170 n462
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1029 p2170 n462

theorem c105737 (m : Model) : m.v 375 ≤ m.v 31 → ¬ m.v 239 ≤ m.v 31 → False := by
  intro p2096 n460
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1029 p2096 n460

theorem c105745 (m : Model) : m.v 375 ≤ m.v 93 → ¬ m.v 239 ≤ m.v 93 → False := by
  intro p2910 n754
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1029 p2910 n754

theorem c105747 (m : Model) : m.v 375 ≤ m.v 95 → ¬ m.v 239 ≤ m.v 95 → False := by
  intro p2836 n752
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1029 p2836 n752

theorem c105753 (m : Model) : m.v 375 ≤ m.v 157 → ¬ m.v 239 ≤ m.v 157 → False := by
  intro p3280 n899
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  exact neg_trans p1029 p3280 n899

theorem c105761 (m : Model) : m.v 375 ≤ m.v 231 → False := by
  intro p3465
  have p1029 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101147 m tmp)
  have n1003 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c101021 m tmp)
  exact neg_trans p1029 p3465 n1003

theorem c105762 (m : Model) : m.v 231 = m.v 375 → False := by
  intro p3468
  have n3465 : ¬ m.v 375 ≤ m.v 231 := (fun tmp => c105761 m tmp)
  exact neg_eq_right p3468 n3465

theorem c105784 (m : Model) : m.v 247 ≤ m.v 28 → m.v 28 ≤ m.v 229 → False := by
  intro p2279 p401
  have n3613 : ¬ m.v 247 ≤ m.v 229 := (fun tmp => c105235 m tmp)
  exact neg_trans p2279 p401 n3613

theorem c105786 (m : Model) : m.v 247 ≤ m.v 28 → m.v 28 ≤ m.v 231 → False := by
  intro p2279 p431
  have n1017 : ¬ m.v 247 ≤ m.v 231 := (fun tmp => c101030 m tmp)
  exact neg_trans p2279 p431 n1017

theorem c105789 (m : Model) : m.v 247 ≤ m.v 29 → m.v 29 ≤ m.v 229 → False := by
  intro p2316 p399
  have n3613 : ¬ m.v 247 ≤ m.v 229 := (fun tmp => c105235 m tmp)
  exact neg_trans p2316 p399 n3613

theorem c105801 (m : Model) : m.v 247 ≤ m.v 31 → m.v 31 ≤ m.v 231 → False := by
  intro p476 p429
  have n1017 : ¬ m.v 247 ≤ m.v 231 := (fun tmp => c101030 m tmp)
  exact neg_trans p476 p429 n1017

theorem c105806 (m : Model) : m.v 247 ≤ m.v 38 → m.v 38 ≤ m.v 231 → False := by
  intro p2071 p2179
  have n1017 : ¬ m.v 247 ≤ m.v 231 := (fun tmp => c101030 m tmp)
  exact neg_trans p2071 p2179 n1017

theorem c105810 (m : Model) : m.v 247 ≤ m.v 39 → m.v 39 ≤ m.v 231 → False := by
  intro p2034 p427
  have n1017 : ¬ m.v 247 ≤ m.v 231 := (fun tmp => c101030 m tmp)
  exact neg_trans p2034 p427 n1017

theorem c105837 (m : Model) : m.v 247 ≤ m.v 92 → ¬ m.v 247 ≤ m.v 28 → False := by
  intro p3019 n2279
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p3019 p84 n2279

theorem c105881 (m : Model) : m.v 247 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p3389 p844
  have n3613 : ¬ m.v 247 ≤ m.v 229 := (fun tmp => c105235 m tmp)
  exact neg_trans p3389 p844 n3613

theorem c105926 (m : Model) : m.v 247 ≤ m.v 302 → ¬ m.v 247 ≤ m.v 303 → False := by
  intro p3526 n3489
  have p1051 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101150 m tmp)
  exact neg_trans p3526 p1051 n3489

theorem c105932 (m : Model) : m.v 311 ≤ m.v 30 → ¬ m.v 247 ≤ m.v 30 → False := by
  intro p2059 n478
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1012 p2059 n478

theorem c105933 (m : Model) : m.v 311 ≤ m.v 31 → ¬ m.v 247 ≤ m.v 31 → False := by
  intro p2022 n476
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1012 p2022 n476

theorem c105942 (m : Model) : m.v 311 ≤ m.v 94 → ¬ m.v 247 ≤ m.v 94 → False := by
  intro p2799 n769
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1012 p2799 n769

theorem c105943 (m : Model) : m.v 311 ≤ m.v 95 → ¬ m.v 247 ≤ m.v 95 → False := by
  intro p2762 n767
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1012 p2762 n767

theorem c105950 (m : Model) : m.v 311 ≤ m.v 158 → ¬ m.v 247 ≤ m.v 158 → False := by
  intro p3169 n913
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1012 p3169 n913

theorem c105951 (m : Model) : m.v 311 ≤ m.v 159 → ¬ m.v 247 ≤ m.v 159 → False := by
  intro p3132 n911
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  exact neg_trans p1012 p3132 n911

theorem c105957 (m : Model) : m.v 311 ≤ m.v 239 → False := by
  intro p3477
  have p1012 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101148 m tmp)
  have n1032 : ¬ m.v 247 ≤ m.v 239 := (fun tmp => c101039 m tmp)
  exact neg_trans p1012 p3477 n1032

theorem c105958 (m : Model) : m.v 239 = m.v 311 → False := by
  intro p3480
  have n3477 : ¬ m.v 311 ≤ m.v 239 := (fun tmp => c105957 m tmp)
  exact neg_eq_right p3480 n3477

theorem c105964 (m : Model) : m.v 375 ≤ m.v 30 → ¬ m.v 247 ≤ m.v 30 → False := by
  intro p2133 n478
  have p1027 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101149 m tmp)
  exact neg_trans p1027 p2133 n478

theorem c105965 (m : Model) : m.v 375 ≤ m.v 31 → ¬ m.v 247 ≤ m.v 31 → False := by
  intro p2096 n476
  have p1027 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101149 m tmp)
  exact neg_trans p1027 p2096 n476

theorem c105974 (m : Model) : m.v 375 ≤ m.v 94 → ¬ m.v 247 ≤ m.v 94 → False := by
  intro p2873 n769
  have p1027 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101149 m tmp)
  exact neg_trans p1027 p2873 n769

theorem c105975 (m : Model) : m.v 375 ≤ m.v 95 → ¬ m.v 247 ≤ m.v 95 → False := by
  intro p2836 n767
  have p1027 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101149 m tmp)
  exact neg_trans p1027 p2836 n767

theorem c105982 (m : Model) : m.v 375 ≤ m.v 158 → ¬ m.v 247 ≤ m.v 158 → False := by
  intro p3243 n913
  have p1027 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101149 m tmp)
  exact neg_trans p1027 p3243 n913

theorem c105983 (m : Model) : m.v 375 ≤ m.v 159 → ¬ m.v 247 ≤ m.v 159 → False := by
  intro p3206 n911
  have p1027 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101149 m tmp)
  exact neg_trans p1027 p3206 n911

theorem c106007 (m : Model) : m.v 302 ≤ m.v 231 → ¬ m.v 302 ≤ m.v 247 → False := by
  intro p3601 n3527
  have p1018 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101139 m tmp)
  exact neg_trans p3601 p1018 n3527

theorem c106010 (m : Model) : m.v 302 ≤ m.v 239 → ¬ m.v 302 ≤ m.v 247 → False := by
  intro p3564 n3527
  have p1033 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c101145 m tmp)
  exact neg_trans p3564 p1033 n3527

theorem c106022 (m : Model) : m.v 303 ≤ m.v 55 → ¬ m.v 302 ≤ m.v 55 → False := by
  intro p2232 n2269
  have p1051 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101150 m tmp)
  exact neg_trans p1051 p2232 n2269

theorem c106040 (m : Model) : m.v 303 ≤ m.v 183 → ¬ m.v 302 ≤ m.v 183 → False := by
  intro p3342 n3379
  have p1051 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101150 m tmp)
  exact neg_trans p1051 p3342 n3379

theorem c106041 (m : Model) : m.v 303 ≤ m.v 247 → ¬ m.v 302 ≤ m.v 247 → False := by
  intro p3490 n3527
  have p1051 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => c101150 m tmp)
  exact neg_trans p1051 p3490 n3527

theorem c106127 (m : Model) : m.v 303 ≤ m.v 28 → m.v 28 ≤ m.v 231 → False := by
  intro p2131 p431
  have n999 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c101019 m tmp)
  exact neg_trans p2131 p431 n999

theorem c106139 (m : Model) : m.v 303 ≤ m.v 31 → m.v 31 ≤ m.v 231 → False := by
  intro p1985 p429
  have n999 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c101019 m tmp)
  exact neg_trans p1985 p429 n999

theorem c106142 (m : Model) : m.v 303 ≤ m.v 37 → m.v 37 ≤ m.v 229 → False := by
  intro p508 p397
  have n1001 : ¬ m.v 303 ≤ m.v 229 := (fun tmp => c101020 m tmp)
  exact neg_trans p508 p397 n1001

theorem c106143 (m : Model) : m.v 303 ≤ m.v 37 → m.v 37 ≤ m.v 230 → False := by
  intro p508 p2105
  have n3588 : ¬ m.v 303 ≤ m.v 230 := (fun tmp => c105270 m tmp)
  exact neg_trans p508 p2105 n3588

theorem c106150 (m : Model) : m.v 303 ≤ m.v 38 → m.v 38 ≤ m.v 231 → False := by
  intro p2330 p2179
  have n999 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c101019 m tmp)
  exact neg_trans p2330 p2179 n999

theorem c106155 (m : Model) : m.v 303 ≤ m.v 39 → m.v 39 ≤ m.v 231 → False := by
  intro p506 p427
  have n999 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c101019 m tmp)
  exact neg_trans p506 p427 n999

theorem c106168 (m : Model) : m.v 303 ≤ m.v 55 → m.v 55 ≤ m.v 230 → False := by
  intro p2232 p2083
  have n3588 : ¬ m.v 303 ≤ m.v 230 := (fun tmp => c105270 m tmp)
  exact neg_trans p2232 p2083 n3588

theorem c106170 (m : Model) : m.v 303 ≤ m.v 55 → m.v 55 ≤ m.v 238 → False := by
  intro p2232 p2157
  have n3551 : ¬ m.v 303 ≤ m.v 238 := (fun tmp => c105700 m tmp)
  exact neg_trans p2232 p2157 n3551

theorem c106171 (m : Model) : m.v 303 ≤ m.v 55 → m.v 55 ≤ m.v 239 → False := by
  intro p2232 p2120
  have n997 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c101018 m tmp)
  exact neg_trans p2232 p2120 n997

theorem c106187 (m : Model) : m.v 303 ≤ m.v 92 → ¬ m.v 303 ≤ m.v 28 → False := by
  intro p2871 n2131
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p2871 p84 n2131

theorem c106202 (m : Model) : m.v 303 ≤ m.v 95 → m.v 95 ≤ m.v 231 → False := by
  intro p2725 p723
  have n999 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c101019 m tmp)
  exact neg_trans p2725 p723 n999

theorem c106284 (m : Model) : m.v 303 ≤ m.v 183 → m.v 183 ≤ m.v 238 → False := by
  intro p3342 p3267
  have n3551 : ¬ m.v 303 ≤ m.v 238 := (fun tmp => c105700 m tmp)
  exact neg_trans p3342 p3267 n3551

theorem c106285 (m : Model) : m.v 303 ≤ m.v 183 → m.v 183 ≤ m.v 239 → False := by
  intro p3342 p3230
  have n997 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c101018 m tmp)
  exact neg_trans p3342 p3230 n997

theorem c106294 (m : Model) : m.v 311 ≤ m.v 37 → ¬ m.v 303 ≤ m.v 37 → False := by
  intro p2318 n508
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p1047 p2318 n508

theorem c106304 (m : Model) : m.v 311 ≤ m.v 101 → ¬ m.v 303 ≤ m.v 101 → False := by
  intro p3058 n799
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p1047 p3058 n799

theorem c106308 (m : Model) : m.v 311 ≤ m.v 111 → ¬ m.v 303 ≤ m.v 111 → False := by
  intro p2959 n795
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p1047 p2959 n795

theorem c106312 (m : Model) : m.v 311 ≤ m.v 165 → ¬ m.v 303 ≤ m.v 165 → False := by
  intro p3428 n943
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p1047 p3428 n943

theorem c106316 (m : Model) : m.v 311 ≤ m.v 175 → ¬ m.v 303 ≤ m.v 175 → False := by
  intro p3329 n939
  have p1047 : m.v 303 ≤ m.v 311 := Classical.byContradiction (fun tmp => c101153 m tmp)
  exact neg_trans p1047 p3329 n939

theorem c106324 (m : Model) : m.v 375 ≤ m.v 37 → ¬ m.v 303 ≤ m.v 37 → False := by
  intro p2281 n508
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p1043 p2281 n508

theorem c106334 (m : Model) : m.v 375 ≤ m.v 101 → ¬ m.v 303 ≤ m.v 101 → False := by
  intro p3021 n799
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p1043 p3021 n799

theorem c106336 (m : Model) : m.v 375 ≤ m.v 103 → ¬ m.v 303 ≤ m.v 103 → False := by
  intro p2947 n797
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p1043 p2947 n797

theorem c106342 (m : Model) : m.v 375 ≤ m.v 165 → ¬ m.v 303 ≤ m.v 165 → False := by
  intro p3391 n943
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p1043 p3391 n943

theorem c106344 (m : Model) : m.v 375 ≤ m.v 167 → ¬ m.v 303 ≤ m.v 167 → False := by
  intro p3317 n941
  have p1043 : m.v 303 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101154 m tmp)
  exact neg_trans p1043 p3317 n941

theorem c106377 (m : Model) : m.v 311 ≤ m.v 28 → m.v 28 ≤ m.v 229 → False := by
  intro p2168 p401
  have n3576 : ¬ m.v 311 ≤ m.v 229 := (fun tmp => c105303 m tmp)
  exact neg_trans p2168 p401 n3576

theorem c106379 (m : Model) : m.v 311 ≤ m.v 28 → m.v 28 ≤ m.v 231 → False := by
  intro p2168 p431
  have n1013 : ¬ m.v 311 ≤ m.v 231 := (fun tmp => c101028 m tmp)
  exact neg_trans p2168 p431 n1013

theorem c106394 (m : Model) : m.v 311 ≤ m.v 31 → m.v 31 ≤ m.v 231 → False := by
  intro p2022 p429
  have n1013 : ¬ m.v 311 ≤ m.v 231 := (fun tmp => c101028 m tmp)
  exact neg_trans p2022 p429 n1013

theorem c106399 (m : Model) : m.v 311 ≤ m.v 37 → m.v 37 ≤ m.v 229 → False := by
  intro p2318 p397
  have n3576 : ¬ m.v 311 ≤ m.v 229 := (fun tmp => c105303 m tmp)
  exact neg_trans p2318 p397 n3576

theorem c106433 (m : Model) : m.v 311 ≤ m.v 47 → m.v 47 ≤ m.v 303 → False := by
  intro p2219 p505
  have n1046 : ¬ m.v 311 ≤ m.v 303 := (fun tmp => c101047 m tmp)
  exact neg_trans p2219 p505 n1046

theorem c106458 (m : Model) : m.v 311 ≤ m.v 92 → ¬ m.v 311 ≤ m.v 28 → False := by
  intro p2908 n2168
  have p84 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c101130 m tmp)
  exact neg_trans p2908 p84 n2168

theorem c106526 (m : Model) : m.v 311 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p3278 p844
  have n3576 : ¬ m.v 311 ≤ m.v 229 := (fun tmp => c105303 m tmp)
  exact neg_trans p3278 p844 n3576

theorem c106597 (m : Model) : m.v 375 ≤ m.v 38 → ¬ m.v 311 ≤ m.v 38 → False := by
  intro p2244 n524
  have p1041 : m.v 311 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101155 m tmp)
  exact neg_trans p1041 p2244 n524

theorem c106598 (m : Model) : m.v 375 ≤ m.v 39 → ¬ m.v 311 ≤ m.v 39 → False := by
  intro p2207 n522
  have p1041 : m.v 311 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101155 m tmp)
  exact neg_trans p1041 p2207 n522

theorem c106607 (m : Model) : m.v 375 ≤ m.v 102 → ¬ m.v 311 ≤ m.v 102 → False := by
  intro p2984 n814
  have p1041 : m.v 311 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101155 m tmp)
  exact neg_trans p1041 p2984 n814

theorem c106615 (m : Model) : m.v 375 ≤ m.v 166 → ¬ m.v 311 ≤ m.v 166 → False := by
  intro p3354 n958
  have p1041 : m.v 311 ≤ m.v 375 := Classical.byContradiction (fun tmp => c101155 m tmp)
  exact neg_trans p1041 p3354 n958

theorem c106642 (m : Model) : m.v 375 ≤ m.v 22 → m.v 22 ≤ m.v 247 → False := by
  intro p1911 p1725
  have n1026 : ¬ m.v 375 ≤ m.v 247 := (fun tmp => c101036 m tmp)
  exact neg_trans p1911 p1725 n1026

theorem c106650 (m : Model) : m.v 375 ≤ m.v 29 → m.v 29 ≤ m.v 229 → False := by
  intro p2170 p399
  have n3539 : ¬ m.v 375 ≤ m.v 229 := (fun tmp => c105333 m tmp)
  exact neg_trans p2170 p399 n3539

theorem c106653 (m : Model) : m.v 375 ≤ m.v 29 → m.v 29 ≤ m.v 238 → False := by
  intro p2170 p447
  have n1030 : ¬ m.v 375 ≤ m.v 238 := (fun tmp => c101038 m tmp)
  exact neg_trans p2170 p447 n1030

theorem c106674 (m : Model) : m.v 375 ≤ m.v 37 → m.v 37 ≤ m.v 229 → False := by
  intro p2281 p397
  have n3539 : ¬ m.v 375 ≤ m.v 229 := (fun tmp => c105333 m tmp)
  exact neg_trans p2281 p397 n3539

theorem c106712 (m : Model) : m.v 375 ≤ m.v 47 → m.v 47 ≤ m.v 303 → False := by
  intro p537 p505
  have n1042 : ¬ m.v 375 ≤ m.v 303 := (fun tmp => c101045 m tmp)
  exact neg_trans p537 p505 n1042

theorem c106881 (m : Model) : 1 < m.q 1327 → m.v 183 ≤ m.v 165 → False := by
  intro p794 p3611
  have p809 : 1 < m.q 1335 := Classical.byContradiction (fun tmp => c2006 m p794 tmp)
  have n949 : ¬ m.v 167 ≤ m.v 165 := (fun tmp => c2027 m p794 tmp)
  have n960 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c2051 m p809 tmp)
  have n961 : ¬ m.v 167 ≤ m.v 183 := (fun tmp => neg_trans tmp p3611 n949)
  exact neg_total n961 n960

theorem c106889 (m : Model) : m.v 94 = m.v 101 → ¬ m.v 29 = m.v 302 → ¬ m.v 30 = m.v 302 → ¬ m.v 28 = m.v 302 → ¬ m.v 94 ≤ m.v 302 → ¬ m.v 37 = m.v 230 → ¬ m.v 37 = m.v 238 → m.v 101 ≤ m.v 37 → ¬ m.v 38 = m.v 229 → ¬ m.v 29 = m.v 38 → ¬ m.v 30 = m.v 229 → ¬ m.v 46 = m.v 230 → ¬ m.v 46 = m.v 229 → ¬ m.v 28 = m.v 46 → ¬ m.v 28 = m.v 238 → m.v 102 ≤ m.v 94 → ¬ m.q 230 = 1 → ¬ m.v 29 = m.v 230 → ¬ m.q 229 = 1 → ¬ m.q 238 = 1 → ¬ m.q 1838 = 1 → False := by
  intro p3491 n2024 n1987 n2098 n2722 n2110 n2036 p147 n2123 n3469 n2234 n2012 n2049 n3457 n2209 p711 n409 n2221 n394 n439 n982
  have n981 : ¬ m.q 1838 < 1 := (fun tmp => c2243 m tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c2093 m tmp n981 n982)
  have n983 : ¬ m.v 302 ≤ m.v 238 := (fun tmp => c2099 m p923 tmp)
  have p984 : m.v 238 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n983)
  have p3485 : m.v 94 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3491 tmp)
  have n3481 : ¬ m.v 30 = m.v 37 := (fun tmp => c8612 m tmp p3491)
  have n785 : ¬ m.v 101 ≤ m.v 302 := (fun tmp => neg_trans p3485 tmp n2722)
  have p790 : m.v 102 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p711 p3485 tmp)
  have n494 : ¬ m.v 37 ≤ m.v 302 := (fun tmp => neg_trans p147 tmp n785)
  have n488 : ¬ 1 < m.q 814 := (fun tmp => c1683 m tmp p790)
  have n487 : ¬ m.q 302 = 1 := (fun tmp => c1033 m tmp n494)
  have p486 : m.q 302 < 1 := Classical.byContradiction (fun tmp => c1019 m tmp n488)
  have p1999 : m.v 38 = m.v 238 := Classical.byContradiction (fun tmp => c9008 m n394 n409 n439 n487 n982 n1987 tmp n2012 n2024 n2036 n2049 n2098 n2110 n2123 n2209 n2221 n2234 n3457 n3469 n3481)
  have n492 : ¬ m.v 38 ≤ m.v 302 := (fun tmp => c1028 m p486 tmp)
  have p1994 : m.v 38 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_eq_left p1999 tmp)
  exact neg_trans p1994 p984 n492

theorem c106897 (m : Model) : m.v 30 ≤ m.v 302 → ¬ m.v 30 = m.v 302 → ¬ m.v 29 = m.v 302 → ¬ m.v 28 = m.v 302 → ¬ m.v 38 = m.v 238 → ¬ m.v 37 = m.v 230 → ¬ m.v 37 = m.v 238 → ¬ m.v 38 = m.v 229 → ¬ m.v 29 = m.v 38 → ¬ m.v 30 = m.v 229 → ¬ m.v 46 = m.v 230 → ¬ m.v 46 = m.v 229 → ¬ m.v 28 = m.v 46 → ¬ m.v 28 = m.v 238 → ¬ m.v 30 ≤ m.v 38 → ¬ m.q 230 = 1 → ¬ m.v 29 = m.v 230 → ¬ m.q 229 = 1 → ¬ m.q 238 = 1 → ¬ m.q 1838 = 1 → False := by
  intro p1982 n1987 n2024 n2098 n1999 n2110 n2036 n2123 n3469 n2234 n2012 n2049 n3457 n2209 n418 n409 n2221 n394 n439 n982
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n418 tmp)
  have n491 : ¬ m.v 302 ≤ m.v 38 := (fun tmp => neg_trans p1982 tmp n418)
  have p492 : m.v 38 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p417 p1982 tmp)
  have n487 : ¬ m.q 302 = 1 := (fun tmp => c1030 m tmp n491)
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c1028 m tmp p492)
  have p3481 : m.v 30 = m.v 37 := Classical.byContradiction (fun tmp => c9008 m n394 n409 n439 n487 n982 n1987 n1999 n2012 n2024 n2036 n2049 n2098 n2110 n2123 n2209 n2221 n2234 n3457 n3469 tmp)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c1015 m tmp n486 n487)
  have p3482 : m.v 30 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_left p3481 tmp)
  have n499 : ¬ m.v 38 ≤ m.v 37 := (fun tmp => c1043 m p441 tmp)
  exact neg_trans p417 p3482 n499

theorem c106906 (m : Model) : m.v 29 = m.v 156 → ¬ m.v 37 = m.v 85 → ¬ m.v 37 = m.v 84 → m.v 166 ≤ m.v 46 → m.v 21 ≤ m.v 13 → ¬ m.v 12 = m.v 21 → ¬ m.v 21 = m.v 101 → ¬ m.v 20 = m.v 85 → ¬ m.q 85 = 1 → ¬ m.v 10 = m.v 37 → ¬ m.v 12 = m.v 85 → ¬ m.v 20 = m.v 101 → ¬ m.q 101 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 10 = m.v 101 → ¬ m.q 165 = 1 → ¬ m.v 12 = m.v 165 → ¬ m.v 10 = m.v 165 → ¬ m.q 677 = 1 → False := by
  intro p1789 n1123 n1160 p1786 p44 n2507 n1110 n1397 n35 n2495 n1767 n1147 n145 n1098 n1755 n298 n1135 n1385 n604
  have p1782 : m.outer 165 := Classical.byContradiction (fun tmp => c4453 m p1789 tmp p1786)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => c4472 m tmp p1789)
  have n1781 : ¬ m.v 84 ≤ m.v 13 := (fun tmp => c4450 m p1789 p1782 tmp)
  have n2521 : ¬ m.v 20 ≤ m.v 13 := (fun tmp => c103393 m tmp n1781)
  have n1411 : ¬ m.v 84 ≤ m.v 21 := (fun tmp => neg_trans tmp p44 n1781)
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_right tmp n2521)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_right tmp n1411)
  exact c101086 m n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 n2519

theorem c106907 (m : Model) : m.v 21 ≤ m.v 156 → ¬ m.v 101 = m.v 156 → ¬ m.v 101 = m.v 157 → ¬ m.v 21 ≤ m.v 93 → ¬ m.v 21 ≤ m.v 85 → ¬ m.v 84 = m.v 157 → ¬ m.v 84 = m.v 93 → m.v 156 ≤ m.v 92 → ¬ m.v 92 = m.v 157 → ¬ m.v 83 = m.v 101 → ¬ m.q 668 = 1 → ¬ m.q 669 = 1 → ¬ m.v 83 = m.v 229 → ¬ m.v 83 = m.v 165 → ¬ m.v 93 = m.v 165 → ¬ m.v 92 = m.v 165 → ¬ m.v 84 = m.v 229 → ¬ m.v 85 = m.v 229 → ¬ m.q 677 = 1 → ¬ m.q 1253 = 1 → ¬ m.q 741 = 1 → False := by
  intro p2005 n2418 n2381 n1067 n39 n2738 n3108 p549 n2516 n3096 n548 n562 n2504 n2726 n2368 n2405 n2393 n2356 n604 n838 n688
  have n2746 : ¬ m.v 156 ≤ m.v 85 := (fun tmp => neg_trans p2005 tmp n39)
  have n2524 : ¬ m.v 156 ≤ m.v 93 := (fun tmp => neg_trans p2005 tmp n1067)
  have n2751 : ¬ m.v 85 = m.v 156 := (fun tmp => neg_eq_right tmp n2746)
  have n3116 : ¬ m.v 92 ≤ m.v 85 := (fun tmp => neg_trans p549 tmp n2746)
  have n2529 : ¬ m.v 93 = m.v 156 := (fun tmp => neg_eq_right tmp n2524)
  have p3121 : m.v 85 = m.v 92 := Classical.byContradiction (fun tmp => c9013 m n548 n562 n604 n688 n838 n2356 n2368 n2381 n2393 n2405 n2418 n2504 n2516 n2529 n2726 n2738 n2751 n3096 n3108 tmp)
  exact neg_eq_right p3121 n3116

theorem c106910 (m : Model) : m.v 13 ≤ m.v 84 → ¬ m.v 14 = m.v 20 → ¬ m.v 38 = m.v 86 → ¬ m.v 38 = m.v 84 → ¬ m.v 13 ≤ m.v 22 → ¬ m.v 22 = m.v 102 → ¬ m.v 12 = m.v 22 → ¬ m.v 14 = m.v 166 → ¬ m.v 20 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.v 10 = m.v 38 → ¬ m.v 12 = m.v 86 → ¬ m.v 20 = m.v 102 → ¬ m.q 102 = 1 → ¬ m.v 10 = m.v 102 → ¬ m.v 13 ≤ m.v 14 → ¬ m.q 166 = 1 → ¬ m.v 12 = m.v 166 → ¬ m.v 10 = m.v 166 → ¬ m.q 678 = 1 → False := by
  intro p1780 n2556 n1124 n1197 n2619 n1111 n2544 n1099 n1434 n51 n2532 n1804 n1184 n160 n1792 n205 n314 n1172 n1422 n618
  have n1818 : ¬ m.v 84 ≤ m.v 14 := (fun tmp => neg_trans p1780 tmp n205)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1780 tmp n2619)
  have n1816 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_right tmp n1818)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  exact c101087 m n51 n160 n314 n618 n1099 n1111 n1124 n1172 n1184 n1197 n1422 n1434 n1446 n1792 n1804 n1816 n2532 n2544 n2556

theorem c106912 (m : Model) : m.v 14 ≤ m.v 84 → ¬ m.v 14 = m.v 19 → ¬ m.v 30 = m.v 86 → ¬ m.v 30 = m.v 83 → ¬ m.v 22 = m.v 94 → ¬ m.v 14 = m.v 158 → ¬ m.v 14 ≤ m.v 22 → ¬ m.v 83 ≤ m.v 84 → ¬ m.v 19 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.v 11 = m.v 22 → ¬ m.v 11 = m.v 86 → ¬ m.v 19 = m.v 94 → ¬ m.q 94 = 1 → ¬ m.v 10 = m.v 94 → ¬ m.q 670 = 1 → ¬ m.v 10 = m.v 30 → ¬ m.q 158 = 1 → ¬ m.v 11 = m.v 158 → ¬ m.v 10 = m.v 158 → False := by
  intro p1817 n2445 n1087 n1187 n1074 n1062 n61 n560 n1323 n51 n2433 n1693 n1175 n113 n1681 n576 n2421 n268 n1163 n1311
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n560 tmp)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1817 tmp n61)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => neg_trans tmp p1817 n560)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans p559 tmp n1448)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  exact c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 n1705 n2421 n2433 n2445

theorem c106913 (m : Model) : m.v 22 = m.v 84 → m.v 30 ≤ m.v 92 → m.v 101 ≤ m.v 46 → False := by
  intro p1446 p1450 p1453
  have n1449 : ¬ m.outer 102 := (fun tmp => c3632 m p1446 tmp p1450)
  exact c3635 m p1446 n1449 p1453

theorem c106914 (m : Model) : ¬ m.v 13 ≤ m.v 20 → ¬ m.v 13 = m.v 92 → ¬ m.v 13 = m.v 84 → ¬ m.v 37 = m.v 92 → ¬ m.v 37 = m.v 85 → ¬ m.v 37 = m.v 84 → ¬ m.v 37 = m.v 93 → ¬ m.v 12 = m.v 21 → ¬ m.v 21 = m.v 101 → ¬ m.v 20 = m.v 85 → ¬ m.q 85 = 1 → ¬ m.v 12 = m.v 29 → ¬ m.v 11 = m.v 37 → ¬ m.v 10 = m.v 37 → ¬ m.v 29 = m.v 101 → ¬ m.v 12 = m.v 85 → ¬ m.v 28 = m.v 93 → ¬ m.v 12 = m.v 93 → ¬ m.q 93 = 1 → ¬ m.v 28 = m.v 101 → ¬ m.v 20 = m.v 101 → ¬ m.q 101 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 13 = m.v 229 → ¬ m.v 11 = m.v 101 → ¬ m.v 10 = m.v 101 → ¬ m.q 165 = 1 → ¬ m.v 12 = m.v 165 → ¬ m.v 10 = m.v 165 → ¬ m.v 12 = m.v 229 → ¬ m.v 11 = m.v 229 → ¬ m.q 677 = 1 → ¬ m.q 229 = 1 → ¬ m.q 741 = 1 → False := by
  intro n2520 n2001 n1779 n1308 n1123 n1160 n1271 n2507 n1110 n1397 n35 n2729 n2717 n2495 n1258 n1767 n1406 n1989 n97 n1295 n1147 n145 n1098 n1246 n1977 n1755 n298 n1135 n1385 n1283 n1394 n604 n394 n688
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_left tmp n2520)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c101864 m tmp n2520)
  have p1409 : m.v 21 = m.v 84 := Classical.byContradiction (fun tmp => c101086 m n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 tmp n1755 n1767 n1779 n2495 n2507 n2519)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => c3572 m p1409 tmp)
  exact c101089 m n97 n145 n394 n688 n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 n1419 n1977 n1989 n2001 n2717 n2729 n2741

theorem c106915 (m : Model) : ¬ m.v 20 ≤ m.v 14 → ¬ m.v 22 = m.v 84 → ¬ m.v 38 = m.v 86 → ¬ m.v 30 = m.v 86 → ¬ m.v 30 = m.v 83 → ¬ m.v 38 = m.v 84 → ¬ m.v 22 = m.v 94 → ¬ m.v 14 = m.v 158 → ¬ m.v 14 ≤ m.v 22 → ¬ m.v 22 = m.v 102 → ¬ m.v 83 ≤ m.v 84 → ¬ m.v 12 = m.v 22 → ¬ m.v 14 = m.v 166 → ¬ m.v 20 = m.v 86 → ¬ m.v 19 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.v 10 = m.v 38 → ¬ m.v 11 = m.v 22 → ¬ m.v 12 = m.v 86 → ¬ m.v 11 = m.v 86 → ¬ m.v 19 = m.v 94 → ¬ m.q 94 = 1 → ¬ m.v 10 = m.v 94 → ¬ m.v 20 = m.v 102 → ¬ m.q 102 = 1 → ¬ m.v 10 = m.v 102 → ¬ m.q 670 = 1 → ¬ m.v 10 = m.v 30 → ¬ m.q 158 = 1 → ¬ m.v 11 = m.v 158 → ¬ m.v 10 = m.v 158 → ¬ m.q 166 = 1 → ¬ m.v 12 = m.v 166 → ¬ m.v 10 = m.v 166 → ¬ m.q 678 = 1 → False := by
  intro n2558 n1446 n1124 n1087 n1187 n1197 n1074 n1062 n61 n1111 n560 n2544 n1099 n1434 n1323 n51 n2532 n2433 n1804 n1693 n1175 n113 n1681 n1184 n160 n1792 n576 n2421 n268 n1163 n1311 n314 n1172 n1422 n618
  have n2556 : ¬ m.v 14 = m.v 20 := (fun tmp => neg_eq_right tmp n2558)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c102283 m tmp n2558)
  have p1816 : m.v 14 = m.v 84 := Classical.byContradiction (fun tmp => c101087 m n51 n160 n314 n618 n1099 n1111 n1124 n1172 n1184 n1197 n1422 n1434 n1446 n1792 n1804 tmp n2532 n2544 n2556)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1817 : m.v 14 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1816 tmp)
  exact c106912 m p1817 n2445 n1087 n1187 n1074 n1062 n61 n560 n1323 n51 n2433 n1693 n1175 n113 n1681 n576 n2421 n268 n1163 n1311

theorem c106919 (m : Model) : m.v 21 = m.v 84 → m.v 29 ≤ m.v 92 → m.v 102 ≤ m.v 46 → False := by
  intro p1409 p1413 p1416
  have p1412 : m.outer 101 := Classical.byContradiction (fun tmp => c3545 m p1409 tmp p1416)
  exact c3542 m p1409 p1412 p1413

theorem c106921 (m : Model) : ¬ m.v 37 ≤ m.v 156 → ¬ m.v 23 = m.v 28 → m.v 37 ≤ m.v 23 → m.v 37 ≤ m.v 31 → m.v 37 ≤ m.v 39 → ¬ m.v 31 = m.v 167 → ¬ m.v 23 = m.v 231 → ¬ m.v 20 = m.v 31 → ¬ m.v 19 = m.v 39 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.q 159 = 1 → ¬ m.v 28 = m.v 167 → ¬ m.q 167 = 1 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 231 → ¬ m.v 19 = m.v 231 → ¬ m.q 231 = 1 → m.v 159 ≤ m.v 156 → ¬ m.q 1255 = 1 → False := by
  intro n1672 n3185 p3372 p3520 p515 n1630 n1618 n3173 n3161 n1850 n2072 n283 n1739 n330 n2060 n1727 n1838 n424 p877 n866
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => neg_trans p515 tmp n1672)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans p3520 tmp n1672)
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => neg_trans p3372 tmp n1672)
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => neg_eq_left tmp n1746)
  have n1639 : ¬ m.v 39 ≤ m.v 159 := (fun tmp => neg_trans tmp p877 n1746)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  have p1643 : m.v 39 = m.v 159 := Classical.byContradiction (fun tmp => c101094 m n283 n330 n424 n866 n1618 n1630 tmp n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185)
  exact neg_eq_left p1643 n1639

theorem c106923 (m : Model) : m.v 13 = m.v 83 → m.v 158 ≤ m.v 46 → m.v 37 ≤ m.v 156 → False := by
  intro p1668 p1675 p1672
  have p1671 : m.outer 157 := Classical.byContradiction (fun tmp => c4175 m p1668 tmp p1675)
  exact c4172 m p1668 p1671 p1672

theorem c106936 (m : Model) : m.v 21 ≤ m.v 84 → ¬ m.v 15 = m.v 19 → ¬ m.v 13 = m.v 19 → ¬ m.v 20 ≤ m.v 14 → ¬ m.v 38 = m.v 86 → ¬ m.v 38 = m.v 84 → ¬ m.v 22 = m.v 94 → ¬ m.v 21 = m.v 93 → ¬ m.v 14 = m.v 158 → ¬ m.v 13 = m.v 157 → ¬ m.v 23 = m.v 95 → ¬ m.v 14 ≤ m.v 22 → ¬ m.v 22 = m.v 102 → ¬ m.q 85 = 1 → ¬ m.v 83 ≤ m.v 84 → ¬ m.v 15 = m.v 159 → ¬ m.v 12 = m.v 22 → ¬ m.v 21 ≤ m.v 29 → ¬ m.v 14 = m.v 166 → ¬ m.v 19 = m.v 85 → ¬ m.v 19 = m.v 93 → ¬ m.q 93 = 1 → ¬ m.v 20 = m.v 86 → ¬ m.v 19 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.q 669 = 1 → ¬ m.v 10 = m.v 38 → ¬ m.v 21 ≤ m.v 30 → ¬ m.v 21 ≤ m.v 31 → ¬ m.v 11 = m.v 22 → ¬ m.q 157 = 1 → ¬ m.v 12 = m.v 86 → ¬ m.v 11 = m.v 86 → ¬ m.v 11 = m.v 157 → ¬ m.v 11 = m.v 85 → ¬ m.v 10 = m.v 93 → ¬ m.v 10 = m.v 157 → ¬ m.v 19 = m.v 94 → ¬ m.q 94 = 1 → ¬ m.v 10 = m.v 94 → ¬ m.v 20 = m.v 102 → ¬ m.q 102 = 1 → ¬ m.v 10 = m.v 102 → ¬ m.q 670 = 1 → ¬ m.v 19 = m.v 87 → ¬ m.q 87 = 1 → ¬ m.v 10 = m.v 30 → ¬ m.v 11 = m.v 23 → ¬ m.v 11 = m.v 21 → ¬ m.v 10 = m.v 29 → ¬ m.v 10 = m.v 31 → ¬ m.q 158 = 1 → ¬ m.v 11 = m.v 158 → ¬ m.v 10 = m.v 158 → ¬ m.q 166 = 1 → ¬ m.v 12 = m.v 166 → ¬ m.v 10 = m.v 166 → ¬ m.v 11 = m.v 87 → ¬ m.v 19 = m.v 95 → ¬ m.q 95 = 1 → ¬ m.v 10 = m.v 95 → ¬ m.q 678 = 1 → ¬ m.q 671 = 1 → ¬ m.v 21 ≤ m.v 22 → ¬ m.v 13 ≤ m.v 15 → ¬ m.q 159 = 1 → ¬ m.v 11 = m.v 159 → ¬ m.v 10 = m.v 159 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p1410 n2482 n2408 n2558 n1124 n1197 n1074 n1073 n1062 n1061 n1075 n61 n1111 n35 n560 n1063 n2544 n262 n1099 n1286 n1138 n97 n1434 n1323 n51 n562 n2532 n3211 n3248 n2433 n253 n1804 n1693 n1126 n1656 n1644 n1274 n1175 n113 n1681 n1184 n160 n1792 n576 n1360 n67 n2421 n2470 n2396 n2384 n2458 n268 n1163 n1311 n314 n1172 n1422 n1730 n1212 n129 n1718 n618 n590 n360 n221 n283 n1200 n1348 n376
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n560 tmp)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1410 tmp n360)
  have n1485 : ¬ m.v 84 ≤ m.v 23 := (fun tmp => neg_trans p1410 tmp n376)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p1410 p559 tmp)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => neg_trans tmp p1410 n560)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have n1374 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans p559 tmp n1485)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans p1299 tmp n262)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1299 tmp n3211)
  have n1226 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => neg_trans p1299 tmp n3248)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have n1372 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1374)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1224 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1226)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c106915 m n2558 n1446 n1124 tmp n1187 n1197 n1074 n1062 n61 n1111 n560 n2544 n1099 n1434 n1323 n51 n2532 n2433 n1804 n1693 n1175 n113 n1681 n1184 n160 n1792 n576 n2421 n268 n1163 n1311 n314 n1172 n1422 n618)
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c2765 m tmp p1087)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2767 m p1087 tmp)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c101083 m n35 n97 n253 n562 n1061 n1073 n1086 n1126 n1138 n1150 n1274 n1286 n1298 n1644 n1656 tmp n2384 n2396 n2408)
  have p1742 : m.v 15 = m.v 83 := Classical.byContradiction (fun tmp => c101085 m n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 tmp n2458 n2470 n2482)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1668 tmp)
  have p1744 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p1742 tmp)
  exact neg_trans p1669 p1744 n221

theorem c106937 (m : Model) : ¬ m.v 20 ≤ m.v 14 → ¬ m.v 37 = m.v 93 → ¬ m.v 37 = m.v 85 → ¬ m.v 37 = m.v 84 → ¬ m.v 37 = m.v 92 → ¬ m.v 38 = m.v 86 → ¬ m.v 38 = m.v 84 → ¬ m.v 13 = m.v 92 → m.v 102 ≤ m.v 46 → ¬ m.v 22 = m.v 94 → ¬ m.v 21 = m.v 93 → ¬ m.v 14 = m.v 158 → ¬ m.v 13 = m.v 157 → ¬ m.v 12 = m.v 21 → ¬ m.v 23 = m.v 95 → ¬ m.v 14 ≤ m.v 22 → ¬ m.v 22 = m.v 102 → ¬ m.v 21 = m.v 101 → ¬ m.v 20 = m.v 85 → ¬ m.q 85 = 1 → ¬ m.v 83 ≤ m.v 84 → ¬ m.v 15 = m.v 159 → ¬ m.v 12 = m.v 29 → ¬ m.v 11 = m.v 37 → ¬ m.v 10 = m.v 37 → ¬ m.v 29 = m.v 101 → ¬ m.v 12 = m.v 22 → ¬ m.v 21 ≤ m.v 29 → ¬ m.v 14 = m.v 166 → ¬ m.v 19 = m.v 85 → ¬ m.v 12 = m.v 85 → ¬ m.v 28 = m.v 93 → ¬ m.v 19 = m.v 93 → ¬ m.v 12 = m.v 93 → ¬ m.q 93 = 1 → ¬ m.v 28 = m.v 101 → ¬ m.v 20 = m.v 101 → ¬ m.q 101 = 1 → ¬ m.v 20 = m.v 86 → ¬ m.v 19 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.q 669 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 10 = m.v 38 → ¬ m.v 21 ≤ m.v 30 → ¬ m.v 21 ≤ m.v 31 → ¬ m.v 13 = m.v 229 → ¬ m.v 11 = m.v 22 → ¬ m.q 157 = 1 → ¬ m.v 12 = m.v 86 → ¬ m.v 11 = m.v 86 → ¬ m.v 11 = m.v 157 → ¬ m.v 11 = m.v 85 → ¬ m.v 11 = m.v 101 → ¬ m.v 10 = m.v 93 → ¬ m.v 10 = m.v 101 → ¬ m.v 10 = m.v 157 → ¬ m.v 19 = m.v 94 → ¬ m.q 94 = 1 → ¬ m.v 10 = m.v 94 → ¬ m.v 20 = m.v 102 → ¬ m.q 102 = 1 → ¬ m.v 10 = m.v 102 → ¬ m.q 670 = 1 → ¬ m.v 19 = m.v 87 → ¬ m.q 87 = 1 → ¬ m.v 10 = m.v 30 → ¬ m.v 13 ≤ m.v 14 → ¬ m.v 11 = m.v 23 → ¬ m.v 11 = m.v 21 → ¬ m.v 10 = m.v 29 → ¬ m.v 10 = m.v 31 → ¬ m.q 158 = 1 → ¬ m.v 11 = m.v 158 → ¬ m.v 10 = m.v 158 → ¬ m.q 166 = 1 → ¬ m.q 165 = 1 → ¬ m.v 12 = m.v 166 → ¬ m.v 12 = m.v 165 → ¬ m.v 10 = m.v 165 → ¬ m.v 10 = m.v 166 → ¬ m.v 11 = m.v 87 → ¬ m.v 12 = m.v 229 → ¬ m.v 11 = m.v 229 → ¬ m.v 19 = m.v 95 → ¬ m.q 95 = 1 → ¬ m.v 10 = m.v 95 → ¬ m.q 678 = 1 → ¬ m.q 671 = 1 → ¬ m.q 677 = 1 → ¬ m.v 21 ≤ m.v 22 → ¬ m.v 13 ≤ m.v 15 → ¬ m.q 229 = 1 → ¬ m.q 159 = 1 → ¬ m.v 11 = m.v 159 → ¬ m.v 10 = m.v 159 → ¬ m.v 21 ≤ m.v 23 → ¬ m.q 741 = 1 → False := by
  intro n2558 n1271 n1123 n1160 n1308 n1124 n1197 n2001 p1416 n1074 n1073 n1062 n1061 n2507 n1075 n61 n1111 n1110 n1397 n35 n560 n1063 n2729 n2717 n2495 n1258 n2544 n262 n1099 n1286 n1767 n1406 n1138 n1989 n97 n1295 n1147 n145 n1434 n1323 n51 n562 n1098 n2532 n3211 n3248 n1246 n2433 n253 n1804 n1693 n1126 n1656 n1977 n1644 n1755 n1274 n1175 n113 n1681 n1184 n160 n1792 n576 n1360 n67 n2421 n205 n2470 n2396 n2384 n2458 n268 n1163 n1311 n314 n298 n1172 n1135 n1385 n1422 n1730 n1283 n1394 n1212 n129 n1718 n618 n590 n604 n360 n221 n394 n283 n1200 n1348 n376 n688
  have p204 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n205 tmp)
  have n2619 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => neg_trans p204 tmp n61)
  have n2556 : ¬ m.v 14 = m.v 20 := (fun tmp => neg_eq_right tmp n2558)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c106910 m tmp n2556 n1124 n1197 n2619 n1111 n2544 n1099 n1434 n51 n2532 n1804 n1184 n160 n1792 n205 n314 n1172 n1422 n618)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => c106914 m tmp n2001 n1779 n1308 n1123 n1160 n1271 n2507 n1110 n1397 n35 n2729 n2717 n2495 n1258 n1767 n1406 n1989 n97 n1295 n1147 n145 n1098 n1246 n1977 n1755 n298 n1135 n1385 n1283 n1394 n604 n394 n688)
  have n2595 : ¬ m.v 20 ≤ m.v 15 := (fun tmp => neg_trans p2520 tmp n221)
  have n2410 : ¬ m.v 19 ≤ m.v 13 := (fun tmp => c102017 m tmp p2520)
  have n2484 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c102284 m tmp n2595)
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => neg_eq_right tmp n2410)
  have n2482 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2484)
  have n1410 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => c106936 m tmp n2482 n2408 n2558 n1124 n1197 n1074 n1073 n1062 n1061 n1075 n61 n1111 n35 n560 n1063 n2544 n262 n1099 n1286 n1138 n97 n1434 n1323 n51 n562 n2532 n3211 n3248 n2433 n253 n1804 n1693 n1126 n1656 n1644 n1274 n1175 n113 n1681 n1184 n160 n1792 n576 n1360 n67 n2421 n2470 n2396 n2384 n2458 n268 n1163 n1311 n314 n1172 n1422 n1730 n1212 n129 n1718 n618 n590 n360 n221 n283 n1200 n1348 n376)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1410)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n1410 tmp)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c101086 m n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 tmp)
  have p2521 : m.v 20 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_eq_right p2519 tmp)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c102276 m p2521 tmp)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have p1419 : m.v 29 = m.v 92 := Classical.byContradiction (fun tmp => c101089 m n97 n145 n394 n688 n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 tmp n1977 n1989 n2001 n2717 n2729 n2741)
  have p1412 : m.outer 101 := Classical.byContradiction (fun tmp => c3553 m p1419 tmp p1416)
  exact c3550 m p1419 p1412 p1411

theorem c106938 (m : Model) : ¬ m.v 37 = m.v 93 → ¬ m.v 37 = m.v 85 → ¬ m.q 741 = 1 → ¬ m.v 37 = m.v 84 → ¬ m.v 37 = m.v 92 → ¬ m.v 38 = m.v 86 → ¬ m.v 38 = m.v 84 → ¬ m.v 13 = m.v 92 → m.v 102 ≤ m.v 46 → ¬ m.v 22 = m.v 94 → ¬ m.v 21 = m.v 93 → ¬ m.v 14 = m.v 158 → ¬ m.v 13 = m.v 157 → ¬ m.v 12 = m.v 21 → ¬ m.v 23 = m.v 95 → ¬ m.v 14 ≤ m.v 22 → ¬ m.v 22 = m.v 102 → ¬ m.v 21 = m.v 101 → ¬ m.v 20 = m.v 85 → ¬ m.q 85 = 1 → ¬ m.v 83 ≤ m.v 84 → ¬ m.v 15 = m.v 159 → ¬ m.v 12 = m.v 29 → ¬ m.v 11 = m.v 37 → ¬ m.v 10 = m.v 37 → ¬ m.v 29 = m.v 101 → ¬ m.v 12 = m.v 22 → ¬ m.v 21 ≤ m.v 29 → ¬ m.v 14 = m.v 166 → ¬ m.v 19 = m.v 85 → ¬ m.v 12 = m.v 85 → ¬ m.v 28 = m.v 93 → ¬ m.v 19 = m.v 93 → ¬ m.v 12 = m.v 93 → ¬ m.q 93 = 1 → ¬ m.v 28 = m.v 101 → ¬ m.v 20 = m.v 101 → ¬ m.q 101 = 1 → ¬ m.v 20 = m.v 86 → ¬ m.v 19 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.q 669 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 10 = m.v 38 → ¬ m.v 21 ≤ m.v 30 → ¬ m.v 21 ≤ m.v 31 → ¬ m.v 13 = m.v 229 → ¬ m.v 11 = m.v 22 → ¬ m.q 157 = 1 → ¬ m.v 12 = m.v 86 → ¬ m.v 11 = m.v 86 → ¬ m.v 11 = m.v 157 → ¬ m.v 11 = m.v 85 → ¬ m.v 11 = m.v 101 → ¬ m.v 10 = m.v 93 → ¬ m.v 10 = m.v 101 → ¬ m.v 10 = m.v 157 → ¬ m.v 19 = m.v 94 → ¬ m.q 94 = 1 → ¬ m.v 10 = m.v 94 → ¬ m.v 20 = m.v 102 → ¬ m.q 102 = 1 → ¬ m.v 10 = m.v 102 → ¬ m.q 670 = 1 → ¬ m.v 19 = m.v 87 → ¬ m.q 87 = 1 → ¬ m.v 10 = m.v 30 → ¬ m.v 13 ≤ m.v 14 → ¬ m.v 11 = m.v 23 → ¬ m.v 11 = m.v 21 → ¬ m.v 10 = m.v 29 → ¬ m.v 10 = m.v 31 → ¬ m.q 158 = 1 → ¬ m.v 11 = m.v 158 → ¬ m.v 10 = m.v 158 → ¬ m.q 166 = 1 → ¬ m.q 165 = 1 → ¬ m.v 12 = m.v 166 → ¬ m.v 12 = m.v 165 → ¬ m.v 10 = m.v 165 → ¬ m.v 10 = m.v 166 → ¬ m.v 11 = m.v 87 → ¬ m.v 12 = m.v 229 → ¬ m.v 11 = m.v 229 → ¬ m.v 19 = m.v 95 → ¬ m.q 95 = 1 → ¬ m.v 10 = m.v 95 → ¬ m.q 678 = 1 → ¬ m.q 671 = 1 → ¬ m.q 677 = 1 → ¬ m.v 21 ≤ m.v 22 → ¬ m.v 13 ≤ m.v 15 → ¬ m.q 229 = 1 → ¬ m.q 159 = 1 → ¬ m.v 11 = m.v 159 → ¬ m.v 10 = m.v 159 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro n1271 n1123 n688 n1160 n1308 n1124 n1197 n2001 p1416 n1074 n1073 n1062 n1061 n2507 n1075 n61 n1111 n1110 n1397 n35 n560 n1063 n2729 n2717 n2495 n1258 n2544 n262 n1099 n1286 n1767 n1406 n1138 n1989 n97 n1295 n1147 n145 n1434 n1323 n51 n562 n1098 n2532 n3211 n3248 n1246 n2433 n253 n1804 n1693 n1126 n1656 n1977 n1644 n1755 n1274 n1175 n113 n1681 n1184 n160 n1792 n576 n1360 n67 n2421 n205 n2470 n2396 n2384 n2458 n268 n1163 n1311 n314 n298 n1172 n1135 n1385 n1422 n1730 n1283 n1394 n1212 n129 n1718 n618 n590 n604 n360 n221 n394 n283 n1200 n1348 n376
  have p2558 : m.v 20 ≤ m.v 14 := Classical.byContradiction (fun tmp => c106937 m tmp n1271 n1123 n1160 n1308 n1124 n1197 n2001 p1416 n1074 n1073 n1062 n1061 n2507 n1075 n61 n1111 n1110 n1397 n35 n560 n1063 n2729 n2717 n2495 n1258 n2544 n262 n1099 n1286 n1767 n1406 n1138 n1989 n97 n1295 n1147 n145 n1434 n1323 n51 n562 n1098 n2532 n3211 n3248 n1246 n2433 n253 n1804 n1693 n1126 n1656 n1977 n1644 n1755 n1274 n1175 n113 n1681 n1184 n160 n1792 n576 n1360 n67 n2421 n205 n2470 n2396 n2384 n2458 n268 n1163 n1311 n314 n298 n1172 n1135 n1385 n1422 n1730 n1283 n1394 n1212 n129 n1718 n618 n590 n604 n360 n221 n394 n283 n1200 n1348 n376 n688)
  have n2520 : ¬ m.v 13 ≤ m.v 20 := (fun tmp => neg_trans tmp p2558 n205)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c101871 m tmp n2520)
  have p1779 : m.v 13 = m.v 84 := Classical.byContradiction (fun tmp => c106914 m n2520 n2001 tmp n1308 n1123 n1160 n1271 n2507 n1110 n1397 n35 n2729 n2717 n2495 n1258 n1767 n1406 n1989 n97 n1295 n1147 n145 n1098 n1246 n1977 n1755 n298 n1135 n1385 n1283 n1394 n604 n394 n688)
  exact neg_eq_left p1779 n1780

theorem c106940 (m : Model) : m.v 14 = m.v 20 → m.v 94 ≤ m.v 156 → m.v 165 ≤ m.v 110 → False := by
  intro p2556 p2560 p2563
  have p2559 : m.outer 678 := Classical.byContradiction (fun tmp => c6335 m p2556 tmp p2563)
  exact c6332 m p2556 p2559 p2560

theorem c106942 (m : Model) : m.v 13 = m.v 19 → m.v 159 ≤ m.v 111 → m.v 101 ≤ m.v 156 → False := by
  intro p2408 p2417 p2412
  have n2411 : ¬ m.outer 669 := (fun tmp => c5972 m p2408 tmp p2412)
  exact c5977 m p2408 n2411 p2417

theorem c106944 (m : Model) : m.v 21 = m.v 83 → m.v 95 ≤ m.v 47 → m.v 37 ≤ m.v 92 → False := by
  intro p1298 p1307 p1302
  have n1301 : ¬ m.outer 93 := (fun tmp => c3272 m p1298 tmp p1302)
  exact c3277 m p1298 n1301 p1307

theorem c106945 (m : Model) : m.v 13 = m.v 83 → m.v 37 ≤ m.v 156 → m.v 159 ≤ m.v 47 → False := by
  intro p1668 p1672 p1677
  have n1671 : ¬ m.outer 157 := (fun tmp => c4172 m p1668 tmp p1672)
  exact c4177 m p1668 n1671 p1677

theorem c106952 (m : Model) : m.v 23 = m.v 28 → ¬ m.v 39 = m.v 95 → m.v 87 ≤ m.v 31 → m.v 87 ≤ m.v 39 → ¬ m.v 15 ≤ m.v 23 → ¬ m.v 31 = m.v 103 → ¬ m.v 15 = m.v 231 → ¬ m.v 12 = m.v 31 → ¬ m.v 11 = m.v 39 → m.v 229 ≤ m.v 175 → ¬ m.v 28 = m.v 95 → ¬ m.v 12 = m.v 95 → ¬ m.q 95 = 1 → ¬ m.v 28 = m.v 103 → ¬ m.q 103 = 1 → ¬ m.v 11 = m.v 103 → ¬ m.v 12 = m.v 231 → ¬ m.v 11 = m.v 231 → ¬ m.q 231 = 1 → ¬ m.q 743 = 1 → False := by
  intro p3185 n1273 p1085 p1122 n76 n1260 n1248 n2803 n2791 p3192 n1480 n2063 n129 n1369 n176 n2051 n1357 n1468 n424 n718
  have p3187 : m.v 28 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_eq_right p3185 tmp)
  have p3188 : m.outer 1255 := Classical.byContradiction (fun tmp => c7865 m p3185 tmp p3192)
  have n2816 : ¬ m.v 15 ≤ m.v 28 := (fun tmp => neg_trans tmp p3187 n76)
  have n3189 : ¬ m.v 87 ≤ m.v 92 := (fun tmp => c7862 m p3185 p3188 tmp)
  have n2815 : ¬ m.v 15 = m.v 28 := (fun tmp => neg_eq_left tmp n2816)
  have n2076 : ¬ m.v 15 ≤ m.v 92 := (fun tmp => c101943 m tmp n2816)
  have n1487 : ¬ m.v 31 ≤ m.v 92 := (fun tmp => neg_trans p1085 tmp n3189)
  have n1376 : ¬ m.v 39 ≤ m.v 92 := (fun tmp => neg_trans p1122 tmp n3189)
  have n2075 : ¬ m.v 15 = m.v 92 := (fun tmp => neg_eq_left tmp n2076)
  have n1493 : ¬ m.v 31 = m.v 92 := (fun tmp => neg_eq_left tmp n1487)
  have n1382 : ¬ m.v 39 = m.v 92 := (fun tmp => neg_eq_left tmp n1376)
  exact c101091 m n129 n176 n424 n718 n1248 n1260 n1273 n1357 n1369 n1382 n1468 n1480 n1493 n2051 n2063 n2075 n2791 n2803 n2815

theorem c106954 (m : Model) : m.v 156 ≤ m.v 37 → ¬ m.v 39 ≤ m.v 37 → ¬ m.v 31 ≤ m.v 37 → ¬ m.v 23 ≤ m.v 37 → ¬ m.v 23 = m.v 28 → ¬ m.v 39 = m.v 159 → ¬ m.v 31 = m.v 167 → ¬ m.v 23 = m.v 231 → ¬ m.v 20 = m.v 31 → ¬ m.v 19 = m.v 39 → ¬ m.v 28 = m.v 159 → ¬ m.v 20 = m.v 159 → ¬ m.q 159 = 1 → ¬ m.v 28 = m.v 167 → ¬ m.q 167 = 1 → ¬ m.v 19 = m.v 167 → ¬ m.v 20 = m.v 231 → ¬ m.v 19 = m.v 231 → ¬ m.q 231 = 1 → ¬ m.q 1255 = 1 → False := by
  intro p1673 n514 n3519 n3371 n3185 n1643 n1630 n1618 n3173 n3161 n1850 n2072 n283 n1739 n330 n2060 n1727 n1838 n424 n866
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => neg_trans tmp p1673 n3371)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans tmp p1673 n3519)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => neg_trans tmp p1673 n514)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => neg_eq_left tmp n1746)
  exact c101094 m n283 n330 n424 n866 n1618 n1630 n1643 n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185

theorem c106957 (m : Model) : m.v 37 = m.v 157 → m.v 83 ≤ m.v 12 → m.v 158 ≤ m.v 38 → False := by
  intro p1641 p1633 p1638
  have p1634 : m.outer 156 := Classical.byContradiction (fun tmp => c4093 m p1641 tmp p1638)
  exact c4090 m p1641 p1634 p1633

theorem c106958 (m : Model) : ¬ m.v 83 ≤ m.v 15 → ¬ m.v 15 = m.v 19 → ¬ m.v 31 = m.v 87 → ¬ m.v 31 = m.v 83 → ¬ 1 < m.q 1263 → False := by
  intro n1744 n2482 n1088 n1224 n749
  have n456 : ¬ 1 < m.q 751 := (fun tmp => c1594 m tmp n749)
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c954 m tmp n456)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c758 m tmp n364)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c424 m tmp n208)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c362 m tmp n178)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c692 m tmp n208)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans p291 tmp n133)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c264 m tmp n131)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c146 m p66 tmp)
  have p75 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n76 tmp)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have n363 : ¬ 1 < m.q 687 := (fun tmp => c1400 m tmp n456)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1338 m tmp n363)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1239 m tmp n331)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans tmp p591 n135)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1337 m tmp n363)
  have n644 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c1360 m p631 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c103377 m tmp n644)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n74 : ¬ m.v 10 ≤ m.v 87 := (fun tmp => c103289 m tmp n644)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c143 m tmp n74)
  have p659 : m.q 687 < 1 := Classical.byContradiction (fun tmp => c1399 m tmp n456)
  have n662 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c1404 m p659 tmp)
  have p747 : m.q 751 < 1 := Classical.byContradiction (fun tmp => c1593 m tmp n749)
  have n759 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c1616 m p747 tmp)
  have p758 : m.v 111 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n759 tmp)
  have n2475 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans p758 tmp n662)
  have p2476 : m.v 175 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n2475 tmp)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => c6127 m tmp p2476)
  have n670 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c1420 m p659 tmp)
  have n751 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c1600 m p747 tmp)
  have p750 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n751 tmp)
  have n2463 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans tmp p750 n670)
  have p2464 : m.v 239 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n2463 tmp)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => c6101 m tmp p2464)
  have p865 : m.q 1255 < 1 := Classical.byContradiction (fun tmp => c1847 m tmp n749)
  have n876 : ¬ m.v 156 ≤ m.v 167 := (fun tmp => c1866 m p865 tmp)
  have p875 : m.v 167 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n876 tmp)
  have p1734 : m.v 167 ≤ m.v 28 := Classical.byContradiction (fun tmp => c104543 m p875 tmp)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => c4326 m tmp p1734)
  have p717 : m.q 743 < 1 := Classical.byContradiction (fun tmp => c1529 m tmp n456)
  have n731 : ¬ m.v 92 ≤ m.v 95 := (fun tmp => c1552 m p717 tmp)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103648 m tmp n731)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c103587 m tmp n731)
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c275 m tmp n137)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c103560 m tmp n731)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1238 m p589 tmp)
  have n878 : ¬ m.v 156 ≤ m.v 159 := (fun tmp => c1870 m p865 tmp)
  have n290 : ¬ m.v 19 ≤ m.v 159 := (fun tmp => c104201 m tmp n878)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c599 m tmp n290)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c104149 m tmp n878)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c104122 m tmp n878)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have n1742 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1744)
  have n1374 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans tmp p75 n1744)
  have p1372 : m.v 23 = m.v 83 := Classical.byContradiction (fun tmp => c101085 m n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 tmp n1718 n1730 n1742 n2458 n2470 n2482)
  exact neg_eq_right p1372 n1374


end RectangularCircumradii.Signed.GPEight
