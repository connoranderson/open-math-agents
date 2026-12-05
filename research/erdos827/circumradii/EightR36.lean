import EightR35

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c107688 (m : Model) : ¬ m.v 39 = m.v 87 → ¬ m.v 39 = m.v 84 → ¬ m.hi 183 → False := by
  intro n985 n1094 n194
  have p835 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107332 m tmp)
  have p848 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107391 m tmp)
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107330 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c107671 m tmp n194)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have n1788 : ¬ m.v 15 ≤ m.v 85 := (fun tmp => neg_trans p1604 tmp n500)
  have n1787 : ¬ m.v 15 = m.v 85 := (fun tmp => neg_eq_left tmp n1788)
  have n207 : ¬ m.hi 668 := (fun tmp => c107670 m tmp n194)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have n1714 : ¬ m.v 15 ≤ m.v 84 := (fun tmp => neg_trans p1604 tmp n488)
  have n1713 : ¬ m.v 15 = m.v 84 := (fun tmp => neg_eq_left tmp n1714)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n296 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c310 m n153 tmp)
  have p295 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have n968 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans p295 tmp n156)
  have n972 : ¬ m.v 23 = m.v 103 := (fun tmp => neg_eq_left tmp n968)
  have n166 : ¬ m.v 12 ≤ m.v 15 := (fun tmp => c169 m n113 tmp)
  have n1702 : ¬ m.v 12 ≤ m.v 87 := (fun tmp => c100731 m tmp n166)
  have n1701 : ¬ m.v 12 = m.v 87 := (fun tmp => neg_eq_left tmp n1702)
  have n158 : ¬ m.v 15 ≤ m.v 103 := (fun tmp => c161 m n113 tmp)
  have n1690 : ¬ m.v 10 ≤ m.v 103 := (fun tmp => c101274 m tmp n158)
  have n1689 : ¬ m.v 10 = m.v 103 := (fun tmp => neg_eq_left tmp n1690)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have n1005 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans p323 tmp n183)
  have n1009 : ¬ m.v 23 = m.v 111 := (fun tmp => neg_eq_left tmp n1005)
  have n300 : ¬ m.v 20 ≤ m.v 23 := (fun tmp => c314 m n153 tmp)
  have n2442 : ¬ m.v 12 ≤ m.v 23 := (fun tmp => c101881 m tmp n300)
  have n2441 : ¬ m.v 12 = m.v 23 := (fun tmp => neg_eq_left tmp n2442)
  have n1332 : ¬ m.v 20 ≤ m.v 87 := (fun tmp => c101991 m tmp n300)
  have n1331 : ¬ m.v 20 = m.v 87 := (fun tmp => neg_eq_left tmp n1332)
  have n2430 : ¬ m.v 10 ≤ m.v 39 := (fun tmp => c102514 m tmp n296)
  have n2429 : ¬ m.v 10 = m.v 39 := (fun tmp => neg_eq_left tmp n2430)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n193 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c197 m n154 tmp)
  have n1776 : ¬ m.v 13 ≤ m.v 87 := (fun tmp => c100950 m tmp n193)
  have n1775 : ¬ m.v 13 = m.v 87 := (fun tmp => neg_eq_left tmp n1776)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have n1764 : ¬ m.v 10 ≤ m.v 111 := (fun tmp => c101276 m tmp n185)
  have n1763 : ¬ m.v 10 = m.v 111 := (fun tmp => neg_eq_left tmp n1764)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n340 : ¬ m.v 22 ≤ m.v 55 := (fun tmp => c356 m n194 tmp)
  have p339 : m.v 55 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have p1080 : m.v 119 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p195 p339 tmp)
  have n1082 : ¬ m.v 21 = m.v 111 := (fun tmp => c1381 m tmp p1080)
  have n1081 : ¬ m.v 20 = m.v 103 := (fun tmp => c1376 m tmp p1080)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have p335 : m.v 183 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n336 tmp)
  have p1068 : m.v 183 ≤ m.v 14 := Classical.byContradiction (fun tmp => c106512 m p335 tmp)
  have n1069 : ¬ m.v 12 = m.v 167 := (fun tmp => c1350 m tmp p1068)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n1030 : ¬ m.v 15 ≤ m.v 183 := (fun tmp => c102572 m tmp n334)
  have n956 : ¬ m.v 15 ≤ m.v 167 := (fun tmp => neg_trans tmp p833 n1030)
  have n960 : ¬ m.v 15 = m.v 167 := (fun tmp => neg_eq_left tmp n956)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1320 : ¬ m.v 10 ≤ m.v 167 := (fun tmp => neg_trans tmp p833 n1431)
  have n1319 : ¬ m.v 10 = m.v 167 := (fun tmp => neg_eq_left tmp n1320)
  have n328 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c344 m n180 tmp)
  have n2516 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c102105 m tmp n328)
  have n2515 : ¬ m.v 13 = m.v 23 := (fun tmp => neg_eq_left tmp n2516)
  have n1406 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => c102212 m tmp n328)
  have n1405 : ¬ m.v 21 = m.v 87 := (fun tmp => neg_eq_left tmp n1406)
  have n2504 : ¬ m.v 10 ≤ m.v 47 := (fun tmp => c102516 m tmp n324)
  have n2503 : ¬ m.v 10 = m.v 47 := (fun tmp => neg_eq_left tmp n2504)
  have n322 : ¬ m.v 21 ≤ m.v 175 := (fun tmp => c338 m n180 tmp)
  have n1065 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => c102124 m n322 tmp)
  have n1070 : ¬ m.v 13 = m.v 175 := (fun tmp => neg_eq_left tmp n1065)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n1394 : ¬ m.v 10 ≤ m.v 175 := (fun tmp => c102525 m tmp n320)
  have n1393 : ¬ m.v 10 = m.v 175 := (fun tmp => neg_eq_left tmp n1394)
  have n993 : ¬ m.v 15 ≤ m.v 175 := (fun tmp => c102571 m tmp n320)
  have n997 : ¬ m.v 15 = m.v 175 := (fun tmp => neg_eq_left tmp n993)
  have p333 : m.v 183 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have p2199 : m.v 174 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p848 p333 tmp)
  have p2162 : m.v 166 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p835 p333 tmp)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have p205 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n206 tmp)
  have p944 : m.v 31 ≤ m.v 87 := Classical.byContradiction (fun tmp => c107679 m tmp n985 n1094 n194)
  have n1095 : ¬ m.v 47 = m.v 85 := (fun tmp => c107680 m tmp p944 n194)
  have p1454 : m.v 23 = m.v 86 := Classical.byContradiction (fun tmp => c107687 m tmp n985 n1094 n194)
  have p1455 : m.v 23 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1454 tmp)
  have p595 : m.v 87 ≤ m.v 86 := Classical.byContradiction (fun tmp => c104564 m p1455 tmp)
  have p539 : m.v 166 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p2162 p1455 tmp)
  have p563 : m.v 174 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p2199 p1455 tmp)
  have n329 : ¬ m.hi 695 := (fun tmp => c637 m tmp p595)
  have n273 : ¬ m.hi 678 := (fun tmp => c574 m tmp p539)
  have n301 : ¬ m.hi 686 := (fun tmp => c602 m tmp p563)
  have n315 : ¬ m.hi 687 := (fun tmp => c613 m tmp n329)
  have n548 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c583 m n273 tmp)
  have n572 : ¬ m.v 85 ≤ m.v 86 := (fun tmp => c611 m n301 tmp)
  have n1345 : ¬ m.v 84 ≤ m.v 23 := (fun tmp => neg_trans tmp p1455 n548)
  have n1419 : ¬ m.v 85 ≤ m.v 23 := (fun tmp => neg_trans tmp p1455 n572)
  have n1343 : ¬ m.v 23 = m.v 84 := (fun tmp => neg_eq_right tmp n1345)
  have n1417 : ¬ m.v 23 = m.v 85 := (fun tmp => neg_eq_right tmp n1419)
  have p2453 : m.v 15 = m.v 20 := Classical.byContradiction (fun tmp => c7287 m n960 n972 n985 n1069 n1081 n1094 n1319 n1331 n1343 n1689 n1701 n1713 n2429 n2441 tmp)
  have p2455 : m.v 20 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2453 tmp)
  have n2528 : ¬ m.v 15 ≤ m.v 21 := (fun tmp => neg_trans p2455 tmp n272)
  have n2527 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_left tmp n2528)
  have n2491 : ¬ m.v 14 ≤ m.v 21 := (fun tmp => neg_trans p205 tmp n2528)
  have p1022 : m.v 47 = m.v 87 := Classical.byContradiction (fun tmp => c7289 m n997 n1009 tmp n1070 n1082 n1095 n1393 n1405 n1417 n1763 n1775 n1787 n2503 n2515 n2527)
  have n2490 : ¬ m.v 14 = m.v 21 := (fun tmp => neg_eq_left tmp n2491)
  have p1018 : m.v 47 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p1022 tmp)
  exact c107684 m p1018 n315 n2490 n985 n1094 n194

theorem c107689 (m : Model) : m.v 23 ≤ m.v 86 → ¬ m.v 85 ≤ m.v 86 → m.v 39 = m.v 87 → ¬ m.hi 183 → False := by
  intro p1455 n572 p985 n194
  have p3470 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107402 m tmp)
  have p835 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107332 m tmp)
  have p848 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107391 m tmp)
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107330 m tmp)
  have p846 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107390 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have p571 : m.v 86 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n572 tmp)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c681 m tmp p635)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => neg_trans p184 tmp n658)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n193 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c197 m n154 tmp)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c100973 m tmp n193)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c101291 m tmp n185)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c102531 m tmp n324)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c100902 m n193 tmp)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have p1239 : m.v 93 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p659 p182 tmp)
  have n1238 : ¬ m.v 47 ≤ m.v 93 := (fun tmp => neg_trans p182 tmp n658)
  have n1243 : ¬ m.v 47 = m.v 93 := (fun tmp => neg_eq_left tmp n1238)
  have n660 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c710 m p396 tmp)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c105172 m tmp n660)
  have n1427 : ¬ m.v 31 = m.v 93 := (fun tmp => neg_eq_left tmp n1421)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c107587 m tmp n1243 p1239 n1427 n2737 n2725 p190 p188 p182 n1985 n1997 n2009)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n462 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c486 m p411 tmp)
  have p463 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n462)
  have p981 : m.v 39 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p985 tmp)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p155 p981 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c592 m tmp p555)
  have n560 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c597 m n287 tmp)
  have n1089 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans tmp p981 n560)
  have n1052 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans tmp p463 n1089)
  have n1057 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1052)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have p449 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n448)
  have n1015 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans tmp p449 n1089)
  have n1020 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1015)
  have n273 : ¬ m.hi 678 := (fun tmp => c571 m tmp n287)
  have n259 : ¬ m.hi 677 := (fun tmp => c556 m tmp n273)
  have n536 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c568 m n259 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have p982 : m.v 87 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_eq_right p985 tmp)
  have n1018 : ¬ m.v 47 ≤ m.v 87 := (fun tmp => neg_trans tmp p982 n444)
  have n1022 : ¬ m.v 47 = m.v 87 := (fun tmp => neg_eq_left tmp n1018)
  have n984 : ¬ m.v 38 = m.v 86 := (fun tmp => c1160 m tmp p985)
  have n983 : ¬ m.v 37 = m.v 85 := (fun tmp => c1159 m tmp p985)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have p205 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n206 tmp)
  have p1567 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p1604 p205 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c107671 m tmp n194)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have n1751 : ¬ m.v 14 ≤ m.v 85 := (fun tmp => neg_trans p1567 tmp n500)
  have n1750 : ¬ m.v 14 = m.v 85 := (fun tmp => neg_eq_left tmp n1751)
  have n1788 : ¬ m.v 15 ≤ m.v 85 := (fun tmp => neg_trans p1604 tmp n500)
  have n1787 : ¬ m.v 15 = m.v 85 := (fun tmp => neg_eq_left tmp n1788)
  have n207 : ¬ m.hi 668 := (fun tmp => c107670 m tmp n194)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have n1677 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => neg_trans p1567 tmp n488)
  have n1676 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1677)
  have n1714 : ¬ m.v 15 ≤ m.v 84 := (fun tmp => neg_trans p1604 tmp n488)
  have n1640 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c107669 m tmp n154)
  have n1639 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1640)
  have n338 : ¬ m.v 23 ≤ m.v 55 := (fun tmp => c354 m n194 tmp)
  have p337 : m.v 55 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n338 tmp)
  have p451 : m.hi 375 := Classical.byContradiction (fun tmp => c475 m p411 tmp)
  have n473 : ¬ m.v 55 ≤ m.v 46 := (fun tmp => c497 m p451 tmp)
  have n3305 : ¬ m.v 23 ≤ m.v 46 := (fun tmp => neg_trans p337 tmp n473)
  have n99 : ¬ m.hi 102 := (fun tmp => c143 m tmp n113)
  have n85 : ¬ m.hi 101 := (fun tmp => c128 m tmp n99)
  have n138 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c140 m n85 tmp)
  have n1628 : ¬ m.v 12 ≤ m.v 85 := (fun tmp => c100717 m tmp n138)
  have n1627 : ¬ m.v 12 = m.v 85 := (fun tmp => neg_eq_left tmp n1628)
  have n130 : ¬ m.v 13 ≤ m.v 101 := (fun tmp => c132 m n85 tmp)
  have n1616 : ¬ m.v 10 ≤ m.v 101 := (fun tmp => c100834 m tmp n130)
  have n1615 : ¬ m.v 10 = m.v 101 := (fun tmp => neg_eq_left tmp n1616)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n2368 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c101879 m n272 tmp)
  have n2367 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2368)
  have n1258 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => c101981 m tmp n272)
  have n1257 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1258)
  have n268 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c279 m n126 tmp)
  have n2356 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => c102070 m tmp n268)
  have n2355 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2356)
  have n152 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c155 m n99 tmp)
  have n1665 : ¬ m.v 12 ≤ m.v 86 := (fun tmp => c100724 m tmp n152)
  have n1664 : ¬ m.v 12 = m.v 86 := (fun tmp => neg_eq_left tmp n1665)
  have n144 : ¬ m.v 14 ≤ m.v 102 := (fun tmp => c147 m n99 tmp)
  have n1653 : ¬ m.v 10 ≤ m.v 102 := (fun tmp => c101054 m tmp n144)
  have n1652 : ¬ m.v 10 = m.v 102 := (fun tmp => neg_eq_left tmp n1653)
  have n296 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c310 m n153 tmp)
  have p295 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have p969 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p155 p295 tmp)
  have n971 : ¬ m.v 22 = m.v 102 := (fun tmp => c1111 m tmp p969)
  have n970 : ¬ m.v 21 = m.v 101 := (fun tmp => c1106 m tmp p969)
  have n286 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c299 m n139 tmp)
  have n2405 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c101880 m n286 tmp)
  have n2404 : ¬ m.v 12 = m.v 22 := (fun tmp => neg_eq_left tmp n2405)
  have n1295 : ¬ m.v 20 ≤ m.v 86 := (fun tmp => c101986 m tmp n286)
  have n1294 : ¬ m.v 20 = m.v 86 := (fun tmp => neg_eq_left tmp n1295)
  have n282 : ¬ m.v 22 ≤ m.v 38 := (fun tmp => c295 m n139 tmp)
  have n2393 : ¬ m.v 10 ≤ m.v 38 := (fun tmp => c102292 m tmp n282)
  have n2392 : ¬ m.v 10 = m.v 38 := (fun tmp => neg_eq_left tmp n2393)
  have n140 : ¬ m.hi 110 := (fun tmp => c171 m tmp n154)
  have n179 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c183 m n140 tmp)
  have n1739 : ¬ m.v 13 ≤ m.v 86 := (fun tmp => c100943 m tmp n179)
  have n1738 : ¬ m.v 13 = m.v 86 := (fun tmp => neg_eq_left tmp n1739)
  have n171 : ¬ m.v 14 ≤ m.v 110 := (fun tmp => c175 m n140 tmp)
  have n1727 : ¬ m.v 10 ≤ m.v 110 := (fun tmp => c101056 m tmp n171)
  have n1726 : ¬ m.v 10 = m.v 110 := (fun tmp => neg_eq_left tmp n1727)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have p1006 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p182 p323 tmp)
  have n1008 : ¬ m.v 22 = m.v 110 := (fun tmp => c1201 m tmp p1006)
  have n1007 : ¬ m.v 20 = m.v 101 := (fun tmp => c1196 m tmp p1006)
  have n1005 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans p323 tmp n183)
  have n1009 : ¬ m.v 23 = m.v 111 := (fun tmp => neg_eq_left tmp n1005)
  have n167 : ¬ m.hi 174 := (fun tmp => c317 m tmp n180)
  have n314 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c329 m n167 tmp)
  have n2479 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c102104 m n314 tmp)
  have n2478 : ¬ m.v 13 = m.v 22 := (fun tmp => neg_eq_left tmp n2479)
  have n1369 : ¬ m.v 21 ≤ m.v 86 := (fun tmp => c102207 m tmp n314)
  have n1368 : ¬ m.v 21 = m.v 86 := (fun tmp => neg_eq_left tmp n1369)
  have n310 : ¬ m.v 22 ≤ m.v 46 := (fun tmp => c325 m n167 tmp)
  have n2467 : ¬ m.v 10 ≤ m.v 46 := (fun tmp => c102294 m tmp n310)
  have n2466 : ¬ m.v 10 = m.v 46 := (fun tmp => neg_eq_left tmp n2467)
  have n332 : ¬ m.v 55 ≤ m.v 183 := (fun tmp => c348 m n194 tmp)
  have p331 : m.v 183 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n332 tmp)
  have p1759 : m.v 175 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p846 p331 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 55 := (fun tmp => c206 m n181 tmp)
  have p201 : m.v 55 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n202 tmp)
  have p994 : m.v 175 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1759 p201 tmp)
  have n995 : ¬ m.v 12 = m.v 165 := (fun tmp => c1170 m tmp p994)
  have p1685 : m.v 167 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p833 p331 tmp)
  have p957 : m.v 167 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1685 p201 tmp)
  have n958 : ¬ m.v 13 = m.v 165 := (fun tmp => c1080 m tmp p957)
  have n1776 : ¬ m.v 13 ≤ m.v 87 := (fun tmp => c100950 m tmp n193)
  have n1775 : ¬ m.v 13 = m.v 87 := (fun tmp => neg_eq_left tmp n1776)
  have n1764 : ¬ m.v 10 ≤ m.v 111 := (fun tmp => c101276 m tmp n185)
  have n1763 : ¬ m.v 10 = m.v 111 := (fun tmp => neg_eq_left tmp n1764)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n340 : ¬ m.v 22 ≤ m.v 55 := (fun tmp => c356 m n194 tmp)
  have p339 : m.v 55 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have p1080 : m.v 119 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p195 p339 tmp)
  have n1082 : ¬ m.v 21 = m.v 111 := (fun tmp => c1381 m tmp p1080)
  have p1043 : m.v 119 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p195 p337 tmp)
  have n1045 : ¬ m.v 21 = m.v 110 := (fun tmp => c1291 m tmp p1043)
  have n1044 : ¬ m.v 20 = m.v 102 := (fun tmp => c1286 m tmp p1043)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have n1067 : ¬ m.v 14 ≤ m.v 183 := (fun tmp => c102348 m n336 tmp)
  have n991 : ¬ m.v 14 ≤ m.v 174 := (fun tmp => neg_trans tmp p848 n1067)
  have n996 : ¬ m.v 14 = m.v 174 := (fun tmp => neg_eq_left tmp n991)
  have n954 : ¬ m.v 14 ≤ m.v 166 := (fun tmp => neg_trans tmp p835 n1067)
  have n959 : ¬ m.v 14 = m.v 166 := (fun tmp => neg_eq_left tmp n954)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1357 : ¬ m.v 10 ≤ m.v 174 := (fun tmp => neg_trans tmp p848 n1431)
  have n1356 : ¬ m.v 10 = m.v 174 := (fun tmp => neg_eq_left tmp n1357)
  have n1283 : ¬ m.v 10 ≤ m.v 166 := (fun tmp => neg_trans tmp p835 n1431)
  have n1282 : ¬ m.v 10 = m.v 166 := (fun tmp => neg_eq_left tmp n1283)
  have n1246 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => neg_trans tmp p3470 n1431)
  have n1245 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1246)
  have p333 : m.v 183 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have p1031 : m.v 183 ≤ m.v 15 := Classical.byContradiction (fun tmp => c106515 m p333 tmp)
  have n1033 : ¬ m.v 13 = m.v 174 := (fun tmp => c1265 m tmp p1031)
  have n1032 : ¬ m.v 12 = m.v 166 := (fun tmp => c1260 m tmp p1031)
  have n328 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c344 m n180 tmp)
  have n2516 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c102105 m tmp n328)
  have n2515 : ¬ m.v 13 = m.v 23 := (fun tmp => neg_eq_left tmp n2516)
  have n1406 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => c102212 m tmp n328)
  have n1405 : ¬ m.v 21 = m.v 87 := (fun tmp => neg_eq_left tmp n1406)
  have n2504 : ¬ m.v 10 ≤ m.v 47 := (fun tmp => c102516 m tmp n324)
  have n2503 : ¬ m.v 10 = m.v 47 := (fun tmp => neg_eq_left tmp n2504)
  have n322 : ¬ m.v 21 ≤ m.v 175 := (fun tmp => c338 m n180 tmp)
  have n1065 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => c102124 m n322 tmp)
  have n1070 : ¬ m.v 13 = m.v 175 := (fun tmp => neg_eq_left tmp n1065)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n1394 : ¬ m.v 10 ≤ m.v 175 := (fun tmp => c102525 m tmp n320)
  have n1393 : ¬ m.v 10 = m.v 175 := (fun tmp => neg_eq_left tmp n1394)
  have n993 : ¬ m.v 15 ≤ m.v 175 := (fun tmp => c102571 m tmp n320)
  have n997 : ¬ m.v 15 = m.v 175 := (fun tmp => neg_eq_left tmp n993)
  have n1017 : ¬ m.v 86 ≤ m.v 46 := (fun tmp => neg_trans p1455 tmp n3305)
  have n1419 : ¬ m.v 85 ≤ m.v 23 := (fun tmp => neg_trans tmp p1455 n572)
  have n1021 : ¬ m.v 46 = m.v 86 := (fun tmp => neg_eq_right tmp n1017)
  have n1054 : ¬ m.v 85 ≤ m.v 46 := (fun tmp => neg_trans p571 tmp n1017)
  have n1417 : ¬ m.v 23 = m.v 85 := (fun tmp => neg_eq_right tmp n1419)
  have n1091 : ¬ m.v 85 ≤ m.v 47 := (fun tmp => neg_trans tmp p323 n1419)
  have n1058 : ¬ m.v 46 = m.v 85 := (fun tmp => neg_eq_right tmp n1054)
  have n1095 : ¬ m.v 47 = m.v 85 := (fun tmp => neg_eq_right tmp n1091)
  have p2527 : m.v 15 = m.v 21 := Classical.byContradiction (fun tmp => c7289 m n997 n1009 n1022 n1070 n1082 n1095 n1393 n1405 n1417 n1763 n1775 n1787 n2503 n2515 tmp)
  have p2528 : m.v 15 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_left p2527 tmp)
  have p2529 : m.v 21 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2527 tmp)
  have n1270 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans p2528 tmp n1714)
  have n2491 : ¬ m.v 14 ≤ m.v 21 := (fun tmp => neg_trans tmp p2529 n206)
  have n1269 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1270)
  have n2490 : ¬ m.v 14 = m.v 21 := (fun tmp => neg_eq_left tmp n2491)
  have p2379 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c7285 m n958 n970 n983 n995 n1007 n1020 n1245 n1257 n1269 n1615 n1627 n1639 n2355 n2367 tmp)
  have p1380 : m.v 22 = m.v 85 := Classical.byContradiction (fun tmp => c7288 m n996 n1008 n1021 n1033 n1045 n1058 n1356 n1368 tmp n1726 n1738 n1750 n2466 n2478 n2490)
  have p2380 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2379 tmp)
  have p1381 : m.v 22 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1380 tmp)
  have n2418 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => neg_trans p2380 tmp n179)
  have n1308 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans tmp p1381 n536)
  have n2416 : ¬ m.v 14 = m.v 20 := (fun tmp => neg_eq_right tmp n2418)
  have n1306 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1308)
  exact c7286 m n959 n971 n984 n1032 n1044 n1057 n1282 n1294 n1306 n1652 n1664 n1676 n2392 n2404 n2416

theorem c107690 (m : Model) : ¬ m.v 85 ≤ m.v 23 → ¬ m.v 23 = m.v 86 → m.v 39 = m.v 87 → ¬ m.hi 183 → False := by
  intro n1419 n1454 p985 n194
  have p3470 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107402 m tmp)
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107330 m tmp)
  have p846 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107390 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c681 m tmp p635)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => neg_trans p184 tmp n658)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n193 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c197 m n154 tmp)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c100973 m tmp n193)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c101291 m tmp n185)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c102531 m tmp n324)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c100902 m n193 tmp)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have p1239 : m.v 93 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p659 p182 tmp)
  have n1238 : ¬ m.v 47 ≤ m.v 93 := (fun tmp => neg_trans p182 tmp n658)
  have n1243 : ¬ m.v 47 = m.v 93 := (fun tmp => neg_eq_left tmp n1238)
  have n660 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c710 m p396 tmp)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c105172 m tmp n660)
  have n1427 : ¬ m.v 31 = m.v 93 := (fun tmp => neg_eq_left tmp n1421)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c107587 m tmp n1243 p1239 n1427 n2737 n2725 p190 p188 p182 n1985 n1997 n2009)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have p445 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n444)
  have p982 : m.v 87 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_eq_right p985 tmp)
  have p1019 : m.v 87 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p982 p445 tmp)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have p449 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n448)
  have p981 : m.v 39 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p985 tmp)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p155 p981 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c592 m tmp p555)
  have n560 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c597 m n287 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n560 tmp)
  have p1088 : m.v 39 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p981 p559 tmp)
  have p1014 : m.v 37 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p449 p1088 tmp)
  have n1010 : ¬ m.v 29 = m.v 83 := (fun tmp => c107580 m tmp p1019 p1014)
  have n1089 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans tmp p981 n560)
  have n1015 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans tmp p449 n1089)
  have n1020 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1015)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c482 m p411 tmp)
  have n1055 : ¬ m.v 55 ≤ m.v 87 := (fun tmp => neg_trans tmp p982 n458)
  have n1059 : ¬ m.v 55 = m.v 87 := (fun tmp => neg_eq_left tmp n1055)
  have n1018 : ¬ m.v 47 ≤ m.v 87 := (fun tmp => neg_trans tmp p982 n444)
  have n1022 : ¬ m.v 47 = m.v 87 := (fun tmp => neg_eq_left tmp n1018)
  have n983 : ¬ m.v 37 = m.v 85 := (fun tmp => c1159 m tmp p985)
  have n246 : ¬ m.hi 671 := (fun tmp => c107672 m tmp n194)
  have n233 : ¬ m.hi 670 := (fun tmp => c529 m tmp n246)
  have n512 : ¬ m.v 83 ≤ m.v 86 := (fun tmp => c541 m n233 tmp)
  have n1825 : ¬ m.v 15 ≤ m.v 86 := (fun tmp => neg_trans p1604 tmp n512)
  have n1824 : ¬ m.v 15 = m.v 86 := (fun tmp => neg_eq_left tmp n1825)
  have n220 : ¬ m.hi 669 := (fun tmp => c107671 m tmp n194)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have n1788 : ¬ m.v 15 ≤ m.v 85 := (fun tmp => neg_trans p1604 tmp n500)
  have n1787 : ¬ m.v 15 = m.v 85 := (fun tmp => neg_eq_left tmp n1788)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have n207 : ¬ m.hi 668 := (fun tmp => c107670 m tmp n194)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have n1714 : ¬ m.v 15 ≤ m.v 84 := (fun tmp => neg_trans p1604 tmp n488)
  have n1640 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c107669 m tmp n154)
  have n1639 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1640)
  have n338 : ¬ m.v 23 ≤ m.v 55 := (fun tmp => c354 m n194 tmp)
  have p337 : m.v 55 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n338 tmp)
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c419 m p316 tmp)
  have n420 : ¬ m.v 55 ≤ m.v 30 := (fun tmp => c442 m p330 tmp)
  have p421 : m.v 30 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n420)
  have p3158 : m.v 30 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p421 p337 tmp)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have n406 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c428 m p316 tmp)
  have p407 : m.v 29 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n406)
  have p3121 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p407 p323 tmp)
  have n99 : ¬ m.hi 102 := (fun tmp => c143 m tmp n113)
  have n85 : ¬ m.hi 101 := (fun tmp => c128 m tmp n99)
  have n138 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c140 m n85 tmp)
  have n1628 : ¬ m.v 12 ≤ m.v 85 := (fun tmp => c100717 m tmp n138)
  have n1627 : ¬ m.v 12 = m.v 85 := (fun tmp => neg_eq_left tmp n1628)
  have n130 : ¬ m.v 13 ≤ m.v 101 := (fun tmp => c132 m n85 tmp)
  have n1616 : ¬ m.v 10 ≤ m.v 101 := (fun tmp => c100834 m tmp n130)
  have n1615 : ¬ m.v 10 = m.v 101 := (fun tmp => neg_eq_left tmp n1616)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n2368 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c101879 m n272 tmp)
  have n2367 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2368)
  have n1258 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => c101981 m tmp n272)
  have n1257 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1258)
  have n268 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c279 m n126 tmp)
  have n2356 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => c102070 m tmp n268)
  have n2355 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2356)
  have n296 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c310 m n153 tmp)
  have p295 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have p969 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p155 p295 tmp)
  have n970 : ¬ m.v 21 = m.v 101 := (fun tmp => c1106 m tmp p969)
  have p1006 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p182 p323 tmp)
  have n1007 : ¬ m.v 20 = m.v 101 := (fun tmp => c1196 m tmp p1006)
  have n1005 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans p323 tmp n183)
  have n1009 : ¬ m.v 23 = m.v 111 := (fun tmp => neg_eq_left tmp n1005)
  have n332 : ¬ m.v 55 ≤ m.v 183 := (fun tmp => c348 m n194 tmp)
  have p331 : m.v 183 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n332 tmp)
  have p1759 : m.v 175 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p846 p331 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 55 := (fun tmp => c206 m n181 tmp)
  have p201 : m.v 55 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n202 tmp)
  have p994 : m.v 175 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1759 p201 tmp)
  have n995 : ¬ m.v 12 = m.v 165 := (fun tmp => c1170 m tmp p994)
  have p1685 : m.v 167 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p833 p331 tmp)
  have p957 : m.v 167 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1685 p201 tmp)
  have n958 : ¬ m.v 13 = m.v 165 := (fun tmp => c1080 m tmp p957)
  have n1529 : ¬ m.v 13 ≤ m.v 83 := (fun tmp => neg_trans tmp p1604 n193)
  have n1528 : ¬ m.v 13 = m.v 83 := (fun tmp => neg_eq_left tmp n1529)
  have n1776 : ¬ m.v 13 ≤ m.v 87 := (fun tmp => c100950 m tmp n193)
  have n1775 : ¬ m.v 13 = m.v 87 := (fun tmp => neg_eq_left tmp n1776)
  have n1764 : ¬ m.v 10 ≤ m.v 111 := (fun tmp => c101276 m tmp n185)
  have n1763 : ¬ m.v 10 = m.v 111 := (fun tmp => neg_eq_left tmp n1764)
  have n140 : ¬ m.hi 110 := (fun tmp => c171 m tmp n154)
  have n179 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c183 m n140 tmp)
  have p178 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n179 tmp)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n340 : ¬ m.v 22 ≤ m.v 55 := (fun tmp => c356 m n194 tmp)
  have p339 : m.v 55 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have p1080 : m.v 119 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p195 p339 tmp)
  have n1082 : ¬ m.v 21 = m.v 111 := (fun tmp => c1381 m tmp p1080)
  have n1079 : ¬ m.v 22 ≤ m.v 119 := (fun tmp => neg_trans p339 tmp n196)
  have n1083 : ¬ m.v 22 = m.v 119 := (fun tmp => neg_eq_left tmp n1079)
  have n1042 : ¬ m.v 23 ≤ m.v 119 := (fun tmp => neg_trans p337 tmp n196)
  have n1046 : ¬ m.v 23 = m.v 119 := (fun tmp => neg_eq_left tmp n1042)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1246 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => neg_trans tmp p3470 n1431)
  have n1245 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1246)
  have n328 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c344 m n180 tmp)
  have n2516 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c102105 m tmp n328)
  have n2515 : ¬ m.v 13 = m.v 23 := (fun tmp => neg_eq_left tmp n2516)
  have n1406 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => c102212 m tmp n328)
  have n1405 : ¬ m.v 21 = m.v 87 := (fun tmp => neg_eq_left tmp n1406)
  have n2504 : ¬ m.v 10 ≤ m.v 47 := (fun tmp => c102516 m tmp n324)
  have n2503 : ¬ m.v 10 = m.v 47 := (fun tmp => neg_eq_left tmp n2504)
  have n322 : ¬ m.v 21 ≤ m.v 175 := (fun tmp => c338 m n180 tmp)
  have n1065 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => c102124 m n322 tmp)
  have n1070 : ¬ m.v 13 = m.v 175 := (fun tmp => neg_eq_left tmp n1065)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n1394 : ¬ m.v 10 ≤ m.v 175 := (fun tmp => c102525 m tmp n320)
  have n1393 : ¬ m.v 10 = m.v 175 := (fun tmp => neg_eq_left tmp n1394)
  have n993 : ¬ m.v 15 ≤ m.v 175 := (fun tmp => c102571 m tmp n320)
  have n997 : ¬ m.v 15 = m.v 175 := (fun tmp => neg_eq_left tmp n993)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have n1566 : ¬ m.v 14 ≤ m.v 83 := (fun tmp => neg_trans tmp p1604 n206)
  have n1565 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_left tmp n1566)
  have n1813 : ¬ m.v 14 ≤ m.v 87 := (fun tmp => c101169 m tmp n206)
  have n1812 : ¬ m.v 14 = m.v 87 := (fun tmp => neg_eq_left tmp n1813)
  have n198 : ¬ m.v 15 ≤ m.v 119 := (fun tmp => c202 m n181 tmp)
  have n1801 : ¬ m.v 10 ≤ m.v 119 := (fun tmp => c101277 m tmp n198)
  have n1800 : ¬ m.v 10 = m.v 119 := (fun tmp => neg_eq_left tmp n1801)
  have n342 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c358 m n194 tmp)
  have n1443 : ¬ m.v 22 ≤ m.v 87 := (fun tmp => c102433 m tmp n342)
  have n1442 : ¬ m.v 22 = m.v 87 := (fun tmp => neg_eq_left tmp n1443)
  have n2553 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c102329 m tmp n342)
  have n2552 : ¬ m.v 14 = m.v 23 := (fun tmp => neg_eq_left tmp n2553)
  have n2541 : ¬ m.v 10 ≤ m.v 55 := (fun tmp => c102517 m tmp n338)
  have n2540 : ¬ m.v 10 = m.v 55 := (fun tmp => neg_eq_left tmp n2541)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have n1067 : ¬ m.v 14 ≤ m.v 183 := (fun tmp => c102348 m n336 tmp)
  have n1071 : ¬ m.v 14 = m.v 183 := (fun tmp => neg_eq_left tmp n1067)
  have n1030 : ¬ m.v 15 ≤ m.v 183 := (fun tmp => c102572 m tmp n334)
  have n1034 : ¬ m.v 15 = m.v 183 := (fun tmp => neg_eq_left tmp n1030)
  have n1430 : ¬ m.v 10 = m.v 183 := (fun tmp => neg_eq_left tmp n1431)
  have n167 : ¬ m.hi 174 := (fun tmp => c317 m tmp n180)
  have n314 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c329 m n167 tmp)
  have n1417 : ¬ m.v 23 = m.v 85 := (fun tmp => neg_eq_right tmp n1419)
  have n1091 : ¬ m.v 85 ≤ m.v 47 := (fun tmp => neg_trans tmp p323 n1419)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans p499 tmp n1419)
  have n941 : ¬ m.v 85 ≤ m.v 29 := (fun tmp => neg_trans tmp p3121 n1419)
  have n1095 : ¬ m.v 47 = m.v 85 := (fun tmp => neg_eq_right tmp n1091)
  have n1049 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans tmp p3158 n1234)
  have n946 : ¬ m.v 29 = m.v 85 := (fun tmp => neg_eq_right tmp n941)
  have p2527 : m.v 15 = m.v 21 := Classical.byContradiction (fun tmp => c7289 m n997 n1009 n1022 n1070 n1082 n1095 n1393 n1405 n1417 n1763 n1775 n1787 n2503 n2515 tmp)
  have n1047 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1049)
  have p2528 : m.v 15 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_left p2527 tmp)
  have p2529 : m.v 21 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2527 tmp)
  have n1270 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans p2528 tmp n1714)
  have n2565 : ¬ m.v 15 ≤ m.v 22 := (fun tmp => neg_trans p2529 tmp n314)
  have n1269 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1270)
  have n2564 : ¬ m.v 15 = m.v 22 := (fun tmp => neg_eq_left tmp n2565)
  have p2379 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c7285 m n958 n970 n983 n995 n1007 n1020 n1245 n1257 n1269 n1615 n1627 n1639 n2355 n2367 tmp)
  have p1096 : m.v 55 = m.v 86 := Classical.byContradiction (fun tmp => c7290 m n1034 n1046 n1059 n1071 n1083 tmp n1430 n1442 n1454 n1800 n1812 n1824 n2540 n2552 n2564)
  have p2380 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2379 tmp)
  have p1092 : m.v 55 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1096 tmp)
  have n2270 : ¬ m.v 19 ≤ m.v 13 := (fun tmp => c101522 m tmp p2380)
  have n943 : ¬ m.v 86 ≤ m.v 30 := (fun tmp => neg_trans p1092 tmp n420)
  have n2268 : ¬ m.v 13 = m.v 19 := (fun tmp => neg_eq_right tmp n2270)
  have n2307 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => neg_trans tmp p178 n2270)
  have n947 : ¬ m.v 30 = m.v 86 := (fun tmp => neg_eq_right tmp n943)
  have p1158 : m.v 21 = m.v 83 := Classical.byContradiction (fun tmp => c99885 m n1010 n946 tmp n2268 n1528)
  have n2305 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2307)
  have p1159 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1158 tmp)
  have p1195 : m.v 22 = m.v 83 := Classical.byContradiction (fun tmp => c99886 m tmp n947 n1565 n2305 n1047)
  have n1197 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans p1159 tmp n314)
  exact neg_eq_right p1195 n1197

theorem c107691 (m : Model) : ¬ m.v 86 ≤ m.v 46 → ¬ m.v 14 = m.v 21 → ¬ m.v 22 = m.v 85 → m.v 86 ≤ m.v 85 → ¬ m.hi 183 → False := by
  intro n1017 n2490 n1380 p571 n194
  have p848 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107391 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have p205 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n206 tmp)
  have p1567 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p1604 p205 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c107671 m tmp n194)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have n1751 : ¬ m.v 14 ≤ m.v 85 := (fun tmp => neg_trans p1567 tmp n500)
  have n1750 : ¬ m.v 14 = m.v 85 := (fun tmp => neg_eq_left tmp n1751)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n140 : ¬ m.hi 110 := (fun tmp => c171 m tmp n154)
  have n179 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c183 m n140 tmp)
  have n1739 : ¬ m.v 13 ≤ m.v 86 := (fun tmp => c100943 m tmp n179)
  have n1738 : ¬ m.v 13 = m.v 86 := (fun tmp => neg_eq_left tmp n1739)
  have n171 : ¬ m.v 14 ≤ m.v 110 := (fun tmp => c175 m n140 tmp)
  have n1727 : ¬ m.v 10 ≤ m.v 110 := (fun tmp => c101056 m tmp n171)
  have n1726 : ¬ m.v 10 = m.v 110 := (fun tmp => neg_eq_left tmp n1727)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have p1006 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p182 p323 tmp)
  have n1008 : ¬ m.v 22 = m.v 110 := (fun tmp => c1201 m tmp p1006)
  have n167 : ¬ m.hi 174 := (fun tmp => c317 m tmp n180)
  have n314 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c329 m n167 tmp)
  have n2479 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c102104 m n314 tmp)
  have n2478 : ¬ m.v 13 = m.v 22 := (fun tmp => neg_eq_left tmp n2479)
  have n1369 : ¬ m.v 21 ≤ m.v 86 := (fun tmp => c102207 m tmp n314)
  have n1368 : ¬ m.v 21 = m.v 86 := (fun tmp => neg_eq_left tmp n1369)
  have n310 : ¬ m.v 22 ≤ m.v 46 := (fun tmp => c325 m n167 tmp)
  have n2467 : ¬ m.v 10 ≤ m.v 46 := (fun tmp => c102294 m tmp n310)
  have n2466 : ¬ m.v 10 = m.v 46 := (fun tmp => neg_eq_left tmp n2467)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n338 : ¬ m.v 23 ≤ m.v 55 := (fun tmp => c354 m n194 tmp)
  have p337 : m.v 55 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n338 tmp)
  have p1043 : m.v 119 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p195 p337 tmp)
  have n1045 : ¬ m.v 21 = m.v 110 := (fun tmp => c1291 m tmp p1043)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have n1067 : ¬ m.v 14 ≤ m.v 183 := (fun tmp => c102348 m n336 tmp)
  have n991 : ¬ m.v 14 ≤ m.v 174 := (fun tmp => neg_trans tmp p848 n1067)
  have n996 : ¬ m.v 14 = m.v 174 := (fun tmp => neg_eq_left tmp n991)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1357 : ¬ m.v 10 ≤ m.v 174 := (fun tmp => neg_trans tmp p848 n1431)
  have n1356 : ¬ m.v 10 = m.v 174 := (fun tmp => neg_eq_left tmp n1357)
  have p333 : m.v 183 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have p1031 : m.v 183 ≤ m.v 15 := Classical.byContradiction (fun tmp => c106515 m p333 tmp)
  have n1033 : ¬ m.v 13 = m.v 174 := (fun tmp => c1265 m tmp p1031)
  have n1021 : ¬ m.v 46 = m.v 86 := (fun tmp => neg_eq_right tmp n1017)
  have n1054 : ¬ m.v 85 ≤ m.v 46 := (fun tmp => neg_trans p571 tmp n1017)
  have p1058 : m.v 46 = m.v 85 := Classical.byContradiction (fun tmp => c7288 m n996 n1008 n1021 n1033 n1045 tmp n1356 n1368 n1380 n1726 n1738 n1750 n2466 n2478 n2490)
  exact neg_eq_right p1058 n1054

theorem c107692 (m : Model) : m.v 15 ≤ m.v 22 → m.v 39 = m.v 87 → ¬ m.hi 183 → False := by
  intro p2565 p985 n194
  have p3470 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107402 m tmp)
  have p835 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107332 m tmp)
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107330 m tmp)
  have p846 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107390 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c681 m tmp p635)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => neg_trans p184 tmp n658)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n193 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c197 m n154 tmp)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c100973 m tmp n193)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c101291 m tmp n185)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c102531 m tmp n324)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c100902 m n193 tmp)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have p1239 : m.v 93 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p659 p182 tmp)
  have n1238 : ¬ m.v 47 ≤ m.v 93 := (fun tmp => neg_trans p182 tmp n658)
  have n1243 : ¬ m.v 47 = m.v 93 := (fun tmp => neg_eq_left tmp n1238)
  have n660 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c710 m p396 tmp)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c105172 m tmp n660)
  have n1427 : ¬ m.v 31 = m.v 93 := (fun tmp => neg_eq_left tmp n1421)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c107587 m tmp n1243 p1239 n1427 n2737 n2725 p190 p188 p182 n1985 n1997 n2009)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n462 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c486 m p411 tmp)
  have p463 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n462)
  have p981 : m.v 39 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p985 tmp)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p155 p981 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c592 m tmp p555)
  have n560 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c597 m n287 tmp)
  have n1089 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans tmp p981 n560)
  have n1052 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans tmp p463 n1089)
  have n1057 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1052)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have p449 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n448)
  have n1015 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans tmp p449 n1089)
  have n1020 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1015)
  have n984 : ¬ m.v 38 = m.v 86 := (fun tmp => c1160 m tmp p985)
  have n983 : ¬ m.v 37 = m.v 85 := (fun tmp => c1159 m tmp p985)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have p205 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n206 tmp)
  have p1567 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p1604 p205 tmp)
  have n207 : ¬ m.hi 668 := (fun tmp => c107670 m tmp n194)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have n1677 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => neg_trans p1567 tmp n488)
  have n1676 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1677)
  have p487 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n488 tmp)
  have p1715 : m.v 84 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p487 p1604 tmp)
  have n1714 : ¬ m.v 15 ≤ m.v 84 := (fun tmp => neg_trans p1604 tmp n488)
  have n1640 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c107669 m tmp n154)
  have n1639 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1640)
  have n99 : ¬ m.hi 102 := (fun tmp => c143 m tmp n113)
  have n85 : ¬ m.hi 101 := (fun tmp => c128 m tmp n99)
  have n138 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c140 m n85 tmp)
  have n1628 : ¬ m.v 12 ≤ m.v 85 := (fun tmp => c100717 m tmp n138)
  have n1627 : ¬ m.v 12 = m.v 85 := (fun tmp => neg_eq_left tmp n1628)
  have n130 : ¬ m.v 13 ≤ m.v 101 := (fun tmp => c132 m n85 tmp)
  have n1616 : ¬ m.v 10 ≤ m.v 101 := (fun tmp => c100834 m tmp n130)
  have n1615 : ¬ m.v 10 = m.v 101 := (fun tmp => neg_eq_left tmp n1616)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n2368 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c101879 m n272 tmp)
  have n2367 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2368)
  have n1258 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => c101981 m tmp n272)
  have n1257 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1258)
  have n268 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c279 m n126 tmp)
  have n2356 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => c102070 m tmp n268)
  have n2355 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2356)
  have n152 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c155 m n99 tmp)
  have n1665 : ¬ m.v 12 ≤ m.v 86 := (fun tmp => c100724 m tmp n152)
  have n1664 : ¬ m.v 12 = m.v 86 := (fun tmp => neg_eq_left tmp n1665)
  have n144 : ¬ m.v 14 ≤ m.v 102 := (fun tmp => c147 m n99 tmp)
  have n1653 : ¬ m.v 10 ≤ m.v 102 := (fun tmp => c101054 m tmp n144)
  have n1652 : ¬ m.v 10 = m.v 102 := (fun tmp => neg_eq_left tmp n1653)
  have n296 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c310 m n153 tmp)
  have p295 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have p969 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p155 p295 tmp)
  have n971 : ¬ m.v 22 = m.v 102 := (fun tmp => c1111 m tmp p969)
  have n970 : ¬ m.v 21 = m.v 101 := (fun tmp => c1106 m tmp p969)
  have n286 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c299 m n139 tmp)
  have n2405 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c101880 m n286 tmp)
  have n2404 : ¬ m.v 12 = m.v 22 := (fun tmp => neg_eq_left tmp n2405)
  have n1295 : ¬ m.v 20 ≤ m.v 86 := (fun tmp => c101986 m tmp n286)
  have n1294 : ¬ m.v 20 = m.v 86 := (fun tmp => neg_eq_left tmp n1295)
  have n282 : ¬ m.v 22 ≤ m.v 38 := (fun tmp => c295 m n139 tmp)
  have n2393 : ¬ m.v 10 ≤ m.v 38 := (fun tmp => c102292 m tmp n282)
  have n2392 : ¬ m.v 10 = m.v 38 := (fun tmp => neg_eq_left tmp n2393)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have p1006 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p182 p323 tmp)
  have n1007 : ¬ m.v 20 = m.v 101 := (fun tmp => c1196 m tmp p1006)
  have n332 : ¬ m.v 55 ≤ m.v 183 := (fun tmp => c348 m n194 tmp)
  have p331 : m.v 183 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n332 tmp)
  have p1759 : m.v 175 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p846 p331 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 55 := (fun tmp => c206 m n181 tmp)
  have p201 : m.v 55 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n202 tmp)
  have p994 : m.v 175 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1759 p201 tmp)
  have n995 : ¬ m.v 12 = m.v 165 := (fun tmp => c1170 m tmp p994)
  have p1685 : m.v 167 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p833 p331 tmp)
  have p957 : m.v 167 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p1685 p201 tmp)
  have n958 : ¬ m.v 13 = m.v 165 := (fun tmp => c1080 m tmp p957)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n338 : ¬ m.v 23 ≤ m.v 55 := (fun tmp => c354 m n194 tmp)
  have p337 : m.v 55 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n338 tmp)
  have p1043 : m.v 119 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p195 p337 tmp)
  have n1044 : ¬ m.v 20 = m.v 102 := (fun tmp => c1286 m tmp p1043)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have n1067 : ¬ m.v 14 ≤ m.v 183 := (fun tmp => c102348 m n336 tmp)
  have n954 : ¬ m.v 14 ≤ m.v 166 := (fun tmp => neg_trans tmp p835 n1067)
  have n959 : ¬ m.v 14 = m.v 166 := (fun tmp => neg_eq_left tmp n954)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1283 : ¬ m.v 10 ≤ m.v 166 := (fun tmp => neg_trans tmp p835 n1431)
  have n1282 : ¬ m.v 10 = m.v 166 := (fun tmp => neg_eq_left tmp n1283)
  have n1246 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => neg_trans tmp p3470 n1431)
  have n1245 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1246)
  have p333 : m.v 183 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have p1031 : m.v 183 ≤ m.v 15 := Classical.byContradiction (fun tmp => c106515 m p333 tmp)
  have n1032 : ¬ m.v 12 = m.v 166 := (fun tmp => c1260 m tmp p1031)
  have n140 : ¬ m.hi 110 := (fun tmp => c171 m tmp n154)
  have n179 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c183 m n140 tmp)
  have n167 : ¬ m.hi 174 := (fun tmp => c317 m tmp n180)
  have n314 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c329 m n167 tmp)
  have n2529 : ¬ m.v 21 ≤ m.v 15 := (fun tmp => neg_trans tmp p2565 n314)
  have n1307 : ¬ m.v 22 ≤ m.v 84 := (fun tmp => neg_trans p2565 tmp n1714)
  have n1270 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans tmp p1715 n2529)
  have n1306 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_left tmp n1307)
  have n1269 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1270)
  have p2416 : m.v 14 = m.v 20 := Classical.byContradiction (fun tmp => c7286 m n959 n971 n984 n1032 n1044 n1057 n1282 n1294 n1306 n1652 n1664 n1676 n2392 n2404 tmp)
  have p2379 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c7285 m n958 n970 n983 n995 n1007 n1020 n1245 n1257 n1269 n1615 n1627 n1639 n2355 n2367 tmp)
  have p2418 : m.v 20 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p2416 tmp)
  have p2380 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2379 tmp)
  exact neg_trans p2380 p2418 n179

theorem c107693 (m : Model) : ¬ m.v 85 ≤ m.v 86 → m.v 39 = m.v 87 → ¬ m.hi 183 → False := by
  intro n572 p985 n194
  have p835 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107332 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have n2565 : ¬ m.v 15 ≤ m.v 22 := (fun tmp => c107692 m tmp p985 n194)
  have n2564 : ¬ m.v 15 = m.v 22 := (fun tmp => neg_eq_left tmp n2565)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c681 m tmp p635)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => neg_trans p184 tmp n658)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n193 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c197 m n154 tmp)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c100973 m tmp n193)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c101291 m tmp n185)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c102531 m tmp n324)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c100902 m n193 tmp)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have p1239 : m.v 93 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p659 p182 tmp)
  have n1238 : ¬ m.v 47 ≤ m.v 93 := (fun tmp => neg_trans p182 tmp n658)
  have n1243 : ¬ m.v 47 = m.v 93 := (fun tmp => neg_eq_left tmp n1238)
  have n660 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c710 m p396 tmp)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c105172 m tmp n660)
  have n1427 : ¬ m.v 31 = m.v 93 := (fun tmp => neg_eq_left tmp n1421)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c107587 m tmp n1243 p1239 n1427 n2737 n2725 p190 p188 p182 n1985 n1997 n2009)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n462 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c486 m p411 tmp)
  have p463 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n462)
  have p981 : m.v 39 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p985 tmp)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p155 p981 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c592 m tmp p555)
  have n560 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c597 m n287 tmp)
  have n1089 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans tmp p981 n560)
  have n1052 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans tmp p463 n1089)
  have n1057 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1052)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c482 m p411 tmp)
  have p982 : m.v 87 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_eq_right p985 tmp)
  have n1055 : ¬ m.v 55 ≤ m.v 87 := (fun tmp => neg_trans tmp p982 n458)
  have n1059 : ¬ m.v 55 = m.v 87 := (fun tmp => neg_eq_left tmp n1055)
  have n984 : ¬ m.v 38 = m.v 86 := (fun tmp => c1160 m tmp p985)
  have n246 : ¬ m.hi 671 := (fun tmp => c107672 m tmp n194)
  have n233 : ¬ m.hi 670 := (fun tmp => c529 m tmp n246)
  have n512 : ¬ m.v 83 ≤ m.v 86 := (fun tmp => c541 m n233 tmp)
  have n1825 : ¬ m.v 15 ≤ m.v 86 := (fun tmp => neg_trans p1604 tmp n512)
  have n1824 : ¬ m.v 15 = m.v 86 := (fun tmp => neg_eq_left tmp n1825)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have p205 : m.v 15 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_total n206 tmp)
  have p1567 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_trans p1604 p205 tmp)
  have n207 : ¬ m.hi 668 := (fun tmp => c107670 m tmp n194)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have n1677 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => neg_trans p1567 tmp n488)
  have n1676 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1677)
  have p451 : m.hi 375 := Classical.byContradiction (fun tmp => c475 m p411 tmp)
  have n473 : ¬ m.v 55 ≤ m.v 46 := (fun tmp => c497 m p451 tmp)
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c419 m p316 tmp)
  have n420 : ¬ m.v 55 ≤ m.v 30 := (fun tmp => c442 m p330 tmp)
  have p421 : m.v 30 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n420)
  have n99 : ¬ m.hi 102 := (fun tmp => c143 m tmp n113)
  have n152 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c155 m n99 tmp)
  have n1665 : ¬ m.v 12 ≤ m.v 86 := (fun tmp => c100724 m tmp n152)
  have n1664 : ¬ m.v 12 = m.v 86 := (fun tmp => neg_eq_left tmp n1665)
  have n144 : ¬ m.v 14 ≤ m.v 102 := (fun tmp => c147 m n99 tmp)
  have n1653 : ¬ m.v 10 ≤ m.v 102 := (fun tmp => c101054 m tmp n144)
  have n1652 : ¬ m.v 10 = m.v 102 := (fun tmp => neg_eq_left tmp n1653)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n296 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c310 m n153 tmp)
  have p295 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have p969 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p155 p295 tmp)
  have n971 : ¬ m.v 22 = m.v 102 := (fun tmp => c1111 m tmp p969)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n286 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c299 m n139 tmp)
  have n2405 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c101880 m n286 tmp)
  have n2404 : ¬ m.v 12 = m.v 22 := (fun tmp => neg_eq_left tmp n2405)
  have n1295 : ¬ m.v 20 ≤ m.v 86 := (fun tmp => c101986 m tmp n286)
  have n1294 : ¬ m.v 20 = m.v 86 := (fun tmp => neg_eq_left tmp n1295)
  have n282 : ¬ m.v 22 ≤ m.v 38 := (fun tmp => c295 m n139 tmp)
  have n2393 : ¬ m.v 10 ≤ m.v 38 := (fun tmp => c102292 m tmp n282)
  have n2392 : ¬ m.v 10 = m.v 38 := (fun tmp => neg_eq_left tmp n2393)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have n340 : ¬ m.v 22 ≤ m.v 55 := (fun tmp => c356 m n194 tmp)
  have p339 : m.v 55 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have n1079 : ¬ m.v 22 ≤ m.v 119 := (fun tmp => neg_trans p339 tmp n196)
  have n1083 : ¬ m.v 22 = m.v 119 := (fun tmp => neg_eq_left tmp n1079)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n338 : ¬ m.v 23 ≤ m.v 55 := (fun tmp => c354 m n194 tmp)
  have p337 : m.v 55 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n338 tmp)
  have p1043 : m.v 119 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p195 p337 tmp)
  have n1044 : ¬ m.v 20 = m.v 102 := (fun tmp => c1286 m tmp p1043)
  have n1042 : ¬ m.v 23 ≤ m.v 119 := (fun tmp => neg_trans p337 tmp n196)
  have n1046 : ¬ m.v 23 = m.v 119 := (fun tmp => neg_eq_left tmp n1042)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have n1067 : ¬ m.v 14 ≤ m.v 183 := (fun tmp => c102348 m n336 tmp)
  have n954 : ¬ m.v 14 ≤ m.v 166 := (fun tmp => neg_trans tmp p835 n1067)
  have n959 : ¬ m.v 14 = m.v 166 := (fun tmp => neg_eq_left tmp n954)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1283 : ¬ m.v 10 ≤ m.v 166 := (fun tmp => neg_trans tmp p835 n1431)
  have n1282 : ¬ m.v 10 = m.v 166 := (fun tmp => neg_eq_left tmp n1283)
  have p333 : m.v 183 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have p1031 : m.v 183 ≤ m.v 15 := Classical.byContradiction (fun tmp => c106515 m p333 tmp)
  have n1032 : ¬ m.v 12 = m.v 166 := (fun tmp => c1260 m tmp p1031)
  have n1566 : ¬ m.v 14 ≤ m.v 83 := (fun tmp => neg_trans tmp p1604 n206)
  have n1565 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_left tmp n1566)
  have n1813 : ¬ m.v 14 ≤ m.v 87 := (fun tmp => c101169 m tmp n206)
  have n1812 : ¬ m.v 14 = m.v 87 := (fun tmp => neg_eq_left tmp n1813)
  have n198 : ¬ m.v 15 ≤ m.v 119 := (fun tmp => c202 m n181 tmp)
  have n1801 : ¬ m.v 10 ≤ m.v 119 := (fun tmp => c101277 m tmp n198)
  have n1800 : ¬ m.v 10 = m.v 119 := (fun tmp => neg_eq_left tmp n1801)
  have n342 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c358 m n194 tmp)
  have n1443 : ¬ m.v 22 ≤ m.v 87 := (fun tmp => c102433 m tmp n342)
  have n1442 : ¬ m.v 22 = m.v 87 := (fun tmp => neg_eq_left tmp n1443)
  have n2553 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c102329 m tmp n342)
  have n2552 : ¬ m.v 14 = m.v 23 := (fun tmp => neg_eq_left tmp n2553)
  have n2541 : ¬ m.v 10 ≤ m.v 55 := (fun tmp => c102517 m tmp n338)
  have n2540 : ¬ m.v 10 = m.v 55 := (fun tmp => neg_eq_left tmp n2541)
  have n1071 : ¬ m.v 14 = m.v 183 := (fun tmp => neg_eq_left tmp n1067)
  have n1030 : ¬ m.v 15 ≤ m.v 183 := (fun tmp => c102572 m tmp n334)
  have n1034 : ¬ m.v 15 = m.v 183 := (fun tmp => neg_eq_left tmp n1030)
  have n1430 : ¬ m.v 10 = m.v 183 := (fun tmp => neg_eq_left tmp n1431)
  have p571 : m.v 86 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n572 tmp)
  have n1455 : ¬ m.v 23 ≤ m.v 86 := (fun tmp => c107689 m tmp n572 p985 n194)
  have n1454 : ¬ m.v 23 = m.v 86 := (fun tmp => neg_eq_left tmp n1455)
  have p1419 : m.v 85 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107690 m tmp n1454 p985 n194)
  have n1381 : ¬ m.v 22 ≤ m.v 85 := (fun tmp => neg_trans tmp p1419 n342)
  have n1380 : ¬ m.v 22 = m.v 85 := (fun tmp => neg_eq_left tmp n1381)
  have p1096 : m.v 55 = m.v 86 := Classical.byContradiction (fun tmp => c7290 m n1034 n1046 n1059 n1071 n1083 tmp n1430 n1442 n1454 n1800 n1812 n1824 n2540 n2552 n2564)
  have p1092 : m.v 55 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1096 tmp)
  have p942 : m.v 30 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p421 p1092 tmp)
  have n943 : ¬ m.v 86 ≤ m.v 30 := (fun tmp => neg_trans p1092 tmp n420)
  have n1017 : ¬ m.v 86 ≤ m.v 46 := (fun tmp => neg_trans p1092 tmp n473)
  have n1049 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans tmp p942 n512)
  have n947 : ¬ m.v 30 = m.v 86 := (fun tmp => neg_eq_right tmp n943)
  have p2490 : m.v 14 = m.v 21 := Classical.byContradiction (fun tmp => c107691 m n1017 tmp n1380 p571 n194)
  have n1047 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1049)
  have p2491 : m.v 14 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_left p2490 tmp)
  have n2307 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c101536 m tmp p2491)
  have n2418 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => neg_trans tmp p2491 n272)
  have n2305 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2307)
  have n2416 : ¬ m.v 14 = m.v 20 := (fun tmp => neg_eq_right tmp n2418)
  have p1195 : m.v 22 = m.v 83 := Classical.byContradiction (fun tmp => c99886 m tmp n947 n1565 n2305 n1047)
  have p1306 : m.v 22 = m.v 84 := Classical.byContradiction (fun tmp => c7286 m n959 n971 n984 n1032 n1044 n1057 n1282 n1294 tmp n1652 n1664 n1676 n2392 n2404 n2416)
  have p1197 : m.v 83 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p1195 tmp)
  have p1307 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1306 tmp)
  exact neg_trans p1197 p1307 n488

theorem c107694 (m : Model) : m.v 39 = m.v 87 → ¬ m.hi 183 → False := by
  intro p985 n194
  have p848 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107391 m tmp)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have p333 : m.v 183 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have p2199 : m.v 174 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p848 p333 tmp)
  have n2565 : ¬ m.v 15 ≤ m.v 22 := (fun tmp => c107692 m tmp p985 n194)
  have n2564 : ¬ m.v 15 = m.v 22 := (fun tmp => neg_eq_left tmp n2565)
  have p572 : m.v 85 ≤ m.v 86 := Classical.byContradiction (fun tmp => c107693 m tmp p985 n194)
  have p301 : m.hi 686 := Classical.byContradiction (fun tmp => c611 m tmp p572)
  have p315 : m.hi 687 := Classical.byContradiction (fun tmp => c599 m p301 tmp)
  have n563 : ¬ m.v 174 ≤ m.v 86 := (fun tmp => c602 m p301 tmp)
  have p1454 : m.v 23 = m.v 86 := Classical.byContradiction (fun tmp => c107686 m p315 tmp n2564 n194)
  have n1455 : ¬ m.v 23 ≤ m.v 86 := (fun tmp => neg_trans p2199 tmp n563)
  exact neg_eq_left p1454 n1455

theorem c107695 (m : Model) : ¬ m.hi 183 → False := by
  intro n194
  have p837 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107333 m tmp)
  have p1604 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107525 m tmp)
  have n181 : ¬ m.hi 119 := (fun tmp => c198 m tmp n194)
  have n180 : ¬ m.hi 175 := (fun tmp => c332 m tmp n194)
  have n334 : ¬ m.v 23 ≤ m.v 183 := (fun tmp => c350 m n194 tmp)
  have n336 : ¬ m.v 22 ≤ m.v 183 := (fun tmp => c352 m n194 tmp)
  have n338 : ¬ m.v 23 ≤ m.v 55 := (fun tmp => c354 m n194 tmp)
  have n340 : ¬ m.v 22 ≤ m.v 55 := (fun tmp => c356 m n194 tmp)
  have n342 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c358 m n194 tmp)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n196 : ¬ m.v 55 ≤ m.v 119 := (fun tmp => c200 m n181 tmp)
  have n198 : ¬ m.v 15 ≤ m.v 119 := (fun tmp => c202 m n181 tmp)
  have n206 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c210 m n181 tmp)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n167 : ¬ m.hi 174 := (fun tmp => c317 m tmp n180)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n322 : ¬ m.v 21 ≤ m.v 175 := (fun tmp => c338 m n180 tmp)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have n328 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c344 m n180 tmp)
  have n1431 : ¬ m.v 10 ≤ m.v 183 := (fun tmp => c102526 m tmp n334)
  have n1030 : ¬ m.v 15 ≤ m.v 183 := (fun tmp => c102572 m tmp n334)
  have n1067 : ¬ m.v 14 ≤ m.v 183 := (fun tmp => c102348 m n336 tmp)
  have p337 : m.v 55 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n338 tmp)
  have n2541 : ¬ m.v 10 ≤ m.v 55 := (fun tmp => c102517 m tmp n338)
  have p339 : m.v 55 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have n2553 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c102329 m tmp n342)
  have n1443 : ¬ m.v 22 ≤ m.v 87 := (fun tmp => c102433 m tmp n342)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have n193 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c197 m n154 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p195 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total n196 tmp)
  have n1801 : ¬ m.v 10 ≤ m.v 119 := (fun tmp => c101277 m tmp n198)
  have n1813 : ¬ m.v 14 ≤ m.v 87 := (fun tmp => c101169 m tmp n206)
  have n290 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c304 m n153 tmp)
  have n296 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c310 m n153 tmp)
  have n314 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c329 m n167 tmp)
  have n993 : ¬ m.v 15 ≤ m.v 175 := (fun tmp => c102571 m tmp n320)
  have n1394 : ¬ m.v 10 ≤ m.v 175 := (fun tmp => c102525 m tmp n320)
  have n1065 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => c102124 m n322 tmp)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have n2504 : ¬ m.v 10 ≤ m.v 47 := (fun tmp => c102516 m tmp n324)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c102531 m tmp n324)
  have n1406 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => c102212 m tmp n328)
  have n2516 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c102105 m tmp n328)
  have n1430 : ¬ m.v 10 = m.v 183 := (fun tmp => neg_eq_left tmp n1431)
  have n1034 : ¬ m.v 15 = m.v 183 := (fun tmp => neg_eq_left tmp n1030)
  have n1071 : ¬ m.v 14 = m.v 183 := (fun tmp => neg_eq_left tmp n1067)
  have n1042 : ¬ m.v 23 ≤ m.v 119 := (fun tmp => neg_trans p337 tmp n196)
  have n2540 : ¬ m.v 10 = m.v 55 := (fun tmp => neg_eq_left tmp n2541)
  have n1079 : ¬ m.v 22 ≤ m.v 119 := (fun tmp => neg_trans p339 tmp n196)
  have p1080 : m.v 119 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p195 p339 tmp)
  have n2552 : ¬ m.v 14 = m.v 23 := (fun tmp => neg_eq_left tmp n2553)
  have n1442 : ¬ m.v 22 = m.v 87 := (fun tmp => neg_eq_left tmp n1443)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c101291 m tmp n185)
  have n1764 : ¬ m.v 10 ≤ m.v 111 := (fun tmp => c101276 m tmp n185)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c100973 m tmp n193)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c100902 m n193 tmp)
  have n1776 : ¬ m.v 13 ≤ m.v 87 := (fun tmp => c100950 m tmp n193)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have n1800 : ¬ m.v 10 = m.v 119 := (fun tmp => neg_eq_left tmp n1801)
  have n1812 : ¬ m.v 14 = m.v 87 := (fun tmp => neg_eq_left tmp n1813)
  have p289 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n290 tmp)
  have p295 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have n997 : ¬ m.v 15 = m.v 175 := (fun tmp => neg_eq_left tmp n993)
  have n1393 : ¬ m.v 10 = m.v 175 := (fun tmp => neg_eq_left tmp n1394)
  have n1070 : ¬ m.v 13 = m.v 175 := (fun tmp => neg_eq_left tmp n1065)
  have n1005 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans p323 tmp n183)
  have n2503 : ¬ m.v 10 = m.v 47 := (fun tmp => neg_eq_left tmp n2504)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have n1405 : ¬ m.v 21 = m.v 87 := (fun tmp => neg_eq_left tmp n1406)
  have n2515 : ¬ m.v 13 = m.v 23 := (fun tmp => neg_eq_left tmp n2516)
  have n1046 : ¬ m.v 23 = m.v 119 := (fun tmp => neg_eq_left tmp n1042)
  have n1083 : ¬ m.v 22 = m.v 119 := (fun tmp => neg_eq_left tmp n1079)
  have n1082 : ¬ m.v 21 = m.v 111 := (fun tmp => c1381 m tmp p1080)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n1763 : ¬ m.v 10 = m.v 111 := (fun tmp => neg_eq_left tmp n1764)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have n1775 : ¬ m.v 13 = m.v 87 := (fun tmp => neg_eq_left tmp n1776)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c681 m tmp p635)
  have p1831 : m.v 166 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p837 p289 tmp)
  have n1009 : ¬ m.v 23 = m.v 111 := (fun tmp => neg_eq_left tmp n1005)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have p437 : m.hi 815 := Classical.byContradiction (fun tmp => c698 m p396 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have n660 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c710 m p396 tmp)
  have n699 : ¬ m.v 103 ≤ m.v 101 := (fun tmp => c752 m p437 tmp)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have n1238 : ¬ m.v 47 ≤ m.v 93 := (fun tmp => neg_trans p182 tmp n658)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => neg_trans p184 tmp n658)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c105172 m tmp n660)
  have p700 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n699)
  have p1239 : m.v 93 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p659 p182 tmp)
  have n1243 : ¬ m.v 47 = m.v 93 := (fun tmp => neg_eq_left tmp n1238)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n1427 : ¬ m.v 31 = m.v 93 := (fun tmp => neg_eq_left tmp n1421)
  have p1424 : m.v 101 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p700 p155 tmp)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c107587 m tmp n1243 p1239 n1427 n2737 n2725 p190 p188 p182 n1985 n1997 n2009)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c482 m p411 tmp)
  have p445 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n444)
  have p459 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n458)
  have n220 : ¬ m.hi 669 := (fun tmp => c107671 m tmp n194)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have n1788 : ¬ m.v 15 ≤ m.v 85 := (fun tmp => neg_trans p1604 tmp n500)
  have n1787 : ¬ m.v 15 = m.v 85 := (fun tmp => neg_eq_left tmp n1788)
  have n246 : ¬ m.hi 671 := (fun tmp => c107672 m tmp n194)
  have n233 : ¬ m.hi 670 := (fun tmp => c529 m tmp n246)
  have n512 : ¬ m.v 83 ≤ m.v 86 := (fun tmp => c541 m n233 tmp)
  have n1825 : ¬ m.v 15 ≤ m.v 86 := (fun tmp => neg_trans p1604 tmp n512)
  have n1824 : ¬ m.v 15 = m.v 86 := (fun tmp => neg_eq_left tmp n1825)
  have n985 : ¬ m.v 39 = m.v 87 := (fun tmp => c107694 m tmp n194)
  have p1094 : m.v 39 = m.v 84 := Classical.byContradiction (fun tmp => c107688 m n985 tmp n194)
  have p1088 : m.v 39 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1094 tmp)
  have p1089 : m.v 84 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_eq_right p1094 tmp)
  have n1095 : ¬ m.v 47 = m.v 85 := (fun tmp => c1428 m p1094 tmp)
  have n1096 : ¬ m.v 55 = m.v 86 := (fun tmp => c1429 m p1094 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p1424 p1088 tmp)
  have p553 : m.v 167 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p289 p1088 tmp)
  have p541 : m.v 166 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p1831 p1088 tmp)
  have p1345 : m.v 84 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p1089 p295 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c565 m tmp p533)
  have n287 : ¬ m.hi 679 := (fun tmp => c590 m tmp p553)
  have n273 : ¬ m.hi 678 := (fun tmp => c576 m tmp p541)
  have n536 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c568 m n259 tmp)
  have n560 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c597 m n287 tmp)
  have n548 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c583 m n273 tmp)
  have n1418 : ¬ m.v 23 ≤ m.v 85 := (fun tmp => neg_trans p1345 tmp n536)
  have n981 : ¬ m.v 39 ≤ m.v 87 := (fun tmp => neg_trans p1089 tmp n560)
  have n1455 : ¬ m.v 23 ≤ m.v 86 := (fun tmp => neg_trans p1345 tmp n548)
  have n1417 : ¬ m.v 23 = m.v 85 := (fun tmp => neg_eq_left tmp n1418)
  have n1018 : ¬ m.v 47 ≤ m.v 87 := (fun tmp => neg_trans p445 tmp n981)
  have n1055 : ¬ m.v 55 ≤ m.v 87 := (fun tmp => neg_trans p459 tmp n981)
  have n1454 : ¬ m.v 23 = m.v 86 := (fun tmp => neg_eq_left tmp n1455)
  have n1022 : ¬ m.v 47 = m.v 87 := (fun tmp => neg_eq_left tmp n1018)
  have n1059 : ¬ m.v 55 = m.v 87 := (fun tmp => neg_eq_left tmp n1055)
  have p2564 : m.v 15 = m.v 22 := Classical.byContradiction (fun tmp => c7290 m n1034 n1046 n1059 n1071 n1083 n1096 n1430 n1442 n1454 n1800 n1812 n1824 n2540 n2552 tmp)
  have p2527 : m.v 15 = m.v 21 := Classical.byContradiction (fun tmp => c7289 m n997 n1009 n1022 n1070 n1082 n1095 n1393 n1405 n1417 n1763 n1775 n1787 n2503 n2515 tmp)
  have p2565 : m.v 15 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_left p2564 tmp)
  have p2529 : m.v 21 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2527 tmp)
  exact neg_trans p2529 p2565 n314

theorem c107696 (m : Model) : ¬ m.hi 695 → False := by
  intro n329
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c345 m p194 n329

theorem c107697 (m : Model) : ¬ m.hi 247 → False := by
  intro n330
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c346 m p194 n330

theorem c107698 (m : Model) : m.v 183 ≤ m.v 55 → False := by
  intro p331
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c347 m p194 p331

theorem c107699 (m : Model) : m.v 183 ≤ m.v 23 → False := by
  intro p333
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c349 m p194 p333

theorem c107700 (m : Model) : m.v 183 ≤ m.v 22 → False := by
  intro p335
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c351 m p194 p335

theorem c107701 (m : Model) : m.v 55 ≤ m.v 23 → False := by
  intro p337
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c353 m p194 p337

theorem c107703 (m : Model) : m.v 23 ≤ m.v 22 → False := by
  intro p341
  have p194 : m.hi 183 := Classical.byContradiction (fun tmp => c107695 m tmp)
  exact c357 m p194 p341

theorem c107704 (m : Model) : ¬ m.hi 759 → False := by
  intro n410
  have p329 : m.hi 695 := Classical.byContradiction (fun tmp => c107696 m tmp)
  exact c626 m p329 n410

theorem c107705 (m : Model) : m.v 183 ≤ m.v 119 → False := by
  intro p585
  have p329 : m.hi 695 := Classical.byContradiction (fun tmp => c107696 m tmp)
  exact c627 m p329 p585

theorem c107711 (m : Model) : ¬ m.hi 311 → False := by
  intro n411
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c107697 m tmp)
  exact c433 m p330 n411

theorem c107712 (m : Model) : m.v 247 ≤ m.v 55 → False := by
  intro p412
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c107697 m tmp)
  exact c434 m p330 p412

theorem c107713 (m : Model) : m.v 247 ≤ m.v 31 → False := by
  intro p414
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c107697 m tmp)
  exact c436 m p330 p414

theorem c107714 (m : Model) : m.v 247 ≤ m.v 30 → False := by
  intro p416
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c107697 m tmp)
  exact c438 m p330 p416

theorem c107717 (m : Model) : m.v 31 ≤ m.v 30 → False := by
  intro p422
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c107697 m tmp)
  exact c444 m p330 p422

theorem c107718 (m : Model) : ¬ m.v 55 ≤ m.v 183 → False := by
  intro n332
  have n331 : ¬ m.v 183 ≤ m.v 55 := (fun tmp => c107698 m tmp)
  exact neg_total n332 n331

theorem c107723 (m : Model) : m.v 183 ≤ m.v 95 → False := by
  intro p2301
  have n333 : ¬ m.v 183 ≤ m.v 23 := (fun tmp => c107699 m tmp)
  exact c106549 m p2301 n333

theorem c107725 (m : Model) : m.v 311 ≤ m.v 23 → False := by
  intro p1660
  have n333 : ¬ m.v 183 ≤ m.v 23 := (fun tmp => c107699 m tmp)
  have p827 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107326 m tmp)
  exact neg_trans p827 p1660 n333

theorem c107729 (m : Model) : m.v 183 ≤ m.v 94 → False := by
  intro p2338
  have n335 : ¬ m.v 183 ≤ m.v 22 := (fun tmp => c107700 m tmp)
  exact c106544 m p2338 n335

theorem c107731 (m : Model) : m.v 311 ≤ m.v 22 → False := by
  intro p1697
  have n335 : ¬ m.v 183 ≤ m.v 22 := (fun tmp => c107700 m tmp)
  have p827 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107326 m tmp)
  exact neg_trans p827 p1697 n335

theorem c107733 (m : Model) : ¬ m.v 23 ≤ m.v 55 → False := by
  intro n338
  have n337 : ¬ m.v 55 ≤ m.v 23 := (fun tmp => c107701 m tmp)
  exact neg_total n338 n337

theorem c107734 (m : Model) : m.v 55 ≤ m.v 159 → False := by
  intro p1573
  have n337 : ¬ m.v 55 ≤ m.v 23 := (fun tmp => c107701 m tmp)
  exact c104009 m p1573 n337

theorem c107741 (m : Model) : ¬ m.v 22 ≤ m.v 23 → False := by
  intro n342
  have n341 : ¬ m.v 23 ≤ m.v 22 := (fun tmp => c107703 m tmp)
  exact neg_total n342 n341

theorem c107745 (m : Model) : ¬ m.hi 823 → False := by
  intro n450
  have p410 : m.hi 759 := Classical.byContradiction (fun tmp => c107704 m tmp)
  exact c713 m p410 n450

theorem c107746 (m : Model) : m.v 247 ≤ m.v 119 → False := by
  intro p663
  have p410 : m.hi 759 := Classical.byContradiction (fun tmp => c107704 m tmp)
  exact c714 m p410 p663

theorem c107747 (m : Model) : m.v 247 ≤ m.v 95 → False := by
  intro p665
  have p410 : m.hi 759 := Classical.byContradiction (fun tmp => c107704 m tmp)
  exact c716 m p410 p665

theorem c107749 (m : Model) : m.v 119 ≤ m.v 95 → False := by
  intro p669
  have p410 : m.hi 759 := Classical.byContradiction (fun tmp => c107704 m tmp)
  exact c720 m p410 p669

theorem c107751 (m : Model) : m.v 95 ≤ m.v 94 → False := by
  intro p673
  have p410 : m.hi 759 := Classical.byContradiction (fun tmp => c107704 m tmp)
  exact c724 m p410 p673

theorem c107752 (m : Model) : ¬ m.v 119 ≤ m.v 183 → False := by
  intro n586
  have n585 : ¬ m.v 183 ≤ m.v 119 := (fun tmp => c107705 m tmp)
  exact neg_total n586 n585

theorem c107767 (m : Model) : ¬ m.hi 375 → False := by
  intro n451
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c107711 m tmp)
  exact c475 m p411 n451

theorem c107770 (m : Model) : m.v 55 ≤ m.v 39 → False := by
  intro p458
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c107711 m tmp)
  exact c482 m p411 p458

theorem c107771 (m : Model) : m.v 55 ≤ m.v 38 → False := by
  intro p460
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c107711 m tmp)
  exact c484 m p411 p460

theorem c107772 (m : Model) : m.v 39 ≤ m.v 38 → False := by
  intro p462
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c107711 m tmp)
  exact c486 m p411 p462

theorem c107773 (m : Model) : ¬ m.v 55 ≤ m.v 247 → False := by
  intro n413
  have n412 : ¬ m.v 247 ≤ m.v 55 := (fun tmp => c107712 m tmp)
  exact neg_total n413 n412

theorem c107775 (m : Model) : m.v 311 ≤ m.v 31 → False := by
  intro p1882
  have n414 : ¬ m.v 247 ≤ m.v 31 := (fun tmp => c107713 m tmp)
  have p876 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107371 m tmp)
  exact neg_trans p876 p1882 n414

theorem c107776 (m : Model) : m.v 375 ≤ m.v 31 → False := by
  intro p1956
  have n414 : ¬ m.v 247 ≤ m.v 31 := (fun tmp => c107713 m tmp)
  have p889 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107421 m tmp)
  exact neg_trans p889 p1956 n414

theorem c107778 (m : Model) : m.v 311 ≤ m.v 30 → False := by
  intro p1919
  have n416 : ¬ m.v 247 ≤ m.v 30 := (fun tmp => c107714 m tmp)
  have p876 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107371 m tmp)
  exact neg_trans p876 p1919 n416

theorem c107779 (m : Model) : m.v 375 ≤ m.v 30 → False := by
  intro p1993
  have n416 : ¬ m.v 247 ≤ m.v 30 := (fun tmp => c107714 m tmp)
  have p889 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107421 m tmp)
  exact neg_trans p889 p1993 n416

theorem c107782 (m : Model) : ¬ m.v 30 ≤ m.v 31 → False := by
  intro n423
  have n422 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c107717 m tmp)
  exact neg_total n423 n422

theorem c107783 (m : Model) : m.v 15 ≤ m.v 30 → False := by
  intro p2787
  have n422 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c107717 m tmp)
  exact c103365 m p2787 n422

theorem c107785 (m : Model) : m.v 183 ≤ m.v 38 → False := by
  intro p1709
  have p332 : m.v 55 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107718 m tmp)
  have n460 : ¬ m.v 55 ≤ m.v 38 := (fun tmp => c107771 m tmp)
  exact neg_trans p332 p1709 n460

theorem c107786 (m : Model) : m.v 183 ≤ m.v 39 → False := by
  intro p1672
  have p332 : m.v 55 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107718 m tmp)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107770 m tmp)
  exact neg_trans p332 p1672 n458

theorem c107798 (m : Model) : m.v 375 ≤ m.v 95 → False := by
  intro p2696
  have n2301 : ¬ m.v 183 ≤ m.v 95 := (fun tmp => c107723 m tmp)
  have p840 : m.v 183 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107382 m tmp)
  exact neg_trans p840 p2696 n2301

theorem c107800 (m : Model) : m.v 23 = m.v 311 → False := by
  intro p1663
  have n1660 : ¬ m.v 311 ≤ m.v 23 := (fun tmp => c107725 m tmp)
  exact neg_eq_right p1663 n1660

theorem c107809 (m : Model) : m.v 375 ≤ m.v 94 → False := by
  intro p2733
  have n2338 : ¬ m.v 183 ≤ m.v 94 := (fun tmp => c107729 m tmp)
  have p840 : m.v 183 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107382 m tmp)
  exact neg_trans p840 p2733 n2338

theorem c107811 (m : Model) : m.v 22 = m.v 311 → False := by
  intro p1700
  have n1697 : ¬ m.v 311 ≤ m.v 22 := (fun tmp => c107731 m tmp)
  exact neg_eq_right p1700 n1697

theorem c107816 (m : Model) : ¬ m.v 158 ≤ m.v 55 → False := by
  intro n1611
  have p338 : m.v 23 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107733 m tmp)
  have p2051 : m.v 158 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107346 m tmp)
  exact neg_trans p2051 p338 n1611

theorem c107825 (m : Model) : ¬ m.v 30 ≤ m.v 23 → False := by
  intro n3158
  have p342 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107741 m tmp)
  exact c103217 m n3158 p342

theorem c107827 (m : Model) : ¬ m.v 86 ≤ m.v 23 → False := by
  intro n1456
  have p342 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107741 m tmp)
  exact c104429 m n1456 p342

theorem c107832 (m : Model) : ¬ m.hi 887 → False := by
  intro n464
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c107745 m tmp)
  exact c755 m p450 n464

theorem c107833 (m : Model) : m.v 311 ≤ m.v 103 → False := by
  intro p704
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c107745 m tmp)
  exact c758 m p450 p704

theorem c107834 (m : Model) : m.v 311 ≤ m.v 102 → False := by
  intro p706
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c107745 m tmp)
  exact c760 m p450 p706

theorem c107835 (m : Model) : m.v 119 ≤ m.v 103 → False := by
  intro p708
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c107745 m tmp)
  exact c762 m p450 p708

theorem c107837 (m : Model) : m.v 103 ≤ m.v 102 → False := by
  intro p712
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c107745 m tmp)
  exact c766 m p450 p712

theorem c107838 (m : Model) : ¬ m.v 119 ≤ m.v 247 → False := by
  intro n664
  have n663 : ¬ m.v 247 ≤ m.v 119 := (fun tmp => c107746 m tmp)
  exact neg_total n664 n663

theorem c107839 (m : Model) : ¬ m.v 95 ≤ m.v 247 → False := by
  intro n666
  have n665 : ¬ m.v 247 ≤ m.v 95 := (fun tmp => c107747 m tmp)
  exact neg_total n666 n665

theorem c107841 (m : Model) : ¬ m.v 95 ≤ m.v 119 → False := by
  intro n670
  have n669 : ¬ m.v 119 ≤ m.v 95 := (fun tmp => c107749 m tmp)
  exact neg_total n670 n669

theorem c107843 (m : Model) : ¬ m.v 94 ≤ m.v 95 → False := by
  intro n674
  have n673 : ¬ m.v 95 ≤ m.v 94 := (fun tmp => c107751 m tmp)
  exact neg_total n674 n673

theorem c107844 (m : Model) : ¬ m.v 119 ≤ m.v 311 → False := by
  intro n703
  have p586 : m.v 119 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107752 m tmp)
  have p827 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107326 m tmp)
  exact neg_trans p586 p827 n703

theorem c107847 (m : Model) : m.v 183 ≤ m.v 103 → False := by
  intro p2412
  have p586 : m.v 119 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107752 m tmp)
  have n708 : ¬ m.v 119 ≤ m.v 103 := (fun tmp => c107835 m tmp)
  exact neg_trans p586 p2412 n708

theorem c107864 (m : Model) : m.v 55 ≤ m.v 47 → False := by
  intro p471
  have p451 : m.hi 375 := Classical.byContradiction (fun tmp => c107767 m tmp)
  exact c495 m p451 p471

theorem c107865 (m : Model) : m.v 55 ≤ m.v 46 → False := by
  intro p473
  have p451 : m.hi 375 := Classical.byContradiction (fun tmp => c107767 m tmp)
  exact c497 m p451 p473

theorem c107866 (m : Model) : m.v 47 ≤ m.v 46 → False := by
  intro p475
  have p451 : m.hi 375 := Classical.byContradiction (fun tmp => c107767 m tmp)
  exact c499 m p451 p475

theorem c107871 (m : Model) : ¬ m.v 39 ≤ m.v 55 → False := by
  intro n459
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107770 m tmp)
  exact neg_total n459 n458

theorem c107873 (m : Model) : ¬ m.v 38 ≤ m.v 39 → False := by
  intro n463
  have n462 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c107772 m tmp)
  exact neg_total n463 n462

theorem c107874 (m : Model) : m.v 247 ≤ m.v 39 → False := by
  intro p1894
  have p413 : m.v 55 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107773 m tmp)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107770 m tmp)
  exact neg_trans p413 p1894 n458


end RectangularCircumradii.Signed.Eight
