import GPEightR19

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c116319 (m : Model) : ¬ m.v 30 = m.v 231 → m.v 28 ≤ m.v 23 → ¬ m.v 94 = m.v 231 → ¬ m.v 92 = m.v 311 → ¬ m.v 92 = m.v 247 → ¬ m.v 92 = m.v 119 → ¬ m.v 46 ≤ m.v 22 → ¬ m.q 166 = 1 → ¬ m.q 158 = 1 → ¬ m.q 230 = 1 → False := by
  intro n2295 p3187 n3035 n2912 n3023 n3540 n355 n314 n268 n409
  have p565 : m.v 157 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116259 m tmp)
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  have p1253 : m.v 101 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116205 m tmp)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c116229 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => c116104 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  have p551 : m.v 156 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116286 m tmp)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n355)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c740 m tmp p356)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n387 : ¬ m.v 55 ≤ m.v 23 := (fun tmp => c805 m p224 tmp)
  have n3533 : ¬ m.v 55 ≤ m.v 28 := (fun tmp => neg_trans tmp p3187 n387)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c115864 m tmp n314)
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c1044 m tmp p500)
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c1019 m n486 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1660 m p488 tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c1972 m p779 tmp)
  have n788 : ¬ m.v 110 ≤ m.v 101 := (fun tmp => c1679 m p488 tmp)
  have n2784 : ¬ m.v 110 ≤ m.v 229 := (fun tmp => neg_trans tmp p690 n788)
  have n2789 : ¬ m.v 110 = m.v 229 := (fun tmp => neg_eq_left tmp n2784)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c115979 m tmp n2789 p694 p687 p923)
  have n316 : ¬ 1 < m.q 230 := (fun tmp => c854 m tmp n410)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c654 m tmp n316)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c553 m tmp n161)
  have n273 : ¬ m.v 22 ≤ m.v 158 := (fun tmp => c562 m p267 tmp)
  have p272 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n273 tmp)
  have p1675 : m.v 158 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p272 p356 tmp)
  have p1672 : m.v 37 ≤ m.v 156 := Classical.byContradiction (fun tmp => c116312 m tmp n355 n314 n268 n409)
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => c106923 m tmp p1675 p1672)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c752 m p208 tmp)
  have n860 : ¬ m.v 158 ≤ m.v 166 := (fun tmp => c116297 m tmp n355 n314 n268 n409)
  have p859 : m.v 166 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_total n860 tmp)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1831 m tmp p859)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c1785 m tmp n704)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c1784 m p837 tmp)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c115799 m tmp n361 n838 n394)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c888 m tmp n425)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c690 m tmp n332)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c590 m p282 tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n286 tmp)
  have p1677 : m.v 159 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p285 p465 tmp)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => c115907 m tmp p1677 p1672)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => c115906 m tmp p1677 p1672)
  have p1086 : m.v 29 = m.v 85 := Classical.byContradiction (fun tmp => c107476 m n562 n1298 tmp n2408 n1668 n1150)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1335 m tmp n425)
  have n634 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c1340 m p631 tmp)
  have n2564 : ¬ m.v 119 ≤ m.v 167 := (fun tmp => c111819 m tmp n634)
  have p866 : m.q 1255 = 1 := Classical.byContradiction (fun tmp => c116311 m tmp n355 n314 n268 n409)
  have p867 : m.v 231 ≤ m.v 167 := Classical.byContradiction (fun tmp => c1852 m p866 tmp)
  have n2786 : ¬ m.v 119 ≤ m.v 231 := (fun tmp => neg_trans tmp p867 n2564)
  have n2790 : ¬ m.v 119 = m.v 231 := (fun tmp => neg_eq_left tmp n2786)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c1845 m tmp p866)
  have p717 : m.q 743 < 1 := Classical.byContradiction (fun tmp => c1527 m tmp n719)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1526 m p717 tmp)
  have p871 : m.v 231 ≤ m.v 156 := Classical.byContradiction (fun tmp => c1860 m p866 tmp)
  have p390 : m.v 22 ≤ m.v 55 := Classical.byContradiction (fun tmp => c108930 m tmp p356)
  have n377 : ¬ m.q 183 < 1 := (fun tmp => c810 m tmp p390)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c791 m n377 tmp)
  have n480 : ¬ m.v 55 ≤ m.v 31 := (fun tmp => c1003 m p380 tmp)
  have p481 : m.v 31 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n480)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have p1344 : m.v 95 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p132 p481 tmp)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n2046 : ¬ m.v 55 ≤ m.v 231 := (fun tmp => c109840 m tmp n427)
  have n2050 : ¬ m.v 55 = m.v 231 := (fun tmp => neg_eq_left tmp n2046)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have p436 : m.v 31 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n437 tmp)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c886 m p423 tmp)
  have p379 : 1 < m.q 695 := Classical.byContradiction (fun tmp => c789 m n377 tmp)
  have p472 : 1 < m.q 759 := Classical.byContradiction (fun tmp => c1432 m p379 tmp)
  have n775 : ¬ m.v 95 ≤ m.v 94 := (fun tmp => c1651 m p472 tmp)
  have p776 : m.v 94 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n775)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c1493 m tmp n704)
  have n712 : ¬ m.v 94 ≤ m.v 102 := (fun tmp => c1512 m p702 tmp)
  have n3559 : ¬ m.v 95 ≤ m.v 102 := (fun tmp => neg_trans p776 tmp n712)
  have n3565 : ¬ m.v 95 = m.v 102 := (fun tmp => neg_eq_left tmp n3559)
  have n708 : ¬ m.v 94 ≤ m.v 230 := (fun tmp => c1504 m p702 tmp)
  have n3043 : ¬ m.v 95 ≤ m.v 230 := (fun tmp => neg_trans p776 tmp n708)
  have n3048 : ¬ m.v 95 = m.v 230 := (fun tmp => neg_eq_left tmp n3043)
  have n706 : ¬ m.v 102 ≤ m.v 230 := (fun tmp => c1500 m p702 tmp)
  have n2823 : ¬ m.v 119 ≤ m.v 230 := (fun tmp => c111646 m tmp n706)
  have n2827 : ¬ m.v 119 = m.v 230 := (fun tmp => neg_eq_left tmp n2823)
  have n2932 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => c111588 m tmp n706)
  have n2937 : ¬ m.v 103 = m.v 230 := (fun tmp => neg_eq_left tmp n2932)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1492 m p702 tmp)
  have n983 : ¬ m.v 302 ≤ m.v 238 := (fun tmp => c2099 m p923 tmp)
  have p984 : m.v 238 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n983)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c570 m p267 tmp)
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n277 tmp)
  have p449 : m.v 30 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p276 p356 tmp)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c938 m tmp p449)
  have p447 : m.v 29 ≤ m.v 238 := Classical.byContradiction (fun tmp => c115996 m tmp n438)
  have p740 : m.v 93 ≤ m.v 238 := Classical.byContradiction (fun tmp => c111156 m p447 tmp)
  have p2759 : m.v 93 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p740 p984 tmp)
  have n2765 : ¬ m.v 95 = m.v 311 := (fun tmp => c6837 m tmp p2759)
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c853 m tmp n410)
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c872 m p408 tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n418 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have n3556 : ¬ m.v 31 ≤ m.v 38 := (fun tmp => neg_trans tmp p417 n484)
  have n3555 : ¬ m.v 31 = m.v 38 := (fun tmp => neg_eq_left tmp n3556)
  have n414 : ¬ m.v 30 ≤ m.v 230 := (fun tmp => c864 m p408 tmp)
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n414 tmp)
  have n2303 : ¬ m.v 31 ≤ m.v 230 := (fun tmp => neg_trans tmp p413 n484)
  have n2308 : ¬ m.v 31 = m.v 230 := (fun tmp => neg_eq_left tmp n2303)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c653 m tmp n316)
  have n324 : ¬ m.v 22 ≤ m.v 38 := (fun tmp => c672 m p313 tmp)
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have p496 : m.v 38 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p323 p356 tmp)
  have n442 : ¬ m.v 238 ≤ m.v 46 := (fun tmp => c925 m p348 tmp)
  have n2145 : ¬ m.v 247 ≤ m.v 46 := (fun tmp => c105398 m tmp n442)
  have n2071 : ¬ m.v 247 ≤ m.v 38 := (fun tmp => neg_trans tmp p496 n2145)
  have n2074 : ¬ m.v 38 = m.v 247 := (fun tmp => neg_eq_right tmp n2071)
  have n786 : ¬ m.v 110 ≤ m.v 102 := (fun tmp => c1675 m p488 tmp)
  have p787 : m.v 102 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n786)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c721 m n345 tmp)
  have n647 : ¬ m.v 174 ≤ m.v 110 := (fun tmp => c1371 m p347 tmp)
  have n2885 : ¬ m.v 247 ≤ m.v 110 := (fun tmp => c113758 m tmp n647)
  have n2811 : ¬ m.v 247 ≤ m.v 102 := (fun tmp => neg_trans tmp p787 n2885)
  have n2814 : ¬ m.v 102 = m.v 247 := (fun tmp => neg_eq_right tmp n2811)
  have p2771 : m.v 101 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p1253 p447 tmp)
  have n2777 : ¬ m.v 103 = m.v 247 := (fun tmp => c6863 m tmp p2771)
  have p2031 : m.v 37 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p402 p447 tmp)
  have n2037 : ¬ m.v 39 = m.v 247 := (fun tmp => c5063 m tmp p2031)
  have n763 : ¬ m.q 759 = 1 := (fun tmp => c1625 m p472 tmp)
  have n450 : ¬ m.v 46 ≤ m.v 29 := (fun tmp => c941 m p348 tmp)
  have p451 : m.v 29 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n450)
  have p1712 : m.v 157 ≤ m.v 46 := Classical.byContradiction (fun tmp => c112718 m tmp p451)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c326 m tmp n161)
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c230 m tmp n115)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c99 m tmp n52)
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c104 m p50 tmp)
  have p54 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n55 tmp)
  have p1157 : m.v 86 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p54 p356 tmp)
  have n657 : ¬ m.v 86 ≤ m.v 85 := (fun tmp => c1391 m p347 tmp)
  have p658 : m.v 85 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total tmp n657)
  have p1194 : m.v 85 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p658 p1157 tmp)
  have n655 : ¬ m.v 110 ≤ m.v 85 := (fun tmp => c1387 m p347 tmp)
  have p656 : m.v 85 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n655)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p565 p656 tmp)
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c229 m tmp n115)
  have n117 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c234 m p112 tmp)
  have p116 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n117 tmp)
  have p1070 : m.v 94 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p116 p276 tmp)
  have n1837 : ¬ m.v 311 ≤ m.v 22 := (fun tmp => c110063 m tmp n355)
  have n2799 : ¬ m.v 311 ≤ m.v 94 := (fun tmp => neg_trans tmp p1070 n1837)
  have n2802 : ¬ m.v 94 = m.v 311 := (fun tmp => neg_eq_right tmp n2799)
  have n1069 : ¬ m.v 22 ≤ m.v 94 := (fun tmp => neg_trans p276 tmp n117)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => neg_eq_left tmp n1069)
  have n119 : ¬ m.v 14 ≤ m.v 94 := (fun tmp => c238 m p112 tmp)
  have n315 : ¬ 1 < m.q 678 := (fun tmp => c1302 m tmp n410)
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c1207 m tmp n315)
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c1212 m p575 tmp)
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_total n578 tmp)
  have n1057 : ¬ m.v 14 ≤ m.v 158 := (fun tmp => neg_trans tmp p577 n119)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => neg_eq_left tmp n1057)
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c1301 m tmp n410)
  have n628 : ¬ m.v 84 ≤ m.v 102 := (fun tmp => c1324 m p617 tmp)
  have p627 : m.v 102 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n628 tmp)
  have p1179 : m.v 102 ≤ m.v 20 := Classical.byContradiction (fun tmp => c103933 m p627 tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c2976 m tmp p1179)
  have n624 : ¬ m.v 84 ≤ m.v 166 := (fun tmp => c1316 m p617 tmp)
  have p623 : m.v 166 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n624 tmp)
  have p1167 : m.v 166 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104488 m p623 tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c2950 m tmp p1167)
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c680 m p313 tmp)
  have n2434 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => c102222 m tmp n328)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => neg_eq_left tmp n2434)
  have n416 : ¬ m.v 28 ≤ m.v 230 := (fun tmp => c868 m p408 tmp)
  have p415 : m.v 230 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n416 tmp)
  have p1685 : m.v 230 ≤ m.v 20 := Classical.byContradiction (fun tmp => c104878 m p415 tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c4210 m tmp p1685)
  have p1315 : m.v 230 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104876 m p415 tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c3310 m tmp p1315)
  have n630 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c1328 m p617 tmp)
  have n1324 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => c103376 m tmp n630)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => neg_eq_left tmp n1324)
  have n1694 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => c103318 m tmp n630)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => neg_eq_left tmp n1694)
  have n59 : ¬ m.v 10 ≤ m.v 86 := (fun tmp => c103288 m tmp n630)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c113 m tmp n59)
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c880 m p408 tmp)
  have n125 : ¬ m.v 11 ≤ m.v 30 := (fun tmp => c102574 m tmp n422)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c251 m tmp n125)
  have n2422 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c102547 m tmp n422)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => neg_eq_left tmp n2422)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c1206 m p575 tmp)
  have p2919 : m.v 102 ≤ m.v 231 := Classical.byContradiction (fun tmp => c116310 m tmp n2912 n3023 n3540 n3533 n3035 n2295 n2790 n718 n2050 p436 n424 n3565 n3048 n2827 n2937 n703 n2765 n3555 n2308 n2074 n2814 n2777 n2037 n763 n2802 n410 n409)
  have p2449 : m.v 102 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p2919 p871 tmp)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => c116317 m tmp p2449 p2452)
  have p1709 : m.v 38 ≤ m.v 156 := Classical.byContradiction (fun tmp => c116318 m tmp p2919 n2295 p3187 n355 n314 n268 n409)
  have p1339 : m.v 38 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p1709 p549 tmp)
  have p1191 : m.v 38 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p1709 p551 tmp)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => c115937 m tmp p1712 p1709)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => c115846 m tmp p1339 p1344)
  have p1187 : m.v 30 = m.v 83 := Classical.byContradiction (fun tmp => c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 tmp n1311 n1323 n1335 n1681 n1693 n1705 n2421 n2433 n2445)
  exact c115951 m p1187 p1191 p1194

theorem c116320 (m : Model) : m.v 28 ≤ m.v 23 → ¬ m.v 94 = m.v 231 → ¬ m.v 92 = m.v 311 → ¬ m.v 92 = m.v 247 → ¬ m.v 92 = m.v 119 → ¬ m.v 46 ≤ m.v 22 → ¬ m.q 166 = 1 → ¬ m.q 158 = 1 → ¬ m.q 230 = 1 → False := by
  intro p3187 n3035 n2912 n3023 n3540 n355 n314 n268 n409
  have n397 : ¬ m.v 37 ≤ m.v 229 := (fun tmp => c116156 m tmp)
  have p396 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => c116188 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c115864 m tmp n314)
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c1044 m tmp p500)
  have p457 : 1 < m.q 303 := Classical.byContradiction (fun tmp => c1021 m n486 tmp)
  have n510 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c1067 m p457 tmp)
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n510)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n355)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c740 m tmp p356)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c752 m p208 tmp)
  have n860 : ¬ m.v 158 ≤ m.v 166 := (fun tmp => c116297 m tmp n355 n314 n268 n409)
  have p859 : m.v 166 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_total n860 tmp)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1831 m tmp p859)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c1785 m tmp n704)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c1784 m p837 tmp)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c115799 m tmp n361 n838 n394)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n2009 : ¬ m.v 47 ≤ m.v 231 := (fun tmp => neg_trans p511 tmp n427)
  have n2013 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_left tmp n2009)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c886 m p423 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have n3519 : ¬ m.v 31 ≤ m.v 37 := (fun tmp => neg_trans tmp p402 n468)
  have n3518 : ¬ m.v 31 = m.v 37 := (fun tmp => neg_eq_left tmp n3519)
  have n2266 : ¬ m.v 31 ≤ m.v 229 := (fun tmp => c115733 m tmp n468)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_left tmp n2266)
  have n460 : ¬ m.v 239 ≤ m.v 31 := (fun tmp => c963 m p364 tmp)
  have n1985 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => c105676 m tmp n460)
  have n1988 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1985)
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c115936 m tmp n486)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c109563 m p498 tmp)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have n2069 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => neg_trans tmp p513 n458)
  have n2073 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n2069)
  have n1997 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => neg_trans tmp p511 n458)
  have n2000 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1997)
  have n371 : ¬ m.v 47 ≤ m.v 23 := (fun tmp => c773 m p208 tmp)
  have p372 : m.v 23 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n371)
  have n1652 : ¬ m.v 239 ≤ m.v 23 := (fun tmp => neg_trans tmp p372 n458)
  have n446 : ¬ m.v 238 ≤ m.v 29 := (fun tmp => c933 m p348 tmp)
  have n2057 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => c105424 m tmp n446)
  have n2061 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n2057)
  have n367 : ¬ m.v 175 ≤ m.v 23 := (fun tmp => c765 m p208 tmp)
  have n1763 : ¬ m.v 303 ≤ m.v 23 := (fun tmp => c114013 m tmp n367)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c951 m p364 tmp)
  have n452 : ¬ m.v 30 ≤ m.v 29 := (fun tmp => c945 m p348 tmp)
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c1019 m n486 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1660 m p488 tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c1972 m p779 tmp)
  have n788 : ¬ m.v 110 ≤ m.v 101 := (fun tmp => c1679 m p488 tmp)
  have n2784 : ¬ m.v 110 ≤ m.v 229 := (fun tmp => neg_trans tmp p690 n788)
  have n2789 : ¬ m.v 110 = m.v 229 := (fun tmp => neg_eq_left tmp n2784)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c115979 m tmp n2789 p694 p687 p923)
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c853 m tmp n410)
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c872 m p408 tmp)
  have n3482 : ¬ m.v 30 ≤ m.v 37 := (fun tmp => neg_trans tmp p500 n418)
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c109556 m p500 tmp)
  have p2156 : m.v 229 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p396 p515 tmp)
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => neg_trans tmp p2156 n510)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => neg_eq_left tmp n2081)
  have n2155 : ¬ m.v 39 ≤ m.v 229 := (fun tmp => neg_trans p515 tmp n397)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => neg_eq_left tmp n2155)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c109806 m p500 tmp)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1078 m tmp n514)
  have n3496 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p3187 n371)
  have n2131 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => neg_trans tmp p3187 n1763)
  have n2242 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => neg_trans tmp p3187 n1652)
  have n3494 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3496)
  have n2135 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n2131)
  have n2246 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2242)
  have p2295 : m.v 30 = m.v 231 := Classical.byContradiction (fun tmp => c116319 m tmp p3187 n3035 n2912 n3023 n3540 n355 n314 n268 n409)
  have p2290 : m.v 30 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2295 tmp)
  have n2143 : ¬ m.v 231 ≤ m.v 37 := (fun tmp => neg_trans p2290 tmp n3482)
  have p2147 : m.v 37 = m.v 231 := Classical.byContradiction (fun tmp => c115879 m p2290 n2013 n427 n424 n2135 n2246 n3494 tmp n2160 n394 n3518 n2086 n2271 n2073 n2000 n452 n455 n1988 n2061 n502)
  exact neg_eq_right p2147 n2143

theorem c116321 (m : Model) : m.v 30 = m.v 156 → ¬ m.v 30 = m.v 86 → m.v 157 ≤ m.v 110 → ¬ m.q 302 < 1 → ¬ m.q 158 = 1 → False := by
  intro p1826 n1087 p2452 n486 n268
  have p605 : m.v 165 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116219 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  have n554 : ¬ m.v 83 ≤ m.v 156 := (fun tmp => c116270 m tmp)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c1019 m n486 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1660 m p488 tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c1972 m p779 tmp)
  have n788 : ¬ m.v 110 ≤ m.v 101 := (fun tmp => c1679 m p488 tmp)
  have n2784 : ¬ m.v 110 ≤ m.v 229 := (fun tmp => neg_trans tmp p690 n788)
  have n2789 : ¬ m.v 110 = m.v 229 := (fun tmp => neg_eq_left tmp n2784)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c115979 m tmp n2789 p694 p687 p923)
  have n316 : ¬ 1 < m.q 230 := (fun tmp => c854 m tmp n410)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c654 m tmp n316)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c553 m tmp n161)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c570 m p267 tmp)
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n277 tmp)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c326 m tmp n161)
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c229 m tmp n115)
  have n117 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c234 m p112 tmp)
  have n1069 : ¬ m.v 22 ≤ m.v 94 := (fun tmp => neg_trans p276 tmp n117)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => neg_eq_left tmp n1069)
  have n119 : ¬ m.v 14 ≤ m.v 94 := (fun tmp => c238 m p112 tmp)
  have n315 : ¬ 1 < m.q 678 := (fun tmp => c1302 m tmp n410)
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c1207 m tmp n315)
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c1212 m p575 tmp)
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_total n578 tmp)
  have n1057 : ¬ m.v 14 ≤ m.v 158 := (fun tmp => neg_trans tmp p577 n119)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => neg_eq_left tmp n1057)
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c230 m tmp n115)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c99 m tmp n52)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116 m p50 tmp)
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c853 m tmp n410)
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c872 m p408 tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n418 tmp)
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c325 m tmp n161)
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c332 m p159 tmp)
  have p163 : m.v 102 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n164 tmp)
  have p1255 : m.v 102 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_trans p163 p417 tmp)
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c1301 m tmp n410)
  have n628 : ¬ m.v 84 ≤ m.v 102 := (fun tmp => c1324 m p617 tmp)
  have p627 : m.v 102 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n628 tmp)
  have p1179 : m.v 102 ≤ m.v 20 := Classical.byContradiction (fun tmp => c103933 m p627 tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c2976 m tmp p1179)
  have n624 : ¬ m.v 84 ≤ m.v 166 := (fun tmp => c1316 m p617 tmp)
  have p623 : m.v 166 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n624 tmp)
  have p1167 : m.v 166 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104488 m p623 tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c2950 m tmp p1167)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c653 m tmp n316)
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c680 m p313 tmp)
  have n2434 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => c102222 m tmp n328)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => neg_eq_left tmp n2434)
  have n416 : ¬ m.v 28 ≤ m.v 230 := (fun tmp => c868 m p408 tmp)
  have p415 : m.v 230 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n416 tmp)
  have p1685 : m.v 230 ≤ m.v 20 := Classical.byContradiction (fun tmp => c104878 m p415 tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c4210 m tmp p1685)
  have p1315 : m.v 230 ≤ m.v 12 := Classical.byContradiction (fun tmp => c104876 m p415 tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c3310 m tmp p1315)
  have n630 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c1328 m p617 tmp)
  have n1324 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => c103376 m tmp n630)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => neg_eq_left tmp n1324)
  have n1694 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => c103318 m tmp n630)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => neg_eq_left tmp n1694)
  have n59 : ¬ m.v 10 ≤ m.v 86 := (fun tmp => c103288 m tmp n630)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c113 m tmp n59)
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c880 m p408 tmp)
  have n125 : ¬ m.v 11 ≤ m.v 30 := (fun tmp => c102574 m tmp n422)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c251 m tmp n125)
  have n2422 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c102547 m tmp n422)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => neg_eq_left tmp n2422)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c1206 m p575 tmp)
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c115935 m tmp n486)
  have p1823 : m.v 165 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p605 p1453 tmp)
  have p1820 : m.v 30 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_eq_left p1826 tmp)
  have p1819 : m.outer 166 := Classical.byContradiction (fun tmp => c4543 m p1826 tmp p1823)
  have p2449 : m.v 102 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p1255 p1820 tmp)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans tmp p1820 n554)
  have n1818 : ¬ m.v 84 ≤ m.v 14 := (fun tmp => c4540 m p1826 p1819 tmp)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => c116317 m tmp p2449 p2452)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p1817 : m.v 14 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1818)
  exact c106912 m p1817 n2445 n1087 n1187 n1074 n1062 n61 n560 n1323 n51 n2433 n1693 n1175 n113 n1681 n576 n2421 n268 n1163 n1311

theorem c116322 (m : Model) : ¬ m.v 231 ≤ m.v 93 → ¬ m.v 92 = m.v 239 → ¬ m.v 92 = m.v 303 → ¬ m.v 92 = m.v 111 → ¬ m.v 101 = m.v 231 → ¬ m.v 111 = m.v 231 → ¬ m.q 743 = 1 → m.v 231 ≤ m.v 103 → ¬ m.v 95 = m.v 101 → ¬ m.v 95 = m.v 229 → ¬ m.v 95 = m.v 303 → ¬ m.v 103 = m.v 239 → ¬ m.v 101 = m.v 239 → ¬ m.v 93 = m.v 303 → ¬ m.q 751 = 1 → False := by
  intro n2994 n2986 n2875 n3503 n2887 n2753 n718 p720 n3528 n3011 n2728 n2740 n2813 n2801 n748
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n2826 : ¬ m.v 111 = m.v 229 := (fun tmp => c116194 m tmp)
  have n2900 : ¬ m.v 103 = m.v 229 := (fun tmp => c116195 m tmp)
  have n2998 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_right tmp n2994)
  have n3510 : ¬ m.v 103 ≤ m.v 93 := (fun tmp => neg_trans p720 tmp n2994)
  have p3515 : m.v 93 = m.v 103 := Classical.byContradiction (fun tmp => c107503 m n2826 n2900 n688 n3011 n748 n2986 n3503 n2998 n718 n2801 n2813 n2887 n3528 n2753 n2740 n2728 n2875 tmp)
  exact neg_eq_right p3515 n3510

theorem c116323 (m : Model) : ¬ m.v 46 ≤ m.v 22 → ¬ m.q 166 = 1 → ¬ m.q 158 = 1 → ¬ m.q 230 = 1 → False := by
  intro n355 n314 n268 n409
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have p692 : m.v 229 ≤ m.v 93 := Classical.byContradiction (fun tmp => c116162 m tmp)
  have p696 : m.v 101 ≤ m.v 93 := Classical.byContradiction (fun tmp => c116167 m tmp)
  have p393 : m.q 229 < 1 := Classical.byContradiction (fun tmp => c116150 m tmp)
  have n550 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c116268 m tmp)
  have n552 : ¬ m.v 84 ≤ m.v 156 := (fun tmp => c116269 m tmp)
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => c116104 m tmp)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c116229 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  have p563 : m.v 157 ≤ m.v 93 := Classical.byContradiction (fun tmp => c116257 m tmp)
  have p565 : m.v 157 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116259 m tmp)
  have n556 : ¬ m.v 84 ≤ m.v 92 := (fun tmp => c116271 m tmp)
  have n1628 : ¬ m.v 29 = m.v 165 := (fun tmp => c116243 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n1764 : ¬ m.v 19 = m.v 229 := (fun tmp => c116203 m tmp)
  have n1616 : ¬ m.v 21 = m.v 229 := (fun tmp => c116200 m tmp)
  have n1653 : ¬ m.v 20 = m.v 229 := (fun tmp => c116198 m tmp)
  have n1665 : ¬ m.v 28 = m.v 165 := (fun tmp => c116244 m tmp)
  have n1776 : ¬ m.v 28 = m.v 157 := (fun tmp => c116246 m tmp)
  have n148 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c115680 m tmp)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c115864 m tmp n314)
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c1044 m tmp p500)
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c1019 m n486 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1660 m p488 tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c1972 m p779 tmp)
  have n788 : ¬ m.v 110 ≤ m.v 101 := (fun tmp => c1679 m p488 tmp)
  have n2784 : ¬ m.v 110 ≤ m.v 229 := (fun tmp => neg_trans tmp p690 n788)
  have n2789 : ¬ m.v 110 = m.v 229 := (fun tmp => neg_eq_left tmp n2784)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c115979 m tmp n2789 p694 p687 p923)
  have n316 : ¬ 1 < m.q 230 := (fun tmp => c854 m tmp n410)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c654 m tmp n316)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c326 m tmp n161)
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c230 m tmp n115)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c99 m tmp n52)
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c104 m p50 tmp)
  have p54 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n55 tmp)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c553 m tmp n161)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c570 m p267 tmp)
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n277 tmp)
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c229 m tmp n115)
  have n117 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c234 m p112 tmp)
  have p116 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n117 tmp)
  have p1070 : m.v 94 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p116 p276 tmp)
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c853 m tmp n410)
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c880 m p408 tmp)
  have p421 : m.v 30 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n422 tmp)
  have n271 : ¬ m.v 30 ≤ m.v 158 := (fun tmp => c558 m p267 tmp)
  have n1807 : ¬ m.v 28 ≤ m.v 158 := (fun tmp => neg_trans p421 tmp n271)
  have n1813 : ¬ m.v 28 = m.v 158 := (fun tmp => neg_eq_left tmp n1807)
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c325 m tmp n161)
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c332 m p159 tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c653 m tmp n316)
  have n324 : ¬ m.v 22 ≤ m.v 38 := (fun tmp => c672 m p313 tmp)
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n324 tmp)
  have n1106 : ¬ m.v 22 ≤ m.v 102 := (fun tmp => neg_trans p323 tmp n164)
  have p1107 : m.v 102 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n1106 tmp)
  have p3138 : m.v 30 ≤ m.v 20 := Classical.byContradiction (fun tmp => c102831 m p421 tmp)
  have n2029 : ¬ m.v 20 ≤ m.v 158 := (fun tmp => neg_trans p3138 tmp n271)
  have n2035 : ¬ m.v 20 = m.v 158 := (fun tmp => neg_eq_left tmp n2029)
  have n273 : ¬ m.v 22 ≤ m.v 158 := (fun tmp => c562 m p267 tmp)
  have p272 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n273 tmp)
  have p163 : m.v 102 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n164 tmp)
  have n318 : ¬ m.v 38 ≤ m.v 166 := (fun tmp => c660 m p313 tmp)
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c876 m p408 tmp)
  have p419 : m.v 38 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n420 tmp)
  have n1696 : ¬ m.v 28 ≤ m.v 166 := (fun tmp => neg_trans p419 tmp n318)
  have n1702 : ¬ m.v 28 = m.v 166 := (fun tmp => neg_eq_left tmp n1696)
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c872 m p408 tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n418 tmp)
  have n1624 : ¬ m.v 30 ≤ m.v 166 := (fun tmp => neg_trans p417 tmp n318)
  have n1629 : ¬ m.v 30 = m.v 166 := (fun tmp => neg_eq_left tmp n1624)
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c860 m p408 tmp)
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n412 tmp)
  have n1612 : ¬ m.v 22 ≤ m.v 230 := (fun tmp => neg_trans tmp p411 n324)
  have p1613 : m.v 230 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n1612 tmp)
  have n1617 : ¬ m.v 22 = m.v 230 := (fun tmp => neg_eq_left tmp n1612)
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c1301 m tmp n410)
  have n624 : ¬ m.v 84 ≤ m.v 166 := (fun tmp => c1316 m p617 tmp)
  have n2017 : ¬ m.v 19 ≤ m.v 166 := (fun tmp => c103385 m tmp n624)
  have n2023 : ¬ m.v 19 = m.v 166 := (fun tmp => neg_eq_left tmp n2017)
  have p317 : m.v 166 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n318 tmp)
  have n3137 : ¬ m.v 20 ≤ m.v 30 := (fun tmp => c102668 m tmp n422)
  have n3136 : ¬ m.v 20 = m.v 30 := (fun tmp => neg_eq_left tmp n3137)
  have n3125 : ¬ m.v 19 ≤ m.v 38 := (fun tmp => c102641 m tmp n420)
  have n3124 : ¬ m.v 19 = m.v 38 := (fun tmp => neg_eq_left tmp n3125)
  have n416 : ¬ m.v 28 ≤ m.v 230 := (fun tmp => c868 m p408 tmp)
  have n1684 : ¬ m.v 20 ≤ m.v 230 := (fun tmp => c102687 m tmp n416)
  have n1690 : ¬ m.v 20 = m.v 230 := (fun tmp => neg_eq_left tmp n1684)
  have n1795 : ¬ m.v 19 ≤ m.v 230 := (fun tmp => c102656 m tmp n416)
  have n1801 : ¬ m.v 19 = m.v 230 := (fun tmp => neg_eq_left tmp n1795)
  have p789 : m.v 101 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n788)
  have p2785 : m.v 229 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p690 p789 tmp)
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c115935 m tmp n486)
  have p1490 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => c111390 m p1453 tmp)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c742 m tmp n355)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n355)
  have n495 : ¬ m.v 46 ≤ m.v 38 := (fun tmp => neg_trans tmp p323 n355)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c740 m tmp p356)
  have p3433 : m.v 22 ≤ m.v 47 := Classical.byContradiction (fun tmp => c108929 m tmp p356)
  have p390 : m.v 22 ≤ m.v 55 := Classical.byContradiction (fun tmp => c108930 m tmp p356)
  have p1836 : m.v 22 ≤ m.v 311 := Classical.byContradiction (fun tmp => c108931 m tmp p356)
  have p1675 : m.v 158 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p272 p356 tmp)
  have p2008 : m.v 230 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1613 p356 tmp)
  have p1416 : m.v 102 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1107 p356 tmp)
  have p1305 : m.v 94 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1070 p356 tmp)
  have p1157 : m.v 86 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p54 p356 tmp)
  have n487 : ¬ m.q 302 = 1 := (fun tmp => c1038 m tmp n495)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c721 m n345 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have p193 : 1 < m.q 174 := Classical.byContradiction (fun tmp => c717 m tmp n345 n346)
  have n377 : ¬ m.q 183 < 1 := (fun tmp => c810 m tmp p390)
  have p2576 : m.v 86 ≤ m.v 311 := Classical.byContradiction (fun tmp => neg_trans p54 p1836 tmp)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c1015 m tmp n486 n487)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1368 m p347 tmp)
  have n647 : ¬ m.v 174 ≤ m.v 110 := (fun tmp => c1371 m p347 tmp)
  have n649 : ¬ m.v 174 ≤ m.v 86 := (fun tmp => c1375 m p347 tmp)
  have n653 : ¬ m.v 110 ≤ m.v 86 := (fun tmp => c1383 m p347 tmp)
  have n655 : ¬ m.v 110 ≤ m.v 85 := (fun tmp => c1387 m p347 tmp)
  have n657 : ¬ m.v 86 ≤ m.v 85 := (fun tmp => c1391 m p347 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n442 : ¬ m.v 238 ≤ m.v 46 := (fun tmp => c925 m p348 tmp)
  have n450 : ¬ m.v 46 ≤ m.v 29 := (fun tmp => c941 m p348 tmp)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c752 m p208 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n349 : ¬ m.v 174 ≤ m.v 46 := (fun tmp => c727 m p193 tmp)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c791 m n377 tmp)
  have n489 : ¬ m.v 302 ≤ m.v 46 := (fun tmp => c1023 m p441 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n735 : ¬ m.v 238 ≤ m.v 110 := (fun tmp => c1565 m p440 tmp)
  have n739 : ¬ m.v 238 ≤ m.v 93 := (fun tmp => c1573 m p440 tmp)
  have n745 : ¬ m.v 94 ≤ m.v 93 := (fun tmp => c1585 m p440 tmp)
  have p648 : m.v 110 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n647)
  have p650 : m.v 86 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n649)
  have p654 : m.v 86 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n653)
  have p656 : m.v 85 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n655)
  have p658 : m.v 85 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total tmp n657)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have p443 : m.v 46 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n442)
  have p451 : m.v 29 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n450)
  have n391 : ¬ m.v 23 ≤ m.v 22 := (fun tmp => c813 m p224 tmp)
  have p350 : m.v 46 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n349)
  have n480 : ¬ m.v 55 ≤ m.v 31 := (fun tmp => c1003 m p380 tmp)
  have p490 : m.v 46 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n489)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have n760 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c1619 m p456 tmp)
  have p736 : m.v 110 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n735)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c105433 m tmp n739)
  have p3155 : m.v 229 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_trans p2785 p648 tmp)
  have p2465 : m.v 86 ≤ m.v 247 := Classical.byContradiction (fun tmp => c110834 m p650 tmp)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p565 p656 tmp)
  have p1194 : m.v 85 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p658 p1157 tmp)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => neg_trans tmp p1490 n458)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have p2734 : m.v 102 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p1416 p443 tmp)
  have p1712 : m.v 157 ≤ m.v 46 := Classical.byContradiction (fun tmp => c112718 m tmp p451)
  have p392 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n391)
  have p3118 : m.v 230 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_trans p2008 p350 tmp)
  have p481 : m.v 31 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n480)
  have p2722 : m.v 94 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p1305 p490 tmp)
  have n2416 : ¬ m.v 111 ≤ m.v 159 := (fun tmp => c116059 m tmp n748 p687)
  have n3006 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => neg_trans tmp p692 n760)
  have n3522 : ¬ m.v 95 ≤ m.v 101 := (fun tmp => neg_trans tmp p696 n760)
  have p2921 : m.v 110 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104024 m p736 tmp)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => c6773 m tmp p2734)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => c6747 m tmp p2722)
  have p2417 : m.v 159 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n2416 tmp)
  have n3011 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n3006)
  have n3528 : ¬ m.v 95 = m.v 101 := (fun tmp => neg_eq_left tmp n3522)
  have p2454 : m.v 159 ≤ m.v 119 := Classical.byContradiction (fun tmp => c112988 m tmp p2417)
  have n860 : ¬ m.v 158 ≤ m.v 166 := (fun tmp => c116297 m tmp n355 n314 n268 n409)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1833 m tmp n860)
  have p859 : m.v 166 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_total n860 tmp)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => c115931 m tmp n409 n268 n314 n852)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1831 m tmp p859)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c1785 m tmp n704)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c1784 m p837 tmp)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => c115787 m tmp n838 p393)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c115799 m tmp n361 n838 n394)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c888 m tmp n425)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1335 m tmp n425)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1336 m tmp n425)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c690 m tmp n332)
  have n634 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c1340 m p631 tmp)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1240 m tmp n331)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n427 tmp)
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c360 m tmp n177)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c587 m tmp n177)
  have p633 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n634 tmp)
  have n2527 : ¬ m.v 111 ≤ m.v 167 := (fun tmp => c111788 m tmp n634)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c263 m tmp n131)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c590 m p282 tmp)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n286 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have p1677 : m.v 159 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p285 p465 tmp)
  have p1344 : m.v 95 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p132 p481 tmp)
  have p866 : m.q 1255 = 1 := Classical.byContradiction (fun tmp => c116311 m tmp n355 n314 n268 n409)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c1845 m tmp p866)
  have p867 : m.v 231 ≤ m.v 167 := Classical.byContradiction (fun tmp => c1852 m p866 tmp)
  have p870 : m.v 159 ≤ m.v 231 := Classical.byContradiction (fun tmp => c1855 m p866 tmp)
  have p872 : m.v 156 ≤ m.v 231 := Classical.byContradiction (fun tmp => c1859 m p866 tmp)
  have p717 : m.q 743 < 1 := Classical.byContradiction (fun tmp => c1527 m tmp n719)
  have p720 : m.v 231 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p867 p633 tmp)
  have n2749 : ¬ m.v 111 ≤ m.v 231 := (fun tmp => neg_trans tmp p867 n2527)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p870 p426 tmp)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1526 m p717 tmp)
  have n2753 : ¬ m.v 111 = m.v 231 := (fun tmp => neg_eq_left tmp n2749)
  have p1672 : m.v 37 ≤ m.v 156 := Classical.byContradiction (fun tmp => c116312 m tmp n355 n314 n268 n409)
  have n1303 : ¬ m.v 92 ≤ m.v 37 := (fun tmp => neg_trans tmp p1672 n550)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans tmp p1672 n552)
  have p2142 : m.v 37 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p1672 p872 tmp)
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => c106923 m tmp p1675 p1672)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => c115906 m tmp p1677 p1672)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => c115907 m tmp p1677 p1672)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => neg_eq_right tmp n1303)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have p1086 : m.v 29 = m.v 85 := Classical.byContradiction (fun tmp => c107476 m n562 n1298 tmp n2408 n1668 n1150)
  have p1081 : m.v 85 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_right p1086 tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => c115941 m tmp p1712 p1081 p3118 p849 n2011 n838 n1308 n1776 n1665 n1653 n1616 n1764 n688 n394 n1628 n556 p565 p563 p317 n1160 n604 n486)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => c116314 m tmp n1087 p1344 n284 p2454 p1194 p163)
  have n2883 : ¬ m.v 231 ≤ m.v 101 := (fun tmp => neg_trans p2142 tmp n148)
  have n2887 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_right tmp n2883)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => c116321 m tmp n1087 p2452 n486 n268)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c101093 m n268 n314 n409 n852 n1617 n1629 n1642 n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 tmp)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have n3152 : ¬ m.v 86 ≤ m.v 92 := (fun tmp => c115933 m p3148 tmp p3155)
  have p3495 : m.v 28 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p3150 p3433 tmp)
  have p3532 : m.v 28 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p3150 p390 tmp)
  have p3187 : m.v 28 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p3150 p392 tmp)
  have n2908 : ¬ m.v 311 ≤ m.v 92 := (fun tmp => neg_trans p2576 tmp n3152)
  have n3461 : ¬ m.v 110 ≤ m.v 92 := (fun tmp => neg_trans p654 tmp n3152)
  have n3019 : ¬ m.v 247 ≤ m.v 92 := (fun tmp => neg_trans p2465 tmp n3152)
  have n3503 : ¬ m.v 92 = m.v 111 := (fun tmp => c8625 m tmp p3495)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => c112031 m tmp n3461)
  have n2982 : ¬ m.v 239 ≤ m.v 92 := (fun tmp => neg_trans p2921 tmp n3461)
  have n2875 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_right tmp n2871)
  have n2986 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_right tmp n2982)
  have p2994 : m.v 231 ≤ m.v 93 := Classical.byContradiction (fun tmp => c116322 m tmp n2986 n2875 n3503 n2887 n2753 n718 p720 n3528 n3011 n2728 n2740 n2813 n2801 n748)
  have n2912 : ¬ m.v 92 = m.v 311 := (fun tmp => neg_eq_right tmp n2908)
  have n3030 : ¬ m.v 94 ≤ m.v 231 := (fun tmp => neg_trans tmp p2994 n745)
  have n3035 : ¬ m.v 94 = m.v 231 := (fun tmp => neg_eq_left tmp n3030)
  have n3023 : ¬ m.v 92 = m.v 247 := (fun tmp => neg_eq_right tmp n3019)
  have p3540 : m.v 92 = m.v 119 := Classical.byContradiction (fun tmp => c116320 m p3187 n3035 n2912 n3023 tmp n355 n314 n268 n409)
  exact c8715 m p3540 p3532

theorem c116329 (m : Model) : ¬ m.v 38 ≤ m.v 92 → ¬ m.v 14 = m.v 28 → ¬ m.q 742 = 1 → ¬ 1 < m.q 742 → ¬ m.q 230 = 1 → False := by
  intro n1339 n2778 n703 n410 n409
  have n316 : ¬ 1 < m.q 230 := (fun tmp => c854 m tmp n410)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c653 m tmp n316)
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c853 m tmp n410)
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c876 m p408 tmp)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_left tmp n1339)
  exact c115966 m n703 n1339 n2778 n1345 n420 n409 p313

theorem c116331 (m : Model) : ¬ m.v 83 ≤ m.v 13 → ¬ m.v 30 = m.v 83 → ¬ m.v 14 = m.v 19 → ¬ m.v 30 = m.v 86 → m.v 22 ≤ m.v 13 → m.v 14 ≤ m.v 13 → ¬ m.v 22 = m.v 94 → ¬ m.v 14 = m.v 158 → ¬ m.v 11 = m.v 158 → ¬ m.v 11 = m.v 22 → ¬ m.v 10 = m.v 158 → ¬ m.v 19 = m.v 94 → ¬ m.v 10 = m.v 94 → ¬ m.v 19 = m.v 86 → ¬ m.v 11 = m.v 86 → ¬ m.q 86 = 1 → ¬ m.q 158 = 1 → ¬ m.q 94 = 1 → ¬ m.v 10 = m.v 30 → ¬ m.q 670 = 1 → False := by
  intro n1670 n1187 n2445 n1087 p2620 p204 n1074 n1062 n1163 n2433 n1311 n1175 n1681 n1323 n1693 n51 n268 n113 n2421 n576
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans tmp p2620 n1670)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => neg_trans tmp p204 n1670)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  exact c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 n1705 n2421 n2433 n2445

theorem c116332 (m : Model) : m.v 37 = m.v 156 → m.v 83 ≤ m.v 13 → m.v 158 ≤ m.v 46 → False := by
  intro p1678 p1670 p1675
  have p1671 : m.outer 157 := Classical.byContradiction (fun tmp => c4183 m p1678 tmp p1675)
  exact c4180 m p1678 p1671 p1670

theorem c116334 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.v 157 = m.v 167 → ¬ m.v 157 = m.v 231 → ¬ m.v 165 = m.v 231 → ¬ m.q 1255 = 1 → ¬ m.v 156 = m.v 175 → ¬ m.q 1254 = 1 → ¬ m.v 230 ≤ m.v 156 → ¬ m.v 156 = m.v 239 → ¬ m.v 156 = m.v 303 → 1 < m.q 1262 → False := by
  intro n838 n3516 n3368 n3257 n866 n3504 n852 n857 n3356 n3245 p734
  have p607 : m.v 165 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116222 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have p749 : 1 < m.q 1263 := Classical.byContradiction (fun tmp => c1880 m p734 tmp)
  have n901 : ¬ m.v 175 ≤ m.v 159 := (fun tmp => c1925 m p749 tmp)
  have p902 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n901)
  have n905 : ¬ m.v 159 ≤ m.v 157 := (fun tmp => c1933 m p749 tmp)
  have n3376 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => c116094 m tmp p607 n394 n905)
  have n3191 : ¬ m.v 175 ≤ m.v 229 := (fun tmp => neg_trans p902 tmp n3376)
  have n3196 : ¬ m.v 175 = m.v 229 := (fun tmp => neg_eq_left tmp n3191)
  have n881 : ¬ m.v 238 ≤ m.v 174 := (fun tmp => c1881 m p734 tmp)
  have p882 : m.v 174 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n881)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c115978 m n838 n394 tmp p607)
  have n3123 : ¬ m.v 175 = m.v 231 := (fun tmp => c115897 m tmp n838 n857 n852 n394 n881)
  have p840 : m.v 165 ≤ m.v 229 := Classical.byContradiction (fun tmp => c115898 m tmp n3123 n838 n3516 n3368 n3257 n3504 n3245 n3356 n866 n3196 p882)
  exact c1788 m p837 p840

theorem c116337 (m : Model) : m.v 21 = m.v 83 → m.v 95 ≤ m.v 47 → ¬ m.v 29 = m.v 92 → ¬ m.v 13 = m.v 28 → ¬ m.v 13 = m.v 92 → False := by
  intro p1298 p1307 n1419 n2741 n2001
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => c115730 m tmp)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => c115698 m tmp)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => c115729 m tmp)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => c116212 m tmp)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => c116210 m tmp)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => c116207 m tmp)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => c116197 m tmp)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => c116196 m tmp)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => c116199 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => c115723 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have p700 : m.v 93 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116171 m tmp)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => c3302 m p1298 tmp)
  have n1302 : ¬ m.v 37 ≤ m.v 92 := (fun tmp => c106944 m p1298 p1307 tmp)
  have p1271 : m.v 37 = m.v 93 := Classical.byContradiction (fun tmp => c107481 m n1406 n1295 n2741 n688 n394 n1977 n145 n1246 n1283 n1394 n1258 tmp n1419 n1989 n2001 n2717 n2729 n1308)
  have n1265 : ¬ m.v 37 ≤ m.v 93 := (fun tmp => neg_trans tmp p700 n1302)
  exact neg_eq_left p1271 n1265

theorem c116338 (m : Model) : ¬ m.v 37 ≤ m.v 84 → ¬ m.v 29 = m.v 92 → ¬ m.v 13 = m.v 28 → ¬ m.v 13 = m.v 92 → False := by
  intro n1154 n1419 n2741 n2001
  have p555 : m.v 92 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116288 m tmp)
  have p3103 : m.v 93 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116278 m tmp)
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => c115730 m tmp)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => c115698 m tmp)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => c115729 m tmp)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => c116212 m tmp)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => c116210 m tmp)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => c116207 m tmp)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => c116197 m tmp)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => c116196 m tmp)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => c116199 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => c115723 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n1302 : ¬ m.v 37 ≤ m.v 92 := (fun tmp => neg_trans tmp p555 n1154)
  have n1265 : ¬ m.v 37 ≤ m.v 93 := (fun tmp => neg_trans tmp p3103 n1154)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => neg_eq_left tmp n1302)
  have n1271 : ¬ m.v 37 = m.v 93 := (fun tmp => neg_eq_left tmp n1265)
  exact c107481 m n1406 n1295 n2741 n688 n394 n1977 n145 n1246 n1283 n1394 n1258 n1271 n1419 n1989 n2001 n2717 n2729 n1308

theorem c116340 (m : Model) : m.q 166 < 1 → ¬ m.v 86 ≤ m.v 46 → m.v 85 ≤ m.v 37 → False := by
  intro p313 n1157 p1118
  have p1156 : m.v 46 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total tmp n1157)
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c648 m tmp p313)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c650 m p313 tmp)
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c326 m tmp n161)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c115864 m tmp n314)
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c230 m tmp n115)
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c1044 m tmp p500)
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c99 m tmp n52)
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c115936 m tmp n486)
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c104 m p50 tmp)
  have p1194 : m.v 85 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1118 p498 tmp)
  have p54 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n55 tmp)
  have n356 : ¬ m.v 22 ≤ m.v 46 := (fun tmp => neg_trans tmp p1156 n55)
  have n657 : ¬ m.v 86 ≤ m.v 85 := (fun tmp => neg_trans tmp p1194 n1157)
  have p658 : m.v 85 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p1194 p1156 tmp)
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p1156 p54 tmp)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c741 m tmp n356)
  have n646 : ¬ m.q 686 = 1 := (fun tmp => c1394 m tmp n657)
  have n645 : ¬ m.q 686 < 1 := (fun tmp => c1392 m tmp p658)
  have n193 : ¬ 1 < m.q 174 := (fun tmp => c739 m tmp p355)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c717 m n193 tmp n346)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c1363 m tmp n645 n646)
  have n350 : ¬ m.v 46 ≤ m.v 174 := (fun tmp => c728 m p345 tmp)
  have n649 : ¬ m.v 174 ≤ m.v 86 := (fun tmp => c1375 m p347 tmp)
  have n650 : ¬ m.v 86 ≤ m.v 174 := (fun tmp => neg_trans p1156 tmp n350)
  exact neg_total n650 n649

theorem c116342 (m : Model) : ¬ m.q 166 < 1 → False := by
  intro n313
  have p400 : m.v 229 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116204 m tmp)
  have p2351 : m.v 229 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116251 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have p315 : 1 < m.q 678 := Classical.byContradiction (fun tmp => c651 m n313 tmp)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c653 m n313 tmp)
  have p410 : 1 < m.q 742 := Classical.byContradiction (fun tmp => c1302 m p315 tmp)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c1304 m p315 tmp)
  have n415 : ¬ m.v 230 ≤ m.v 28 := (fun tmp => c867 m p316 tmp)
  have n655 : ¬ m.v 110 ≤ m.v 85 := (fun tmp => c1387 m p347 tmp)
  have n993 : ¬ m.v 230 ≤ m.v 229 := (fun tmp => neg_trans tmp p400 n415)
  have n2784 : ¬ m.v 110 ≤ m.v 229 := (fun tmp => neg_trans tmp p2351 n655)
  have n982 : ¬ m.q 1838 = 1 := (fun tmp => c2122 m tmp n993)
  have n2789 : ¬ m.v 110 = m.v 229 := (fun tmp => neg_eq_left tmp n2784)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c107473 m tmp n982)
  exact c115979 m p410 n2789 p694 p687 p923

theorem c116343 (m : Model) : 1 < m.q 166 → False := by
  intro p161
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c648 m p161 p313

theorem c116344 (m : Model) : m.q 166 = 1 → False := by
  intro p314
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c650 m p313 p314

theorem c116345 (m : Model) : m.v 38 ≤ m.v 166 → False := by
  intro p318
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c660 m p313 p318

theorem c116347 (m : Model) : m.v 20 ≤ m.v 166 → False := by
  intro p322
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c668 m p313 p322

theorem c116348 (m : Model) : m.v 22 ≤ m.v 38 → False := by
  intro p324
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c672 m p313 p324

theorem c116349 (m : Model) : m.v 20 ≤ m.v 38 → False := by
  intro p326
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c676 m p313 p326

theorem c116350 (m : Model) : m.v 20 ≤ m.v 22 → False := by
  intro p328
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c680 m p313 p328

theorem c116351 (m : Model) : ¬ m.q 102 < 1 → False := by
  intro n159
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c116343 m tmp)
  exact c325 m n159 n161

theorem c116352 (m : Model) : 1 < m.q 102 → False := by
  intro p115
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c116343 m tmp)
  exact c326 m p115 n161

theorem c116353 (m : Model) : ¬ m.q 158 < 1 → False := by
  intro n267
  have n161 : ¬ 1 < m.q 166 := (fun tmp => c116343 m tmp)
  exact c553 m n267 n161

theorem c116355 (m : Model) : ¬ m.v 37 ≤ m.v 38 → False := by
  intro n500
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  exact c115864 m n500 n314

theorem c116356 (m : Model) : ¬ m.v 166 ≤ m.v 38 → False := by
  intro n317
  have n318 : ¬ m.v 38 ≤ m.v 166 := (fun tmp => c116345 m tmp)
  exact neg_total n318 n317

theorem c116360 (m : Model) : ¬ m.v 166 ≤ m.v 20 → False := by
  intro n321
  have n322 : ¬ m.v 20 ≤ m.v 166 := (fun tmp => c116347 m tmp)
  exact neg_total n322 n321

theorem c116361 (m : Model) : m.v 10 ≤ m.v 166 → False := by
  intro p1423
  have n322 : ¬ m.v 20 ≤ m.v 166 := (fun tmp => c116347 m tmp)
  exact c102213 m p1423 n322

theorem c116362 (m : Model) : m.v 12 ≤ m.v 166 → False := by
  intro p1166
  have n322 : ¬ m.v 20 ≤ m.v 166 := (fun tmp => c116347 m tmp)
  exact c102268 m p1166 n322

theorem c116363 (m : Model) : m.v 19 ≤ m.v 166 → False := by
  intro p2017
  have n322 : ¬ m.v 20 ≤ m.v 166 := (fun tmp => c116347 m tmp)
  exact c102304 m p2017 n322

theorem c116364 (m : Model) : ¬ m.v 38 ≤ m.v 22 → False := by
  intro n323
  have n324 : ¬ m.v 22 ≤ m.v 38 := (fun tmp => c116348 m tmp)
  exact neg_total n324 n323

theorem c116365 (m : Model) : ¬ m.v 38 ≤ m.v 20 → False := by
  intro n325
  have n326 : ¬ m.v 20 ≤ m.v 38 := (fun tmp => c116349 m tmp)
  exact neg_total n326 n325

theorem c116366 (m : Model) : m.v 10 ≤ m.v 38 → False := by
  intro p2533
  have n326 : ¬ m.v 20 ≤ m.v 38 := (fun tmp => c116349 m tmp)
  exact c102198 m p2533 n326

theorem c116367 (m : Model) : m.v 11 ≤ m.v 38 → False := by
  intro p2755
  have n326 : ¬ m.v 20 ≤ m.v 38 := (fun tmp => c116349 m tmp)
  exact c102228 m p2755 n326

theorem c116369 (m : Model) : m.v 19 ≤ m.v 38 → False := by
  intro p3125
  have n326 : ¬ m.v 20 ≤ m.v 38 := (fun tmp => c116349 m tmp)
  exact c102292 m p3125 n326

theorem c116370 (m : Model) : ¬ m.v 22 ≤ m.v 20 → False := by
  intro n327
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c116350 m tmp)
  exact neg_total n328 n327

theorem c116371 (m : Model) : m.v 10 ≤ m.v 22 → False := by
  intro p63
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c116350 m tmp)
  exact c102192 m p63 n328

theorem c116372 (m : Model) : m.v 11 ≤ m.v 22 → False := by
  intro p2434
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c116350 m tmp)
  exact c102222 m p2434 n328

theorem c116373 (m : Model) : m.v 12 ≤ m.v 22 → False := by
  intro p2545
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c116350 m tmp)
  exact c102249 m p2545 n328

theorem c116374 (m : Model) : m.v 19 ≤ m.v 22 → False := by
  intro p281
  have n328 : ¬ m.v 20 ≤ m.v 22 := (fun tmp => c116350 m tmp)
  exact c102286 m p281 n328

theorem c116375 (m : Model) : m.q 102 = 1 → False := by
  intro p160
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c116351 m tmp)
  exact c324 m p159 p160

theorem c116376 (m : Model) : m.v 38 ≤ m.v 102 → False := by
  intro p164
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c116351 m tmp)
  exact c332 m p159 p164

theorem c116378 (m : Model) : m.v 12 ≤ m.v 102 → False := by
  intro p168
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c116351 m tmp)
  exact c340 m p159 p168

theorem c116379 (m : Model) : m.v 14 ≤ m.v 38 → False := by
  intro p170
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c116351 m tmp)
  exact c344 m p159 p170

theorem c116380 (m : Model) : m.v 12 ≤ m.v 14 → False := by
  intro p174
  have p159 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c116351 m tmp)
  exact c352 m p159 p174

theorem c116381 (m : Model) : ¬ m.q 94 < 1 → False := by
  intro n112
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c116352 m tmp)
  exact c229 m n112 n115

theorem c116382 (m : Model) : 1 < m.q 94 → False := by
  intro p52
  have n115 : ¬ 1 < m.q 102 := (fun tmp => c116352 m tmp)
  exact c230 m p52 n115

theorem c116383 (m : Model) : m.q 158 = 1 → False := by
  intro p268
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c116353 m tmp)
  exact c550 m p267 p268

theorem c116384 (m : Model) : m.v 30 ≤ m.v 158 → False := by
  intro p271
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c116353 m tmp)
  exact c558 m p267 p271

theorem c116385 (m : Model) : m.v 22 ≤ m.v 158 → False := by
  intro p273
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c116353 m tmp)
  exact c562 m p267 p273

theorem c116387 (m : Model) : m.v 22 ≤ m.v 30 → False := by
  intro p277
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c116353 m tmp)
  exact c570 m p267 p277

theorem c116388 (m : Model) : m.v 19 ≤ m.v 30 → False := by
  intro p279
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c116353 m tmp)
  exact c574 m p267 p279

theorem c116389 (m : Model) : m.q 302 < 1 → False := by
  intro p486
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact c1044 m p486 p500

theorem c116390 (m : Model) : ¬ m.v 37 ≤ m.v 39 → False := by
  intro n515
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact c109556 m p500 n515

theorem c116393 (m : Model) : m.v 39 ≤ m.v 37 → False := by
  intro p514
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact c109806 m p500 p514

theorem c116398 (m : Model) : m.v 38 ≤ m.v 165 → False := by
  intro p1896
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  have n302 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c115652 m tmp)
  exact neg_trans p500 p1896 n302

theorem c116399 (m : Model) : ¬ m.v 165 ≤ m.v 38 → False := by
  intro n1897
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  have p301 : m.v 165 ≤ m.v 37 := Classical.byContradiction (fun tmp => c115661 m tmp)
  exact neg_trans p301 p500 n1897

theorem c116404 (m : Model) : m.v 38 ≤ m.v 229 → False := by
  intro p2118
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  have n397 : ¬ m.v 37 ≤ m.v 229 := (fun tmp => c116156 m tmp)
  exact neg_trans p500 p2118 n397

theorem c116407 (m : Model) : m.v 14 ≤ m.v 166 → False := by
  intro p1094
  have p317 : m.v 166 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116356 m tmp)
  have n170 : ¬ m.v 14 ≤ m.v 38 := (fun tmp => c116379 m tmp)
  exact neg_trans p1094 p317 n170

theorem c116411 (m : Model) : ¬ m.v 166 ≤ m.v 12 → False := by
  intro n1167
  have p321 : m.v 166 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116360 m tmp)
  exact c104479 m p321 n1167

theorem c116412 (m : Model) : ¬ m.v 166 ≤ m.v 19 → False := by
  intro n2018
  have p321 : m.v 166 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116360 m tmp)
  exact c104480 m p321 n2018

theorem c116413 (m : Model) : m.v 10 = m.v 166 → False := by
  intro p1422
  have n1423 : ¬ m.v 10 ≤ m.v 166 := (fun tmp => c116361 m tmp)
  exact neg_eq_left p1422 n1423

theorem c116414 (m : Model) : m.v 12 = m.v 166 → False := by
  intro p1172
  have n1166 : ¬ m.v 12 ≤ m.v 166 := (fun tmp => c116362 m tmp)
  exact neg_eq_left p1172 n1166

theorem c116415 (m : Model) : m.v 19 = m.v 166 → False := by
  intro p2023
  have n2017 : ¬ m.v 19 ≤ m.v 166 := (fun tmp => c116363 m tmp)
  exact neg_eq_left p2023 n2017

theorem c116416 (m : Model) : m.v 22 ≤ m.v 165 → False := by
  intro p2227
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  have n1896 : ¬ m.v 38 ≤ m.v 165 := (fun tmp => c116398 m tmp)
  exact neg_trans p323 p2227 n1896

theorem c116417 (m : Model) : ¬ m.v 37 ≤ m.v 22 → False := by
  intro n3335
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact neg_trans p500 p323 n3335

theorem c116418 (m : Model) : ¬ m.v 165 ≤ m.v 22 → False := by
  intro n2228
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  have p1897 : m.v 165 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116399 m tmp)
  exact neg_trans p1897 p323 n2228

theorem c116419 (m : Model) : m.v 22 ≤ m.v 102 → False := by
  intro p1106
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c116376 m tmp)
  exact neg_trans p323 p1106 n164

theorem c116421 (m : Model) : ¬ m.v 38 ≤ m.v 11 → False := by
  intro n2756
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116365 m tmp)
  exact c102970 m p325 n2756

theorem c116422 (m : Model) : ¬ m.v 38 ≤ m.v 12 → False := by
  intro n171
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116365 m tmp)
  exact c102971 m p325 n171

theorem c116423 (m : Model) : ¬ m.v 38 ≤ m.v 19 → False := by
  intro n3126
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116365 m tmp)
  exact c102972 m p325 n3126

theorem c116424 (m : Model) : m.v 20 ≤ m.v 102 → False := by
  intro p1178
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116365 m tmp)
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c116376 m tmp)
  exact neg_trans p325 p1178 n164

theorem c116425 (m : Model) : m.v 10 = m.v 38 → False := by
  intro p2532
  have n2533 : ¬ m.v 10 ≤ m.v 38 := (fun tmp => c116366 m tmp)
  exact neg_eq_left p2532 n2533

theorem c116426 (m : Model) : m.v 11 = m.v 38 → False := by
  intro p2754
  have n2755 : ¬ m.v 11 ≤ m.v 38 := (fun tmp => c116367 m tmp)
  exact neg_eq_left p2754 n2755

theorem c116427 (m : Model) : m.v 19 = m.v 38 → False := by
  intro p3124
  have n3125 : ¬ m.v 19 ≤ m.v 38 := (fun tmp => c116369 m tmp)
  exact neg_eq_left p3124 n3125

theorem c116428 (m : Model) : ¬ m.v 22 ≤ m.v 10 → False := by
  intro n62
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact c102468 m p327 n62

theorem c116429 (m : Model) : ¬ m.v 22 ≤ m.v 11 → False := by
  intro n2435
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact c102469 m p327 n2435

theorem c116430 (m : Model) : ¬ m.v 22 ≤ m.v 12 → False := by
  intro n2546
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact c102470 m p327 n2546

theorem c116431 (m : Model) : ¬ m.v 22 ≤ m.v 19 → False := by
  intro n280
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact c102471 m p327 n280

theorem c116432 (m : Model) : m.v 20 ≤ m.v 158 → False := by
  intro p2029
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  have n273 : ¬ m.v 22 ≤ m.v 158 := (fun tmp => c116385 m tmp)
  exact neg_trans p327 p2029 n273

theorem c116433 (m : Model) : m.v 20 ≤ m.v 30 → False := by
  intro p3137
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c116387 m tmp)
  exact neg_trans p327 p3137 n277

theorem c116434 (m : Model) : m.q 86 = 1 → False := by
  intro p51
  have n63 : ¬ m.v 10 ≤ m.v 22 := (fun tmp => c116371 m tmp)
  exact c121 m p51 n63

theorem c116435 (m : Model) : m.v 11 = m.v 22 → False := by
  intro p2433
  have n2434 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => c116372 m tmp)
  exact neg_eq_left p2433 n2434

theorem c116436 (m : Model) : m.v 12 = m.v 22 → False := by
  intro p2544
  have n2545 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c116373 m tmp)
  exact neg_eq_left p2544 n2545

theorem c116437 (m : Model) : ¬ m.v 102 ≤ m.v 38 → False := by
  intro n163
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c116376 m tmp)
  exact neg_total n164 n163

theorem c116439 (m : Model) : m.v 39 ≤ m.v 102 → False := by
  intro p1600
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c116376 m tmp)
  exact c109674 m p1600 n164

theorem c116442 (m : Model) : m.v 10 ≤ m.v 102 → False := by
  intro p1793
  have n168 : ¬ m.v 12 ≤ m.v 102 := (fun tmp => c116378 m tmp)
  exact c101664 m p1793 n168

theorem c116444 (m : Model) : ¬ m.v 38 ≤ m.v 14 → False := by
  intro n169
  have n170 : ¬ m.v 14 ≤ m.v 38 := (fun tmp => c116379 m tmp)
  exact neg_total n170 n169

theorem c116447 (m : Model) : ¬ m.v 14 ≤ m.v 12 → False := by
  intro n173
  have n174 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c116380 m tmp)
  exact neg_total n174 n173

theorem c116450 (m : Model) : m.q 94 = 1 → False := by
  intro p113
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c116381 m tmp)
  exact c226 m p112 p113

theorem c116451 (m : Model) : m.v 30 ≤ m.v 94 → False := by
  intro p117
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c116381 m tmp)
  exact c234 m p112 p117

theorem c116452 (m : Model) : m.v 14 ≤ m.v 94 → False := by
  intro p119
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c116381 m tmp)
  exact c238 m p112 p119

theorem c116454 (m : Model) : m.v 14 ≤ m.v 30 → False := by
  intro p123
  have p112 : m.q 94 < 1 := Classical.byContradiction (fun tmp => c116381 m tmp)
  exact c246 m p112 p123

theorem c116456 (m : Model) : ¬ m.q 86 < 1 → False := by
  intro n50
  have n52 : ¬ 1 < m.q 94 := (fun tmp => c116382 m tmp)
  exact c99 m n50 n52

theorem c116458 (m : Model) : ¬ m.v 158 ≤ m.v 30 → False := by
  intro n270
  have n271 : ¬ m.v 30 ≤ m.v 158 := (fun tmp => c116384 m tmp)
  exact neg_total n271 n270

theorem c116459 (m : Model) : ¬ m.v 158 ≤ m.v 22 → False := by
  intro n272
  have n273 : ¬ m.v 22 ≤ m.v 158 := (fun tmp => c116385 m tmp)
  exact neg_total n273 n272

theorem c116460 (m : Model) : m.v 10 ≤ m.v 158 → False := by
  intro p1312
  have n273 : ¬ m.v 22 ≤ m.v 158 := (fun tmp => c116385 m tmp)
  have p62 : m.v 22 ≤ m.v 10 := Classical.byContradiction (fun tmp => c116428 m tmp)
  exact neg_trans p62 p1312 n273

theorem c116463 (m : Model) : ¬ m.v 30 ≤ m.v 22 → False := by
  intro n276
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c116387 m tmp)
  exact neg_total n277 n276

theorem c116465 (m : Model) : m.v 10 ≤ m.v 30 → False := by
  intro p2422
  have n279 : ¬ m.v 19 ≤ m.v 30 := (fun tmp => c116388 m tmp)
  exact c101963 m p2422 n279

theorem c116466 (m : Model) : ¬ 1 < m.q 814 → False := by
  intro n488
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c116389 m tmp)
  exact c1019 m n486 n488

theorem c116467 (m : Model) : ¬ 1 < m.q 303 → False := by
  intro n457
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c116389 m tmp)
  exact c1021 m n486 n457

theorem c116468 (m : Model) : ¬ m.v 101 ≤ m.v 46 → False := by
  intro n1453
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c116389 m tmp)
  exact c115935 m n1453 n486

theorem c116469 (m : Model) : ¬ m.v 37 ≤ m.v 46 → False := by
  intro n498
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c116389 m tmp)
  exact c115936 m n498 n486

theorem c116472 (m : Model) : m.v 39 ≤ m.v 101 → False := by
  intro p1563
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116390 m tmp)
  have n148 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c115680 m tmp)
  exact neg_trans p515 p1563 n148

theorem c116473 (m : Model) : ¬ m.v 101 ≤ m.v 39 → False := by
  intro n1564
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116390 m tmp)
  have p147 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => c115713 m tmp)
  exact neg_trans p147 p515 n1564

theorem c116474 (m : Model) : ¬ m.v 229 ≤ m.v 39 → False := by
  intro n2156
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116390 m tmp)
  have p396 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => c116188 m tmp)
  exact neg_trans p396 p515 n2156

theorem c116475 (m : Model) : m.v 39 ≤ m.v 229 → False := by
  intro p2155
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116390 m tmp)
  have n397 : ¬ m.v 37 ≤ m.v 229 := (fun tmp => c116156 m tmp)
  exact neg_trans p515 p2155 n397

theorem c116476 (m : Model) : m.q 303 = 1 → False := by
  intro p502
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  exact c1078 m p502 n514

theorem c116484 (m : Model) : m.v 14 = m.v 166 → False := by
  intro p1099
  have n1094 : ¬ m.v 14 ≤ m.v 166 := (fun tmp => c116407 m tmp)
  exact neg_eq_left p1099 n1094

theorem c116486 (m : Model) : m.v 11 = m.v 158 → False := by
  intro p1163
  have p1167 : m.v 166 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116411 m tmp)
  exact c2950 m p1163 p1167

theorem c116487 (m : Model) : m.v 11 = m.v 102 → False := by
  intro p2014
  have p2018 : m.v 166 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116412 m tmp)
  exact c5020 m p2014 p2018

theorem c116489 (m : Model) : m.v 22 = m.v 102 → False := by
  intro p1111
  have n1106 : ¬ m.v 22 ≤ m.v 102 := (fun tmp => c116419 m tmp)
  exact neg_eq_left p1111 n1106

theorem c116493 (m : Model) : m.v 20 = m.v 102 → False := by
  intro p1184
  have n1178 : ¬ m.v 20 ≤ m.v 102 := (fun tmp => c116424 m tmp)
  exact neg_eq_left p1184 n1178

theorem c116494 (m : Model) : ¬ m.v 102 ≤ m.v 20 → False := by
  intro n1179
  have n1178 : ¬ m.v 20 ≤ m.v 102 := (fun tmp => c116424 m tmp)
  exact neg_total n1178 n1179

theorem c116497 (m : Model) : m.v 12 ≤ m.v 30 → False := by
  intro p2767
  have p2546 : m.v 22 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116430 m tmp)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c116387 m tmp)
  exact neg_trans p2546 p2767 n277

theorem c116499 (m : Model) : m.v 20 = m.v 158 → False := by
  intro p2035
  have n2029 : ¬ m.v 20 ≤ m.v 158 := (fun tmp => c116432 m tmp)
  exact neg_eq_left p2035 n2029

theorem c116500 (m : Model) : ¬ m.v 158 ≤ m.v 20 → False := by
  intro n2030
  have n2029 : ¬ m.v 20 ≤ m.v 158 := (fun tmp => c116432 m tmp)
  exact neg_total n2029 n2030

theorem c116501 (m : Model) : m.v 20 = m.v 30 → False := by
  intro p3136
  have n3137 : ¬ m.v 20 ≤ m.v 30 := (fun tmp => c116433 m tmp)
  exact neg_eq_left p3136 n3137

theorem c116507 (m : Model) : m.v 10 = m.v 102 → False := by
  intro p1792
  have n1793 : ¬ m.v 10 ≤ m.v 102 := (fun tmp => c116442 m tmp)
  exact neg_eq_left p1792 n1793

theorem c116512 (m : Model) : ¬ m.v 14 ≤ m.v 10 → False := by
  intro n64
  have p173 : m.v 14 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116447 m tmp)
  exact c101886 m p173 n64

theorem c116514 (m : Model) : ¬ m.v 94 ≤ m.v 30 → False := by
  intro n116
  have n117 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c116451 m tmp)
  exact neg_total n117 n116

theorem c116516 (m : Model) : m.v 10 ≤ m.v 94 → False := by
  intro p1682
  have n119 : ¬ m.v 14 ≤ m.v 94 := (fun tmp => c116452 m tmp)
  have p64 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c116512 m tmp)
  exact neg_trans p64 p1682 n119

theorem c116519 (m : Model) : ¬ m.v 30 ≤ m.v 14 → False := by
  intro n122
  have n123 : ¬ m.v 14 ≤ m.v 30 := (fun tmp => c116454 m tmp)
  exact neg_total n123 n122

theorem c116520 (m : Model) : m.v 22 ≤ m.v 86 → False := by
  intro p55
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c116456 m tmp)
  exact c104 m p50 p55

theorem c116521 (m : Model) : m.v 14 ≤ m.v 86 → False := by
  intro p57
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c116456 m tmp)
  exact c108 m p50 p57

theorem c116523 (m : Model) : m.v 14 ≤ m.v 22 → False := by
  intro p61
  have p50 : m.q 86 < 1 := Classical.byContradiction (fun tmp => c116456 m tmp)
  exact c116 m p50 p61

theorem c116526 (m : Model) : m.v 14 ≤ m.v 158 → False := by
  intro p1057
  have p270 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116458 m tmp)
  have n123 : ¬ m.v 14 ≤ m.v 30 := (fun tmp => c116454 m tmp)
  exact neg_trans p1057 p270 n123

theorem c116527 (m : Model) : m.v 10 = m.v 158 → False := by
  intro p1311
  have n1312 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => c116460 m tmp)
  exact neg_eq_left p1311 n1312

theorem c116528 (m : Model) : m.v 22 ≤ m.v 94 → False := by
  intro p1069
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116463 m tmp)
  have n117 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c116451 m tmp)
  exact neg_trans p276 p1069 n117

theorem c116529 (m : Model) : ¬ m.v 94 ≤ m.v 22 → False := by
  intro n1070
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116463 m tmp)
  have p116 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116514 m tmp)
  exact neg_trans p116 p276 n1070

theorem c116531 (m : Model) : m.v 10 = m.v 30 → False := by
  intro p2421
  have n2422 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c116465 m tmp)
  exact neg_eq_left p2421 n2422

theorem c116534 (m : Model) : ¬ 1 < m.q 1326 → False := by
  intro n779
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c116466 m tmp)
  exact c1660 m p488 n779

theorem c116538 (m : Model) : m.v 110 ≤ m.v 102 → False := by
  intro p786
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c116466 m tmp)
  exact c1675 m p488 p786

theorem c116539 (m : Model) : m.v 110 ≤ m.v 101 → False := by
  intro p788
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c116466 m tmp)
  exact c1679 m p488 p788

theorem c116540 (m : Model) : m.v 102 ≤ m.v 101 → False := by
  intro p790
  have p488 : 1 < m.q 814 := Classical.byContradiction (fun tmp => c116466 m tmp)
  exact c1683 m p488 p790

theorem c116542 (m : Model) : m.v 303 ≤ m.v 39 → False := by
  intro p506
  have p457 : 1 < m.q 303 := Classical.byContradiction (fun tmp => c116467 m tmp)
  exact c1059 m p457 p506

theorem c116543 (m : Model) : m.v 303 ≤ m.v 37 → False := by
  intro p508
  have p457 : 1 < m.q 303 := Classical.byContradiction (fun tmp => c116467 m tmp)
  exact c1063 m p457 p508

theorem c116544 (m : Model) : m.v 47 ≤ m.v 39 → False := by
  intro p510
  have p457 : 1 < m.q 303 := Classical.byContradiction (fun tmp => c116467 m tmp)
  exact c1067 m p457 p510

theorem c116547 (m : Model) : ¬ m.v 101 ≤ m.v 47 → False := by
  intro n1490
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116468 m tmp)
  exact c111390 m p1453 n1490

theorem c116550 (m : Model) : m.v 46 ≤ m.v 229 → False := by
  intro p2044
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116468 m tmp)
  have n691 : ¬ m.v 101 ≤ m.v 229 := (fun tmp => c116144 m tmp)
  exact neg_trans p1453 p2044 n691

theorem c116552 (m : Model) : ¬ m.v 37 ≤ m.v 47 → False := by
  intro n513
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116469 m tmp)
  exact c109563 m p498 n513

theorem c116553 (m : Model) : ¬ m.v 37 ≤ m.v 303 → False := by
  intro n509
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116469 m tmp)
  exact c109565 m n509 p498

theorem c116557 (m : Model) : m.v 47 ≤ m.v 229 → False := by
  intro p2081
  have p2156 : m.v 229 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116474 m tmp)
  have n510 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c116544 m tmp)
  exact neg_trans p2081 p2156 n510

theorem c116558 (m : Model) : m.v 39 = m.v 229 → False := by
  intro p2160
  have n2155 : ¬ m.v 39 ≤ m.v 229 := (fun tmp => c116475 m tmp)
  exact neg_eq_left p2160 n2155

theorem c116559 (m : Model) : m.v 19 = m.v 94 → False := by
  intro p1175
  have p1179 : m.v 102 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116494 m tmp)
  exact c2976 m p1175 p1179

theorem c116560 (m : Model) : m.v 12 = m.v 30 → False := by
  intro p2766
  have n2767 : ¬ m.v 12 ≤ m.v 30 := (fun tmp => c116497 m tmp)
  exact neg_eq_left p2766 n2767

theorem c116561 (m : Model) : m.v 12 = m.v 94 → False := by
  intro p2026
  have p2030 : m.v 158 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116500 m tmp)
  exact c5046 m p2026 p2030

theorem c116565 (m : Model) : m.v 10 = m.v 94 → False := by
  intro p1681
  have n1682 : ¬ m.v 10 ≤ m.v 94 := (fun tmp => c116516 m tmp)
  exact neg_eq_left p1681 n1682

theorem c116567 (m : Model) : ¬ m.v 86 ≤ m.v 22 → False := by
  intro n54
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c116520 m tmp)
  exact neg_total n55 n54

theorem c116568 (m : Model) : m.v 20 ≤ m.v 86 → False := by
  intro p1435
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c116520 m tmp)
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact neg_trans p327 p1435 n55

theorem c116569 (m : Model) : m.v 11 ≤ m.v 86 → False := by
  intro p1694
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c116520 m tmp)
  have p2435 : m.v 22 ≤ m.v 11 := Classical.byContradiction (fun tmp => c116429 m tmp)
  exact neg_trans p2435 p1694 n55

theorem c116570 (m : Model) : m.v 12 ≤ m.v 86 → False := by
  intro p1805
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c116520 m tmp)
  have p2546 : m.v 22 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116430 m tmp)
  exact neg_trans p2546 p1805 n55

theorem c116571 (m : Model) : m.v 19 ≤ m.v 86 → False := by
  intro p1324
  have n55 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c116520 m tmp)
  have p280 : m.v 22 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116431 m tmp)
  exact neg_trans p280 p1324 n55

theorem c116572 (m : Model) : ¬ m.v 86 ≤ m.v 14 → False := by
  intro n56
  have n57 : ¬ m.v 14 ≤ m.v 86 := (fun tmp => c116521 m tmp)
  exact neg_total n57 n56

theorem c116574 (m : Model) : ¬ m.v 22 ≤ m.v 14 → False := by
  intro n60
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  exact neg_total n61 n60

theorem c116575 (m : Model) : m.v 14 = m.v 158 → False := by
  intro p1062
  have n1057 : ¬ m.v 14 ≤ m.v 158 := (fun tmp => c116526 m tmp)
  exact neg_eq_left p1062 n1057

theorem c116576 (m : Model) : m.v 22 = m.v 94 → False := by
  intro p1074
  have n1069 : ¬ m.v 22 ≤ m.v 94 := (fun tmp => c116528 m tmp)
  exact neg_eq_left p1074 n1069

theorem c116579 (m : Model) : ¬ 1 < m.q 1838 → False := by
  intro n923
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c116534 m tmp)
  exact c1972 m p779 n923

theorem c116580 (m : Model) : m.v 302 ≤ m.v 174 → False := by
  intro p924
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c116534 m tmp)
  exact c1975 m p779 p924

theorem c116584 (m : Model) : m.v 174 ≤ m.v 165 → False := by
  intro p932
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c116534 m tmp)
  exact c1991 m p779 p932

theorem c116585 (m : Model) : m.v 166 ≤ m.v 165 → False := by
  intro p934
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c116534 m tmp)
  exact c1995 m p779 p934

theorem c116590 (m : Model) : ¬ m.v 102 ≤ m.v 110 → False := by
  intro n787
  have n786 : ¬ m.v 110 ≤ m.v 102 := (fun tmp => c116538 m tmp)
  exact neg_total n787 n786

theorem c116591 (m : Model) : ¬ m.v 101 ≤ m.v 110 → False := by
  intro n789
  have n788 : ¬ m.v 110 ≤ m.v 101 := (fun tmp => c116539 m tmp)
  exact neg_total n789 n788

theorem c116592 (m : Model) : m.v 110 ≤ m.v 229 → False := by
  intro p2784
  have n788 : ¬ m.v 110 ≤ m.v 101 := (fun tmp => c116539 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  exact neg_trans p2784 p690 n788

theorem c116595 (m : Model) : m.v 102 ≤ m.v 229 → False := by
  intro p2858
  have n790 : ¬ m.v 102 ≤ m.v 101 := (fun tmp => c116540 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  exact neg_trans p2858 p690 n790

theorem c116596 (m : Model) : m.v 102 ≤ m.v 165 → False := by
  intro p2636
  have n790 : ¬ m.v 102 ≤ m.v 101 := (fun tmp => c116540 m tmp)
  have p605 : m.v 165 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116219 m tmp)
  exact neg_trans p2636 p605 n790

theorem c116597 (m : Model) : ¬ m.v 39 ≤ m.v 303 → False := by
  intro n507
  have n506 : ¬ m.v 303 ≤ m.v 39 := (fun tmp => c116542 m tmp)
  exact neg_total n507 n506

theorem c116599 (m : Model) : ¬ m.v 39 ≤ m.v 47 → False := by
  intro n511
  have n510 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c116544 m tmp)
  exact neg_total n511 n510

theorem c116603 (m : Model) : ¬ m.v 229 ≤ m.v 47 → False := by
  intro n2082
  have p1490 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116547 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  exact neg_trans p690 p1490 n2082

theorem c116604 (m : Model) : ¬ m.v 165 ≤ m.v 47 → False := by
  intro n1860
  have p1490 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116547 m tmp)
  have p605 : m.v 165 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116219 m tmp)
  exact neg_trans p605 p1490 n1860

theorem c116608 (m : Model) : m.v 47 = m.v 229 → False := by
  intro p2086
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => c116557 m tmp)
  exact neg_eq_left p2086 n2081

theorem c116613 (m : Model) : m.v 20 = m.v 86 → False := by
  intro p1434
  have n1435 : ¬ m.v 20 ≤ m.v 86 := (fun tmp => c116568 m tmp)
  exact neg_eq_left p1434 n1435

theorem c116614 (m : Model) : m.v 11 = m.v 86 → False := by
  intro p1693
  have n1694 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => c116569 m tmp)
  exact neg_eq_left p1693 n1694

theorem c116615 (m : Model) : m.v 12 = m.v 86 → False := by
  intro p1804
  have n1805 : ¬ m.v 12 ≤ m.v 86 := (fun tmp => c116570 m tmp)
  exact neg_eq_left p1804 n1805

theorem c116616 (m : Model) : m.v 19 = m.v 86 → False := by
  intro p1323
  have n1324 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => c116571 m tmp)
  exact neg_eq_left p1323 n1324

theorem c116617 (m : Model) : m.q 1838 = 1 → False := by
  intro p982
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  exact c2095 m p923 p982

theorem c116618 (m : Model) : m.v 302 ≤ m.v 238 → False := by
  intro p983
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  exact c2099 m p923 p983

theorem c116619 (m : Model) : m.v 302 ≤ m.v 230 → False := by
  intro p985
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  exact c2103 m p923 p985

theorem c116620 (m : Model) : m.v 238 ≤ m.v 230 → False := by
  intro p989
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  exact c2111 m p923 p989

theorem c116621 (m : Model) : m.v 238 ≤ m.v 229 → False := by
  intro p991
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  exact c2115 m p923 p991

theorem c116622 (m : Model) : m.v 230 ≤ m.v 229 → False := by
  intro p993
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  exact c2119 m p923 p993

theorem c116623 (m : Model) : ¬ m.v 174 ≤ m.v 302 → False := by
  intro n925
  have n924 : ¬ m.v 302 ≤ m.v 174 := (fun tmp => c116580 m tmp)
  exact neg_total n925 n924

theorem c116627 (m : Model) : ¬ m.v 165 ≤ m.v 174 → False := by
  intro n933
  have n932 : ¬ m.v 174 ≤ m.v 165 := (fun tmp => c116584 m tmp)
  exact neg_total n933 n932

theorem c116628 (m : Model) : ¬ m.v 165 ≤ m.v 166 → False := by
  intro n935
  have n934 : ¬ m.v 166 ≤ m.v 165 := (fun tmp => c116585 m tmp)
  exact neg_total n935 n934

theorem c116630 (m : Model) : ¬ m.v 229 ≤ m.v 110 → False := by
  intro n2785
  have p789 : m.v 101 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116591 m tmp)
  have p690 : m.v 229 ≤ m.v 101 := Classical.byContradiction (fun tmp => c116153 m tmp)
  exact neg_trans p690 p789 n2785

theorem c116632 (m : Model) : m.v 110 = m.v 229 → False := by
  intro p2789
  have n2784 : ¬ m.v 110 ≤ m.v 229 := (fun tmp => c116592 m tmp)
  exact neg_eq_left p2789 n2784

theorem c116638 (m : Model) : ¬ m.v 38 ≤ m.v 303 → False := by
  intro n2329
  have p507 : m.v 39 ≤ m.v 303 := Classical.byContradiction (fun tmp => c116597 m tmp)
  exact c109687 m p507 n2329

theorem c116643 (m : Model) : ¬ m.v 238 ≤ m.v 302 → False := by
  intro n984
  have n983 : ¬ m.v 302 ≤ m.v 238 := (fun tmp => c116618 m tmp)
  exact neg_total n984 n983

theorem c116644 (m : Model) : ¬ m.v 230 ≤ m.v 302 → False := by
  intro n986
  have n985 : ¬ m.v 302 ≤ m.v 230 := (fun tmp => c116619 m tmp)
  exact neg_total n986 n985

theorem c116645 (m : Model) : ¬ m.v 230 ≤ m.v 238 → False := by
  intro n990
  have n989 : ¬ m.v 238 ≤ m.v 230 := (fun tmp => c116620 m tmp)
  exact neg_total n990 n989

theorem c116647 (m : Model) : ¬ m.v 229 ≤ m.v 230 → False := by
  intro n994
  have n993 : ¬ m.v 230 ≤ m.v 229 := (fun tmp => c116622 m tmp)
  exact neg_total n994 n993

theorem c116648 (m : Model) : 1 < m.q 742 → False := by
  intro p410
  have n2789 : ¬ m.v 110 = m.v 229 := (fun tmp => c116632 m tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c116579 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  exact c115979 m p410 n2789 p694 p687 p923

theorem c116649 (m : Model) : ¬ m.q 230 < 1 → False := by
  intro n408
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  exact c853 m n408 n410

theorem c116651 (m : Model) : ¬ m.q 678 < 1 → False := by
  intro n617
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  exact c1301 m n617 n410

theorem c116652 (m : Model) : 1 < m.q 678 → False := by
  intro p315
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  exact c1302 m p315 n410

theorem c116653 (m : Model) : m.q 230 = 1 → False := by
  intro p409
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c852 m p408 p409

theorem c116654 (m : Model) : m.v 38 ≤ m.v 230 → False := by
  intro p412
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c860 m p408 p412

theorem c116655 (m : Model) : m.v 30 ≤ m.v 230 → False := by
  intro p414
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c864 m p408 p414

theorem c116656 (m : Model) : m.v 28 ≤ m.v 230 → False := by
  intro p416
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c868 m p408 p416

theorem c116657 (m : Model) : m.v 30 ≤ m.v 38 → False := by
  intro p418
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c872 m p408 p418

theorem c116658 (m : Model) : m.v 28 ≤ m.v 38 → False := by
  intro p420
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c876 m p408 p420

theorem c116659 (m : Model) : m.v 28 ≤ m.v 30 → False := by
  intro p422
  have p408 : m.q 230 < 1 := Classical.byContradiction (fun tmp => c116649 m tmp)
  exact c880 m p408 p422

theorem c116660 (m : Model) : m.q 678 = 1 → False := by
  intro p618
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1300 m p617 p618

theorem c116661 (m : Model) : m.v 102 ≤ m.v 166 → False := by
  intro p620
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1308 m p617 p620

theorem c116662 (m : Model) : m.v 86 ≤ m.v 166 → False := by
  intro p622
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1312 m p617 p622

theorem c116663 (m : Model) : m.v 84 ≤ m.v 166 → False := by
  intro p624
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1316 m p617 p624

theorem c116664 (m : Model) : m.v 86 ≤ m.v 102 → False := by
  intro p626
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1320 m p617 p626

theorem c116665 (m : Model) : m.v 84 ≤ m.v 102 → False := by
  intro p628
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1324 m p617 p628

theorem c116666 (m : Model) : m.v 84 ≤ m.v 86 → False := by
  intro p630
  have p617 : m.q 678 < 1 := Classical.byContradiction (fun tmp => c116651 m tmp)
  exact c1328 m p617 p630

theorem c116667 (m : Model) : ¬ m.q 670 < 1 → False := by
  intro n575
  have n315 : ¬ 1 < m.q 678 := (fun tmp => c116652 m tmp)
  exact c1207 m n575 n315

theorem c116668 (m : Model) : 1 < m.q 670 → False := by
  intro p269
  have n315 : ¬ 1 < m.q 678 := (fun tmp => c116652 m tmp)
  exact c1208 m p269 n315

theorem c116669 (m : Model) : ¬ m.v 46 ≤ m.v 22 → False := by
  intro n355
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  exact c116323 m n355 n314 n268 n409

theorem c116670 (m : Model) : ¬ m.v 230 ≤ m.v 38 → False := by
  intro n411
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  exact neg_total n412 n411

theorem c116671 (m : Model) : m.v 55 ≤ m.v 230 → False := by
  intro p2083
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  exact c109718 m p2083 n412

theorem c116672 (m : Model) : m.v 39 ≤ m.v 230 → False := by
  intro p2192
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  exact c109683 m p2192 n412

theorem c116673 (m : Model) : m.v 22 ≤ m.v 230 → False := by
  intro p1612
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  exact neg_trans p323 p1612 n412

theorem c116674 (m : Model) : m.v 20 ≤ m.v 230 → False := by
  intro p1684
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116365 m tmp)
  exact neg_trans p325 p1684 n412

theorem c116675 (m : Model) : m.v 11 ≤ m.v 230 → False := by
  intro p1425
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  have p2756 : m.v 38 ≤ m.v 11 := Classical.byContradiction (fun tmp => c116421 m tmp)
  exact neg_trans p2756 p1425 n412

theorem c116676 (m : Model) : m.v 12 ≤ m.v 230 → False := by
  intro p1314
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  have p171 : m.v 38 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116422 m tmp)
  exact neg_trans p171 p1314 n412

theorem c116677 (m : Model) : m.v 19 ≤ m.v 230 → False := by
  intro p1795
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  have p3126 : m.v 38 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116423 m tmp)
  exact neg_trans p3126 p1795 n412

theorem c116678 (m : Model) : m.v 14 ≤ m.v 230 → False := by
  intro p1242
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  have p169 : m.v 38 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116444 m tmp)
  exact neg_trans p169 p1242 n412

theorem c116679 (m : Model) : ¬ m.v 230 ≤ m.v 30 → False := by
  intro n413
  have n414 : ¬ m.v 30 ≤ m.v 230 := (fun tmp => c116655 m tmp)
  exact neg_total n414 n413

theorem c116680 (m : Model) : m.v 30 ≤ m.v 229 → False := by
  intro p2229
  have n414 : ¬ m.v 30 ≤ m.v 230 := (fun tmp => c116655 m tmp)
  have p994 : m.v 229 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116647 m tmp)
  exact neg_trans p2229 p994 n414

theorem c116681 (m : Model) : ¬ m.v 230 ≤ m.v 28 → False := by
  intro n415
  have n416 : ¬ m.v 28 ≤ m.v 230 := (fun tmp => c116656 m tmp)
  exact neg_total n416 n415

theorem c116682 (m : Model) : ¬ m.v 38 ≤ m.v 30 → False := by
  intro n417
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c116657 m tmp)
  exact neg_total n418 n417

theorem c116683 (m : Model) : m.v 30 ≤ m.v 166 → False := by
  intro p1624
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c116657 m tmp)
  have p317 : m.v 166 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116356 m tmp)
  exact neg_trans p1624 p317 n418

theorem c116684 (m : Model) : m.v 30 ≤ m.v 37 → False := by
  intro p3482
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c116657 m tmp)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact neg_trans p3482 p500 n418

theorem c116685 (m : Model) : m.v 30 ≤ m.v 102 → False := by
  intro p1254
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c116657 m tmp)
  have p163 : m.v 102 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116437 m tmp)
  exact neg_trans p1254 p163 n418

theorem c116686 (m : Model) : ¬ m.v 38 ≤ m.v 28 → False := by
  intro n419
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c116658 m tmp)
  exact neg_total n420 n419

theorem c116687 (m : Model) : m.v 28 ≤ m.v 166 → False := by
  intro p1696
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c116658 m tmp)
  have p317 : m.v 166 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116356 m tmp)
  exact neg_trans p1696 p317 n420

theorem c116688 (m : Model) : m.v 28 ≤ m.v 102 → False := by
  intro p1326
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c116658 m tmp)
  have p163 : m.v 102 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116437 m tmp)
  exact neg_trans p1326 p163 n420

theorem c116689 (m : Model) : ¬ m.v 30 ≤ m.v 28 → False := by
  intro n421
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c116659 m tmp)
  exact neg_total n422 n421

theorem c116690 (m : Model) : m.v 28 ≤ m.v 158 → False := by
  intro p1807
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c116659 m tmp)
  have p270 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116458 m tmp)
  exact neg_trans p1807 p270 n422

theorem c116691 (m : Model) : m.v 28 ≤ m.v 94 → False := by
  intro p1437
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c116659 m tmp)
  have p116 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116514 m tmp)
  exact neg_trans p1437 p116 n422

theorem c116692 (m : Model) : ¬ m.v 166 ≤ m.v 102 → False := by
  intro n619
  have n620 : ¬ m.v 102 ≤ m.v 166 := (fun tmp => c116661 m tmp)
  exact neg_total n620 n619

theorem c116697 (m : Model) : m.v 86 ≤ m.v 165 → False := by
  intro p2967
  have n622 : ¬ m.v 86 ≤ m.v 166 := (fun tmp => c116662 m tmp)
  have p935 : m.v 165 ≤ m.v 166 := Classical.byContradiction (fun tmp => c116628 m tmp)
  exact neg_trans p2967 p935 n622

theorem c116699 (m : Model) : m.v 83 ≤ m.v 166 → False := by
  intro p2757
  have n624 : ¬ m.v 84 ≤ m.v 166 := (fun tmp => c116663 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p559 p2757 n624

theorem c116700 (m : Model) : ¬ m.v 102 ≤ m.v 86 → False := by
  intro n625
  have n626 : ¬ m.v 86 ≤ m.v 102 := (fun tmp => c116664 m tmp)
  exact neg_total n626 n625

theorem c116702 (m : Model) : ¬ m.v 102 ≤ m.v 84 → False := by
  intro n627
  have n628 : ¬ m.v 84 ≤ m.v 102 := (fun tmp => c116665 m tmp)
  exact neg_total n628 n627

theorem c116703 (m : Model) : m.v 83 ≤ m.v 102 → False := by
  intro p3127
  have n628 : ¬ m.v 84 ≤ m.v 102 := (fun tmp => c116665 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p559 p3127 n628

theorem c116704 (m : Model) : ¬ m.v 86 ≤ m.v 84 → False := by
  intro n629
  have n630 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c116666 m tmp)
  exact neg_total n630 n629

theorem c116706 (m : Model) : m.q 670 = 1 → False := by
  intro p576
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c116667 m tmp)
  exact c1206 m p575 p576

theorem c116707 (m : Model) : m.v 94 ≤ m.v 158 → False := by
  intro p578
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c116667 m tmp)
  exact c1212 m p575 p578

theorem c116708 (m : Model) : m.v 86 ≤ m.v 158 → False := by
  intro p580
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c116667 m tmp)
  exact c1216 m p575 p580

theorem c116709 (m : Model) : m.v 83 ≤ m.v 158 → False := by
  intro p582
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c116667 m tmp)
  exact c1220 m p575 p582

theorem c116710 (m : Model) : m.v 86 ≤ m.v 94 → False := by
  intro p584
  have p575 : m.q 670 < 1 := Classical.byContradiction (fun tmp => c116667 m tmp)
  exact c1224 m p575 p584

theorem c116712 (m : Model) : 1 < m.q 174 → False := by
  intro p193
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  exact c739 m p193 p355

theorem c116715 (m : Model) : m.v 10 ≤ m.v 46 → False := by
  intro p2607
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have n63 : ¬ m.v 10 ≤ m.v 22 := (fun tmp => c116371 m tmp)
  exact neg_trans p2607 p355 n63

theorem c116718 (m : Model) : m.v 19 ≤ m.v 46 → False := by
  intro p3199
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have n281 : ¬ m.v 19 ≤ m.v 22 := (fun tmp => c116374 m tmp)
  exact neg_trans p3199 p355 n281

theorem c116719 (m : Model) : ¬ m.v 46 ≤ m.v 10 → False := by
  intro n2608
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have p62 : m.v 22 ≤ m.v 10 := Classical.byContradiction (fun tmp => c116428 m tmp)
  exact neg_trans p355 p62 n2608

theorem c116722 (m : Model) : ¬ m.v 46 ≤ m.v 19 → False := by
  intro n3200
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have p280 : m.v 22 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116431 m tmp)
  exact neg_trans p355 p280 n3200

theorem c116723 (m : Model) : m.v 14 ≤ m.v 46 → False := by
  intro p201
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  exact neg_trans p201 p355 n61

theorem c116724 (m : Model) : ¬ m.v 46 ≤ m.v 14 → False := by
  intro n200
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have p60 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116574 m tmp)
  exact neg_trans p355 p60 n200

theorem c116727 (m : Model) : ¬ m.v 230 ≤ m.v 22 → False := by
  intro n1613
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116670 m tmp)
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  exact neg_trans p411 p323 n1613

theorem c116728 (m : Model) : ¬ m.v 230 ≤ m.v 20 → False := by
  intro n1685
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116670 m tmp)
  have p325 : m.v 38 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116365 m tmp)
  exact neg_trans p411 p325 n1685

theorem c116731 (m : Model) : ¬ m.v 230 ≤ m.v 19 → False := by
  intro n1796
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116670 m tmp)
  have p3126 : m.v 38 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116423 m tmp)
  exact neg_trans p411 p3126 n1796

theorem c116733 (m : Model) : m.v 55 = m.v 230 → False := by
  intro p2087
  have n2083 : ¬ m.v 55 ≤ m.v 230 := (fun tmp => c116671 m tmp)
  exact neg_eq_left p2087 n2083

theorem c116734 (m : Model) : m.v 39 = m.v 230 → False := by
  intro p2197
  have n2192 : ¬ m.v 39 ≤ m.v 230 := (fun tmp => c116672 m tmp)
  exact neg_eq_left p2197 n2192

theorem c116735 (m : Model) : m.v 22 = m.v 230 → False := by
  intro p1617
  have n1612 : ¬ m.v 22 ≤ m.v 230 := (fun tmp => c116673 m tmp)
  exact neg_eq_left p1617 n1612

theorem c116736 (m : Model) : m.v 20 = m.v 230 → False := by
  intro p1690
  have n1684 : ¬ m.v 20 ≤ m.v 230 := (fun tmp => c116674 m tmp)
  exact neg_eq_left p1690 n1684

theorem c116737 (m : Model) : m.v 11 = m.v 230 → False := by
  intro p1431
  have n1425 : ¬ m.v 11 ≤ m.v 230 := (fun tmp => c116675 m tmp)
  exact neg_eq_left p1431 n1425

theorem c116738 (m : Model) : m.v 12 = m.v 230 → False := by
  intro p1320
  have n1314 : ¬ m.v 12 ≤ m.v 230 := (fun tmp => c116676 m tmp)
  exact neg_eq_left p1320 n1314

theorem c116739 (m : Model) : m.v 19 = m.v 230 → False := by
  intro p1801
  have n1795 : ¬ m.v 19 ≤ m.v 230 := (fun tmp => c116677 m tmp)
  exact neg_eq_left p1801 n1795

theorem c116740 (m : Model) : m.v 14 = m.v 230 → False := by
  intro p1247
  have n1242 : ¬ m.v 14 ≤ m.v 230 := (fun tmp => c116678 m tmp)
  exact neg_eq_left p1247 n1242

theorem c116744 (m : Model) : ¬ m.v 37 ≤ m.v 30 → False := by
  intro n3483
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact neg_trans p500 p417 n3483

theorem c116746 (m : Model) : m.v 30 = m.v 166 → False := by
  intro p1629
  have n1624 : ¬ m.v 30 ≤ m.v 166 := (fun tmp => c116683 m tmp)
  exact neg_eq_left p1629 n1624

theorem c116748 (m : Model) : m.v 30 = m.v 102 → False := by
  intro p1259
  have n1254 : ¬ m.v 30 ≤ m.v 102 := (fun tmp => c116685 m tmp)
  exact neg_eq_left p1259 n1254

theorem c116751 (m : Model) : m.v 28 = m.v 166 → False := by
  intro p1702
  have n1696 : ¬ m.v 28 ≤ m.v 166 := (fun tmp => c116687 m tmp)
  exact neg_eq_left p1702 n1696

theorem c116752 (m : Model) : m.v 28 = m.v 102 → False := by
  intro p1332
  have n1326 : ¬ m.v 28 ≤ m.v 102 := (fun tmp => c116688 m tmp)
  exact neg_eq_left p1332 n1326

theorem c116755 (m : Model) : m.v 28 = m.v 158 → False := by
  intro p1813
  have n1807 : ¬ m.v 28 ≤ m.v 158 := (fun tmp => c116690 m tmp)
  exact neg_eq_left p1813 n1807

theorem c116756 (m : Model) : m.v 28 = m.v 94 → False := by
  intro p1443
  have n1437 : ¬ m.v 28 ≤ m.v 94 := (fun tmp => c116691 m tmp)
  exact neg_eq_left p1443 n1437

theorem c116758 (m : Model) : ¬ m.v 166 ≤ m.v 103 → False := by
  intro n2711
  have p619 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => c116692 m tmp)
  exact c113277 m n2711 p619

theorem c116759 (m : Model) : ¬ m.v 166 ≤ m.v 110 → False := by
  intro n2526
  have p619 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => c116692 m tmp)
  have p787 : m.v 102 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116590 m tmp)
  exact neg_trans p619 p787 n2526

theorem c116766 (m : Model) : m.v 83 = m.v 166 → False := by
  intro p2763
  have n2757 : ¬ m.v 83 ≤ m.v 166 := (fun tmp => c116699 m tmp)
  exact neg_eq_left p2763 n2757

theorem c116769 (m : Model) : ¬ m.v 102 ≤ m.v 83 → False := by
  intro n3128
  have p627 : m.v 102 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116702 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p627 p559 n3128

theorem c116770 (m : Model) : m.v 83 = m.v 102 → False := by
  intro p3133
  have n3127 : ¬ m.v 83 ≤ m.v 102 := (fun tmp => c116703 m tmp)
  exact neg_eq_left p3133 n3127

theorem c116771 (m : Model) : ¬ m.v 86 ≤ m.v 83 → False := by
  intro n587
  have p629 : m.v 86 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116704 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p629 p559 n587

theorem c116772 (m : Model) : m.v 84 ≤ m.v 158 → False := by
  intro p2769
  have p629 : m.v 86 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116704 m tmp)
  have n580 : ¬ m.v 86 ≤ m.v 158 := (fun tmp => c116708 m tmp)
  exact neg_trans p629 p2769 n580

theorem c116773 (m : Model) : m.v 84 ≤ m.v 94 → False := by
  intro p3139
  have p629 : m.v 86 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116704 m tmp)
  have n584 : ¬ m.v 86 ≤ m.v 94 := (fun tmp => c116710 m tmp)
  exact neg_trans p629 p3139 n584

theorem c116774 (m : Model) : ¬ m.v 158 ≤ m.v 94 → False := by
  intro n577
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c116707 m tmp)
  exact neg_total n578 n577

theorem c116775 (m : Model) : ¬ m.v 158 ≤ m.v 86 → False := by
  intro n579
  have n580 : ¬ m.v 86 ≤ m.v 158 := (fun tmp => c116708 m tmp)
  exact neg_total n580 n579

theorem c116777 (m : Model) : ¬ m.v 94 ≤ m.v 86 → False := by
  intro n583
  have n584 : ¬ m.v 86 ≤ m.v 94 := (fun tmp => c116710 m tmp)
  exact neg_total n584 n583

theorem c116779 (m : Model) : ¬ m.q 110 < 1 → False := by
  intro n191
  have n193 : ¬ 1 < m.q 174 := (fun tmp => c116712 m tmp)
  exact c391 m n191 n193

theorem c116780 (m : Model) : 1 < m.q 110 → False := by
  intro p162
  have n193 : ¬ 1 < m.q 174 := (fun tmp => c116712 m tmp)
  exact c392 m p162 n193

theorem c116782 (m : Model) : m.v 10 = m.v 46 → False := by
  intro p2606
  have n2607 : ¬ m.v 10 ≤ m.v 46 := (fun tmp => c116715 m tmp)
  exact neg_eq_left p2606 n2607

theorem c116785 (m : Model) : m.v 19 = m.v 46 → False := by
  intro p3198
  have n3199 : ¬ m.v 19 ≤ m.v 46 := (fun tmp => c116718 m tmp)
  exact neg_eq_left p3198 n3199

theorem c116786 (m : Model) : m.q 110 = 1 → False := by
  intro p192
  have n201 : ¬ m.v 14 ≤ m.v 46 := (fun tmp => c116723 m tmp)
  exact c409 m p192 n201

theorem c116787 (m : Model) : m.v 84 = m.v 158 → False := by
  intro p2775
  have n2769 : ¬ m.v 84 ≤ m.v 158 := (fun tmp => c116772 m tmp)
  exact neg_eq_left p2775 n2769

theorem c116788 (m : Model) : ¬ m.v 158 ≤ m.v 84 → False := by
  intro n2770
  have n2769 : ¬ m.v 84 ≤ m.v 158 := (fun tmp => c116772 m tmp)
  exact neg_total n2769 n2770

theorem c116789 (m : Model) : m.v 84 = m.v 94 → False := by
  intro p3145
  have n3139 : ¬ m.v 84 ≤ m.v 94 := (fun tmp => c116773 m tmp)
  exact neg_eq_left p3145 n3139

theorem c116791 (m : Model) : m.v 46 ≤ m.v 110 → False := by
  intro p195
  have p191 : m.q 110 < 1 := Classical.byContradiction (fun tmp => c116779 m tmp)
  exact c396 m p191 p195

theorem c116794 (m : Model) : m.v 13 ≤ m.v 46 → False := by
  intro p203
  have p191 : m.q 110 < 1 := Classical.byContradiction (fun tmp => c116779 m tmp)
  exact c412 m p191 p203

theorem c116795 (m : Model) : m.v 13 ≤ m.v 14 → False := by
  intro p205
  have p191 : m.q 110 < 1 := Classical.byContradiction (fun tmp => c116779 m tmp)
  exact c416 m p191 p205

theorem c116796 (m : Model) : ¬ m.v 110 ≤ m.v 46 → False := by
  intro n194
  have n195 : ¬ m.v 46 ≤ m.v 110 := (fun tmp => c116791 m tmp)
  exact neg_total n195 n194

theorem c116799 (m : Model) : m.v 10 ≤ m.v 110 → False := by
  intro p1867
  have n195 : ¬ m.v 46 ≤ m.v 110 := (fun tmp => c116791 m tmp)
  have p2608 : m.v 46 ≤ m.v 10 := Classical.byContradiction (fun tmp => c116719 m tmp)
  exact neg_trans p2608 p1867 n195

theorem c116803 (m : Model) : m.v 22 ≤ m.v 110 → False := by
  intro p1143
  have n195 : ¬ m.v 46 ≤ m.v 110 := (fun tmp => c116791 m tmp)
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  exact neg_trans p355 p1143 n195

theorem c116804 (m : Model) : m.v 46 ≤ m.v 102 → False := by
  intro p1415
  have n195 : ¬ m.v 46 ≤ m.v 110 := (fun tmp => c116791 m tmp)
  have p787 : m.v 102 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116590 m tmp)
  exact neg_trans p1415 p787 n195

theorem c116808 (m : Model) : ¬ m.v 46 ≤ m.v 13 → False := by
  intro n202
  have n203 : ¬ m.v 13 ≤ m.v 46 := (fun tmp => c116794 m tmp)
  exact neg_total n203 n202

theorem c116809 (m : Model) : ¬ m.v 14 ≤ m.v 13 → False := by
  intro n204
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  exact neg_total n205 n204

theorem c116813 (m : Model) : m.v 13 ≤ m.v 86 → False := by
  intro p1879
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  have p56 : m.v 86 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116572 m tmp)
  exact neg_trans p1879 p56 n205

theorem c116814 (m : Model) : m.v 13 ≤ m.v 22 → False := by
  intro p2619
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  have p60 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116574 m tmp)
  exact neg_trans p2619 p60 n205

theorem c116816 (m : Model) : ¬ m.v 110 ≤ m.v 47 → False := by
  intro n1603
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  exact c111923 m n1603 p194

theorem c116820 (m : Model) : ¬ m.v 166 ≤ m.v 46 → False := by
  intro n1786
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  have p2526 : m.v 166 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116759 m tmp)
  exact neg_trans p2526 p194 n1786

theorem c116822 (m : Model) : ¬ m.v 102 ≤ m.v 46 → False := by
  intro n1416
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  have p787 : m.v 102 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116590 m tmp)
  exact neg_trans p787 p194 n1416

theorem c116825 (m : Model) : m.v 10 = m.v 110 → False := by
  intro p1866
  have n1867 : ¬ m.v 10 ≤ m.v 110 := (fun tmp => c116799 m tmp)
  exact neg_eq_left p1866 n1867

theorem c116829 (m : Model) : m.v 22 = m.v 110 → False := by
  intro p1148
  have n1143 : ¬ m.v 22 ≤ m.v 110 := (fun tmp => c116803 m tmp)
  exact neg_eq_left p1148 n1143

theorem c116835 (m : Model) : ¬ m.v 30 ≤ m.v 13 → False := by
  intro n2842
  have p204 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116809 m tmp)
  have p122 : m.v 30 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116519 m tmp)
  exact neg_trans p122 p204 n2842

theorem c116837 (m : Model) : ¬ m.v 22 ≤ m.v 13 → False := by
  intro n2620
  have p204 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116809 m tmp)
  have p60 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116574 m tmp)
  exact neg_trans p60 p204 n2620

theorem c116841 (m : Model) : m.v 13 = m.v 86 → False := by
  intro p1878
  have n1879 : ¬ m.v 13 ≤ m.v 86 := (fun tmp => c116813 m tmp)
  exact neg_eq_left p1878 n1879

theorem c116842 (m : Model) : m.v 13 = m.v 22 → False := by
  intro p2618
  have n2619 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c116814 m tmp)
  exact neg_eq_left p2618 n2619

theorem c116844 (m : Model) : ¬ m.v 21 ≤ m.v 83 → ¬ m.v 29 = m.v 85 → ¬ m.v 29 = m.v 83 → False := by
  intro n1299 n1086 n1150
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => c116104 m tmp)
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c116229 m tmp)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_left tmp n1299)
  have n1669 : ¬ m.v 13 ≤ m.v 83 := (fun tmp => c108701 m tmp n1299)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c107476 m n562 n1298 n1086 n2408 tmp n1150)
  exact neg_eq_left p1668 n1669

theorem c116845 (m : Model) : m.outer 93 → m.v 21 = m.v 83 → ¬ m.v 13 = m.v 92 → False := by
  intro p1301 p1298 n2001
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  have n2619 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c116814 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c116658 m tmp)
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  have n1302 : ¬ m.v 37 ≤ m.v 92 := (fun tmp => c3272 m p1298 p1301 tmp)
  have n1306 : ¬ m.v 47 ≤ m.v 95 := (fun tmp => c3276 m p1298 p1301 tmp)
  have n1413 : ¬ m.v 29 ≤ m.v 92 := (fun tmp => neg_trans p402 tmp n1302)
  have n1339 : ¬ m.v 38 ≤ m.v 92 := (fun tmp => neg_trans p500 tmp n1302)
  have p1307 : m.v 95 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n1306 tmp)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => neg_eq_left tmp n1413)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_left tmp n1339)
  have p2741 : m.v 13 = m.v 28 := Classical.byContradiction (fun tmp => c116337 m p1298 p1307 n1419 tmp n2001)
  have p2742 : m.v 13 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p2741 tmp)
  have n2780 : ¬ m.v 28 ≤ m.v 14 := (fun tmp => neg_trans p2742 tmp n205)
  have n3150 : ¬ m.v 28 ≤ m.v 22 := (fun tmp => neg_trans p2742 tmp n2619)
  have n2778 : ¬ m.v 14 = m.v 28 := (fun tmp => neg_eq_right tmp n2780)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => neg_eq_right tmp n3150)
  exact c115967 m n1339 n2778 n1345 n3148 p549 n420 n409 p313

theorem c116846 (m : Model) : m.v 29 = m.v 92 → m.v 84 ≤ m.v 21 → False := by
  intro p1419 p1411
  have p1416 : m.v 102 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116822 m tmp)
  have p1412 : m.outer 101 := Classical.byContradiction (fun tmp => c3553 m p1419 tmp p1416)
  exact c3550 m p1419 p1412 p1411

theorem c116847 (m : Model) : m.v 21 = m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := by
  intro p1298 n1669
  have p557 : m.v 92 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116289 m tmp)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  have p555 : m.v 92 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116288 m tmp)
  have p583 : m.v 94 ≤ m.v 86 := Classical.byContradiction (fun tmp => c116777 m tmp)
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116469 m tmp)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => c115706 m tmp)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => c115697 m tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c115732 m tmp)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => c115724 m tmp)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => c115693 m tmp)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => c115696 m tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c115721 m tmp)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => c115710 m tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c115731 m tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c115692 m tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => c115730 m tmp)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => c115698 m tmp)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => c115729 m tmp)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => c116212 m tmp)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => c116210 m tmp)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => c116207 m tmp)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => c116197 m tmp)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => c116196 m tmp)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => c116199 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => c115723 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => neg_trans tmp p557 n1669)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans tmp p559 n1669)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p1300 : m.v 83 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1298 tmp)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => c3302 m p1298 tmp)
  have n1410 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans p1300 tmp n560)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p559 p1300 tmp)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1410)
  have n1301 : ¬ m.outer 93 := (fun tmp => c116845 m tmp p1298 n2001)
  have n1303 : ¬ m.v 92 ≤ m.v 37 := (fun tmp => c3273 m p1298 n1301 tmp)
  have n1305 : ¬ m.v 94 ≤ m.v 46 := (fun tmp => c3275 m p1298 n1301 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans p555 tmp n1303)
  have p1304 : m.v 46 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_total tmp n1305)
  have n742 : ¬ m.v 94 ≤ m.v 110 := (fun tmp => neg_trans tmp p194 n1305)
  have n1157 : ¬ m.v 86 ≤ m.v 46 := (fun tmp => neg_trans p583 tmp n1305)
  have p741 : m.v 110 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p194 p1304 tmp)
  have n733 : ¬ m.q 750 = 1 := (fun tmp => c1579 m tmp n742)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c116340 m p313 n1157 tmp)
  have n440 : ¬ 1 < m.q 750 := (fun tmp => c1577 m tmp p741)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have p732 : m.q 750 < 1 := Classical.byContradiction (fun tmp => c1555 m n440 tmp n733)
  have n746 : ¬ m.v 93 ≤ m.v 94 := (fun tmp => c1586 m p732 tmp)
  have n1342 : ¬ m.v 93 ≤ m.v 46 := (fun tmp => neg_trans tmp p1304 n746)
  have n1266 : ¬ m.v 93 ≤ m.v 37 := (fun tmp => neg_trans tmp p498 n1342)
  have n1271 : ¬ m.v 37 = m.v 93 := (fun tmp => neg_eq_right tmp n1266)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => c116846 m tmp p1411)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c107478 m n1147 n1160 n1409 n145 n298 n1098 n1767 n1397 n1110 n1135 n1385 tmp n1779 n1755 n604 n2495 n2507 n1123)
  have p2741 : m.v 13 = m.v 28 := Classical.byContradiction (fun tmp => c107481 m n1406 n1295 tmp n688 n394 n1977 n145 n1246 n1283 n1394 n1258 n1271 n1419 n1989 n2001 n2717 n2729 n1308)
  have p2521 : m.v 20 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_eq_right p2519 tmp)
  have p2742 : m.v 13 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p2741 tmp)
  exact c102276 m p2521 p2742

theorem c116848 (m : Model) : m.v 13 = m.v 28 → m.v 29 = m.v 85 → ¬ m.v 13 ≤ m.v 83 → False := by
  intro p2741 p1086 n1669
  have p157 : m.v 13 ≤ m.v 12 := Classical.byContradiction (fun tmp => c115718 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  have p615 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116228 m tmp)
  have n403 : ¬ m.v 29 ≤ m.v 37 := (fun tmp => c116174 m tmp)
  have p1786 : m.v 166 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116820 m tmp)
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => c115706 m tmp)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => c115697 m tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c115732 m tmp)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => c115724 m tmp)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => c115693 m tmp)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => c115696 m tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c115721 m tmp)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => c115710 m tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c115731 m tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c115692 m tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  have p1416 : m.v 102 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116822 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have p587 : m.v 86 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116771 m tmp)
  have p629 : m.v 86 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116704 m tmp)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c116660 m tmp)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => c116413 m tmp)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => c116414 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => c116507 m tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c116375 m tmp)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => c116493 m tmp)
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => c116615 m tmp)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => c116425 m tmp)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => c116613 m tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c116484 m tmp)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => c116436 m tmp)
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c116489 m tmp)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116468 m tmp)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have n552 : ¬ m.v 84 ≤ m.v 156 := (fun tmp => c116269 m tmp)
  have p2733 : m.v 157 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116276 m tmp)
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n193 : ¬ 1 < m.q 174 := (fun tmp => c116712 m tmp)
  have p925 : m.v 174 ≤ m.v 302 := Classical.byContradiction (fun tmp => c116623 m tmp)
  have p272 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116459 m tmp)
  have p1070 : m.v 94 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116529 m tmp)
  have p1490 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116547 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have n548 : ¬ m.q 668 = 1 := (fun tmp => c116267 m tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => neg_trans p1080 tmp n403)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans p615 tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => c115506 m p1786 tmp n1160 n1123 n2507 n1110 n1397 n2495 n1767 n1147 n145 n1098 n1755 n298 n1135 n1385 n604)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have n1076 : ¬ m.v 28 = m.v 84 := (fun tmp => c2762 m tmp p1086)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans tmp p559 n1669)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n1669 tmp)
  have p1633 : m.v 83 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_trans p1670 p157 tmp)
  have p1781 : m.v 84 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p559 p1670 tmp)
  have p2742 : m.v 13 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p2741 tmp)
  have n2753 : ¬ m.v 111 = m.v 231 := (fun tmp => c6814 m p2741 tmp)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101863 m p2742 tmp)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => c101864 m p2742 tmp)
  have n2521 : ¬ m.v 20 ≤ m.v 13 := (fun tmp => c102276 m tmp p2742)
  have n2780 : ¬ m.v 28 ≤ m.v 14 := (fun tmp => neg_trans p2742 tmp n205)
  have p1078 : m.v 84 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_trans p1781 p2742 tmp)
  have n1114 : ¬ m.v 28 ≤ m.v 83 := (fun tmp => neg_trans p2742 tmp n1669)
  have p1115 : m.v 83 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_trans p1670 p2742 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => neg_trans p2409 tmp n205)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => neg_trans p2520 tmp n205)
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_right tmp n2521)
  have n2778 : ¬ m.v 14 = m.v 28 := (fun tmp => neg_eq_right tmp n2780)
  have n1079 : ¬ m.outer 83 := (fun tmp => c2740 m p1086 tmp p1078)
  have n1113 : ¬ m.v 28 = m.v 83 := (fun tmp => neg_eq_left tmp n1114)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1409 : m.v 21 = m.v 84 := Classical.byContradiction (fun tmp => c107478 m n1147 n1160 tmp n145 n298 n1098 n1767 n1397 n1110 n1135 n1385 n2519 n1779 n1755 n604 n2495 n2507 n1123)
  have n1083 : ¬ m.v 86 ≤ m.v 30 := (fun tmp => c2743 m p1086 n1079 tmp)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have p1412 : m.outer 101 := Classical.byContradiction (fun tmp => c3545 m p1409 tmp p1416)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => neg_trans tmp p417 n1083)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p587 tmp n1083)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => neg_trans p1411 tmp n552)
  have n1417 : ¬ m.v 47 ≤ m.v 103 := (fun tmp => c3546 m p1409 p1412 tmp)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans p629 tmp n1120)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have p1418 : m.v 103 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n1417 tmp)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have p1446 : m.v 22 = m.v 84 := Classical.byContradiction (fun tmp => c106915 m n2558 tmp n1124 n1087 n1187 n1197 n1074 n1062 n61 n1111 n560 n2544 n1099 n1434 n1323 n51 n2532 n2433 n1804 n1693 n1175 n113 n1681 n1184 n160 n1792 n576 n2421 n268 n1163 n1311 n314 n1172 n1422 n618)
  have p1447 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1446 tmp)
  have p1448 : m.v 84 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p1446 tmp)
  have n1450 : ¬ m.v 30 ≤ m.v 92 := (fun tmp => c106913 m p1446 tmp p1453)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans tmp p1447 n560)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => neg_trans p1448 tmp n552)
  have p2117 : m.v 157 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p2733 p1448 tmp)
  have p360 : m.v 21 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p1410 p1448 tmp)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1450)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c748 m tmp p360)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 tmp n2421 n2433 n2445)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c721 m n345 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p346 : m.q 174 = 1 := Classical.byContradiction (fun tmp => c717 m n193 n345 tmp)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => c4292 m p1705 tmp)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1368 m p347 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have p350 : m.v 46 ≤ m.v 174 := Classical.byContradiction (fun tmp => c729 m p346 tmp)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => c741 m p346 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n739 : ¬ m.v 238 ≤ m.v 93 := (fun tmp => c1573 m p440 tmp)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have p490 : m.v 46 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p350 p925 tmp)
  have p1675 : m.v 158 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p272 p356 tmp)
  have p1305 : m.v 94 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1070 p356 tmp)
  have p1712 : m.v 157 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p2117 p356 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have n760 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c1619 m p456 tmp)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c105433 m tmp n739)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => neg_trans tmp p1490 n458)
  have n2737 : ¬ m.v 239 ≤ m.v 103 := (fun tmp => neg_trans tmp p1418 n458)
  have p2722 : m.v 94 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p1305 p490 tmp)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c116332 m tmp p1670 p1675)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c115937 m p1705 p1712 tmp)
  have p761 : m.v 93 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n760)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_right tmp n2737)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => c6747 m tmp p2722)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1709 tmp)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c115792 m p687 n2753 n688 tmp n2801 n2728 n2740 n2813 p761 n748)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c115952 m tmp n1678 p1710 p1633 n2011 p2742 n1789)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c1497 m tmp n425)
  have n869 : ¬ m.v 231 ≤ m.v 159 := (fun tmp => c1853 m p719 tmp)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1492 m p702 tmp)
  have p870 : m.v 159 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n869)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n427 tmp)
  have p1339 : m.v 38 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116329 m tmp n2778 n703 n410 n409)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p870 p426 tmp)
  have p1641 : m.v 37 = m.v 157 := Classical.byContradiction (fun tmp => c115974 m p1115 tmp n1678 n1789 n1715 n1826 n2048 n1337 p1409 p1339 p313)
  exact c115923 m p1641 n1076 p1640 n1113 n548

theorem c116854 (m : Model) : m.v 22 = m.v 28 → m.v 22 ≤ m.v 84 → m.v 84 ≤ m.v 22 → m.v 29 = m.v 85 → False := by
  intro p3148 p1447 p1448 p1086
  have p3149 : m.v 22 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3148 tmp)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have p1078 : m.v 84 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_trans p1448 p3149 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3150 p1447 tmp)
  exact c106973 m p1086 p1078 p1077

theorem c116855 (m : Model) : ¬ m.q 174 < 1 → ¬ m.v 38 ≤ m.v 92 → m.v 21 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro n345 n1339 p1409 p1086
  have p551 : m.v 156 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116286 m tmp)
  have p2770 : m.v 158 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116788 m tmp)
  have p1416 : m.v 102 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116822 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  have p2329 : m.v 38 ≤ m.v 303 := Classical.byContradiction (fun tmp => c116638 m tmp)
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  have n193 : ¬ 1 < m.q 174 := (fun tmp => c116712 m tmp)
  have n982 : ¬ m.q 1838 = 1 := (fun tmp => c116617 m tmp)
  have p2082 : m.v 229 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116603 m tmp)
  have p925 : m.v 174 ≤ m.v 302 := Classical.byContradiction (fun tmp => c116623 m tmp)
  have p272 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116459 m tmp)
  have p565 : m.v 157 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116259 m tmp)
  have p1860 : m.v 165 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116604 m tmp)
  have p1786 : m.v 166 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116820 m tmp)
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  have p607 : m.v 165 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116222 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have n3124 : ¬ m.v 19 = m.v 38 := (fun tmp => c116427 m tmp)
  have n1690 : ¬ m.v 20 = m.v 230 := (fun tmp => c116736 m tmp)
  have n2023 : ¬ m.v 19 = m.v 166 := (fun tmp => c116415 m tmp)
  have n1617 : ¬ m.v 22 = m.v 230 := (fun tmp => c116735 m tmp)
  have n3136 : ¬ m.v 20 = m.v 30 := (fun tmp => c116501 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n1801 : ¬ m.v 19 = m.v 230 := (fun tmp => c116739 m tmp)
  have n1702 : ¬ m.v 28 = m.v 166 := (fun tmp => c116751 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n1629 : ¬ m.v 30 = m.v 166 := (fun tmp => c116746 m tmp)
  have n2035 : ¬ m.v 20 = m.v 158 := (fun tmp => c116499 m tmp)
  have n1813 : ¬ m.v 28 = m.v 158 := (fun tmp => c116755 m tmp)
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116670 m tmp)
  have p1340 : m.v 92 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1339 tmp)
  have p2907 : m.v 92 ≤ m.v 311 := Classical.byContradiction (fun tmp => c110950 m tmp p1340)
  have p3277 : m.v 156 ≤ m.v 311 := Classical.byContradiction (fun tmp => neg_trans p549 p2907 tmp)
  have n3283 : ¬ m.v 157 = m.v 375 := (fun tmp => c8097 m tmp p3277)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => neg_trans p2329 tmp n1339)
  have n3167 : ¬ m.v 303 ≤ m.v 157 := (fun tmp => neg_trans tmp p2511 n2871)
  have n3171 : ¬ m.v 157 = m.v 303 := (fun tmp => neg_eq_right tmp n3167)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1339)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => neg_trans p323 tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => neg_trans p2329 tmp n1709)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have n1450 : ¬ m.v 30 ≤ m.v 92 := (fun tmp => neg_trans p417 tmp n1339)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1450)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have p2870 : m.v 92 ≤ m.v 303 := Classical.byContradiction (fun tmp => neg_trans p1340 p2329 tmp)
  have n2876 : ¬ m.v 94 = m.v 375 := (fun tmp => c7107 m tmp p2870)
  have n2913 : ¬ m.v 93 = m.v 375 := (fun tmp => c7197 m tmp p2907)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_trans p549 p1340 tmp)
  have n1413 : ¬ m.v 29 ≤ m.v 92 := (fun tmp => c106919 m p1409 tmp p1416)
  have p1414 : m.v 92 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n1413 tmp)
  have p1784 : m.v 156 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p549 p1414 tmp)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have p2104 : m.v 158 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p2770 p1411 tmp)
  have p2006 : m.v 156 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p551 p1411 tmp)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c721 m n345 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have p346 : m.q 174 = 1 := Classical.byContradiction (fun tmp => c717 m n193 n345 tmp)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1368 m p347 tmp)
  have p363 : 1 < m.q 687 := Classical.byContradiction (fun tmp => c1370 m p347 tmp)
  have n647 : ¬ m.v 174 ≤ m.v 110 := (fun tmp => c1371 m p347 tmp)
  have n651 : ¬ m.v 174 ≤ m.v 85 := (fun tmp => c1379 m p347 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n442 : ¬ m.v 238 ≤ m.v 46 := (fun tmp => c925 m p348 tmp)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c752 m p208 tmp)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have n369 : ¬ m.v 175 ≤ m.v 21 := (fun tmp => c769 m p208 tmp)
  have n375 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c781 m p208 tmp)
  have p350 : m.v 46 ≤ m.v 174 := Classical.byContradiction (fun tmp => c729 m p346 tmp)
  have p349 : m.v 174 ≤ m.v 46 := Classical.byContradiction (fun tmp => c730 m p346 tmp)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => c741 m p346 tmp)
  have p358 : m.v 21 ≤ m.v 46 := Classical.byContradiction (fun tmp => c745 m p346 tmp)
  have p360 : m.v 21 ≤ m.v 22 := Classical.byContradiction (fun tmp => c749 m p346 tmp)
  have p359 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => c750 m p346 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1560 m p440 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n735 : ¬ m.v 238 ≤ m.v 110 := (fun tmp => c1565 m p440 tmp)
  have n737 : ¬ m.v 238 ≤ m.v 94 := (fun tmp => c1569 m p440 tmp)
  have n739 : ¬ m.v 238 ≤ m.v 93 := (fun tmp => c1573 m p440 tmp)
  have n741 : ¬ m.v 110 ≤ m.v 94 := (fun tmp => c1577 m p440 tmp)
  have n743 : ¬ m.v 110 ≤ m.v 93 := (fun tmp => c1581 m p440 tmp)
  have p379 : 1 < m.q 695 := Classical.byContradiction (fun tmp => c1402 m p363 tmp)
  have n661 : ¬ m.v 175 ≤ m.v 111 := (fun tmp => c1403 m p363 tmp)
  have n2885 : ¬ m.v 247 ≤ m.v 110 := (fun tmp => c113758 m tmp n647)
  have n3054 : ¬ m.v 183 ≤ m.v 85 := (fun tmp => c113727 m tmp n651)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have n462 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c967 m p364 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have p443 : m.v 46 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n442)
  have p3527 : m.v 302 ≤ m.v 247 := Classical.byContradiction (fun tmp => c115797 m tmp n982 n361)
  have p366 : m.v 47 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n365)
  have n3191 : ¬ m.v 175 ≤ m.v 229 := (fun tmp => neg_trans tmp p2082 n365)
  have n903 : ¬ m.v 175 ≤ m.v 157 := (fun tmp => c113927 m tmp n369)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => neg_trans tmp p2006 n369)
  have n3586 : ¬ m.v 175 ≤ m.v 158 := (fun tmp => neg_trans tmp p2104 n369)
  have p376 : m.v 21 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n375)
  have p490 : m.v 46 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p350 p925 tmp)
  have p1973 : m.v 174 ≤ m.v 47 := Classical.byContradiction (fun tmp => c113656 m tmp p349)
  have p3433 : m.v 22 ≤ m.v 47 := Classical.byContradiction (fun tmp => c108929 m tmp p356)
  have p1675 : m.v 158 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p272 p356 tmp)
  have p3421 : m.v 21 ≤ m.v 55 := Classical.byContradiction (fun tmp => c108780 m tmp p358)
  have p1448 : m.v 84 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p1411 p360 tmp)
  have p1447 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p359 p1410 tmp)
  have p749 : 1 < m.q 1263 := Classical.byContradiction (fun tmp => c1880 m p734 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p472 : 1 < m.q 759 := Classical.byContradiction (fun tmp => c1598 m p456 tmp)
  have n752 : ¬ m.v 239 ≤ m.v 95 := (fun tmp => c1603 m p456 tmp)
  have n2922 : ¬ m.v 239 ≤ m.v 110 := (fun tmp => c105375 m tmp n735)
  have n3068 : ¬ m.v 239 ≤ m.v 94 := (fun tmp => c105372 m tmp n737)
  have n3056 : ¬ m.v 247 ≤ m.v 93 := (fun tmp => c105404 m tmp n739)
  have n3584 : ¬ m.v 111 ≤ m.v 94 := (fun tmp => c111956 m tmp n741)
  have n3572 : ¬ m.v 119 ≤ m.v 93 := (fun tmp => c111986 m tmp n743)
  have n675 : ¬ m.v 183 ≤ m.v 119 := (fun tmp => c1433 m p379 tmp)
  have p662 : m.v 111 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n661)
  have n2848 : ¬ m.v 247 ≤ m.v 111 := (fun tmp => c114000 m tmp n661)
  have n2888 : ¬ m.v 110 = m.v 247 := (fun tmp => neg_eq_right tmp n2885)
  have n3574 : ¬ m.v 183 ≤ m.v 157 := (fun tmp => neg_trans tmp p565 n3054)
  have n3179 : ¬ m.v 239 ≤ m.v 165 := (fun tmp => neg_trans tmp p1860 n458)
  have n3292 : ¬ m.v 239 ≤ m.v 174 := (fun tmp => neg_trans tmp p1973 n458)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => neg_trans tmp p1784 n462)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have p469 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n468)
  have p3104 : m.v 166 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p1786 p443 tmp)
  have p1663 : m.v 31 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_trans p465 p366 tmp)
  have n3196 : ¬ m.v 175 = m.v 229 := (fun tmp => neg_eq_left tmp n3191)
  have n894 : ¬ m.q 1263 = 1 := (fun tmp => c1932 m tmp n903)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => neg_eq_right tmp n3500)
  have n3590 : ¬ m.v 158 = m.v 175 := (fun tmp => neg_eq_right tmp n3586)
  have p3261 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => c109256 m tmp p376)
  have p3092 : m.v 158 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p1675 p490 tmp)
  have n3442 : ¬ m.v 158 = m.v 239 := (fun tmp => c8476 m tmp p3433)
  have n3430 : ¬ m.v 157 = m.v 247 := (fun tmp => c8450 m tmp p3421)
  have n905 : ¬ m.v 159 ≤ m.v 157 := (fun tmp => c1933 m p749 tmp)
  have n763 : ¬ m.q 759 = 1 := (fun tmp => c1625 m p472 tmp)
  have n771 : ¬ m.v 119 ≤ m.v 95 := (fun tmp => c1643 m p472 tmp)
  have n2836 : ¬ m.v 375 ≤ m.v 95 := (fun tmp => c105747 m tmp n752)
  have n2925 : ¬ m.v 110 = m.v 239 := (fun tmp => neg_eq_right tmp n2922)
  have n3072 : ¬ m.v 94 = m.v 239 := (fun tmp => neg_eq_right tmp n3068)
  have n3060 : ¬ m.v 93 = m.v 247 := (fun tmp => neg_eq_right tmp n3056)
  have n3589 : ¬ m.v 94 = m.v 111 := (fun tmp => neg_eq_right tmp n3584)
  have n3577 : ¬ m.v 93 = m.v 119 := (fun tmp => neg_eq_right tmp n3572)
  have p676 : m.v 119 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n675)
  have p2625 : m.v 111 ≤ m.v 183 := Classical.byContradiction (fun tmp => c112231 m tmp p662)
  have n2851 : ¬ m.v 111 = m.v 247 := (fun tmp => neg_eq_right tmp n2848)
  have n3578 : ¬ m.v 157 = m.v 183 := (fun tmp => neg_eq_right tmp n3574)
  have n3183 : ¬ m.v 165 = m.v 239 := (fun tmp => neg_eq_right tmp n3179)
  have n3295 : ¬ m.v 174 = m.v 239 := (fun tmp => neg_eq_right tmp n3292)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have p3520 : m.v 37 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p402 p469 tmp)
  have n3110 : ¬ m.v 167 = m.v 239 := (fun tmp => c7673 m tmp p3104)
  have n3098 : ¬ m.v 159 = m.v 303 := (fun tmp => c7647 m tmp p3092)
  have p906 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n905)
  have n3376 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => c116094 m tmp p607 n394 n905)
  have p772 : m.v 95 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n771)
  have n2839 : ¬ m.v 95 = m.v 375 := (fun tmp => neg_eq_right tmp n2836)
  have p2440 : m.v 95 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p772 p676 tmp)
  have n3529 : ¬ m.v 159 = m.v 165 := (fun tmp => c115798 m tmp p3527 p3520)
  have n3381 : ¬ m.v 159 = m.v 229 := (fun tmp => neg_eq_left tmp n3376)
  have n3270 : ¬ m.v 167 = m.v 229 := (fun tmp => c115800 m tmp p3261 n2876 n3295 n3578 n3590 n3589 n3283 n3430 n3442 n3072 n2888 p2440 n3577 n2913 n3060 n2839 n2925 n2851 p2625 p676 n763 n894 n748)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => c116854 m tmp p1447 p1448 p1086)
  have n851 : ¬ m.q 1254 < 1 := (fun tmp => c115960 m tmp n3148 p1710 n1715 n1813 n1629 n1617 n1801 n1690 n1702 n409 n1826 n2048 p313)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1817 m n851 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c116298 m p719 n866 n3356 n3245 n3504 tmp n3381 n3270 n3529 p906 n3098 n3110 n3183 n3171 n894 n3196 p1663 n361)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have n855 : ¬ m.v 230 ≤ m.v 158 := (fun tmp => c1823 m p704 tmp)
  have p1642 : m.v 38 = m.v 158 := Classical.byContradiction (fun tmp => c101093 m n268 n314 n409 n852 n1617 n1629 tmp n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 n3148)
  have n1637 : ¬ m.v 38 ≤ m.v 158 := (fun tmp => neg_trans p411 tmp n855)
  exact neg_eq_left p1642 n1637

theorem c116856 (m : Model) : m.v 14 ≤ m.v 28 → ¬ m.v 38 = m.v 84 → ¬ m.v 30 = m.v 83 → ¬ m.v 22 = m.v 84 → ¬ m.v 22 = m.v 83 → m.v 29 = m.v 85 → False := by
  intro p2779 n1197 n1187 n1446 n1335 p1086
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c116660 m tmp)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => c116413 m tmp)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => c116414 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => c116507 m tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c116375 m tmp)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => c116493 m tmp)
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => c116615 m tmp)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => c116425 m tmp)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => c116613 m tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c116484 m tmp)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => c116436 m tmp)
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c116489 m tmp)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have p1117 : m.v 37 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p402 p1080 tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c102021 m tmp p2779)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c102278 m tmp p2779)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1124 : m.v 38 = m.v 86 := Classical.byContradiction (fun tmp => c106915 m n2558 n1446 tmp n1087 n1187 n1197 n1074 n1062 n61 n1111 n560 n2544 n1099 n1434 n1323 n51 n2532 n2433 n1804 n1693 n1175 n113 n1681 n1184 n160 n1792 n576 n2421 n268 n1163 n1311 n314 n1172 n1422 n618)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 tmp n2421 n2433 n2445)
  have p1116 : m.outer 84 := Classical.byContradiction (fun tmp => c2841 m p1124 tmp p1117)
  have p1707 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p1705 tmp)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c2838 m p1124 p1116 tmp)
  exact neg_trans p1707 p2779 n1115

theorem c116857 (m : Model) : 1 < m.q 175 → ¬ m.v 23 = m.v 174 → ¬ m.v 23 = m.v 46 → m.v 86 ≤ m.v 85 → m.v 174 ≤ m.v 85 → m.v 110 ≤ m.v 85 → m.v 86 ≤ m.v 23 → ¬ m.v 86 = m.v 375 → ¬ m.v 87 = m.v 375 → ¬ m.v 85 = m.v 375 → ¬ m.v 110 = m.v 183 → ¬ m.v 111 = m.v 183 → m.v 156 ≤ m.v 37 → ¬ m.q 686 = 1 → m.v 28 ≤ m.v 83 → m.v 28 ≤ m.v 22 → m.q 742 = 1 → ¬ m.v 47 = m.v 174 → ¬ m.v 55 = m.v 174 → m.v 22 ≤ m.v 21 → ¬ m.q 174 = 1 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → m.v 156 ≤ m.v 22 → ¬ m.v 39 ≤ m.v 156 → ¬ m.v 21 = m.v 158 → False := by
  intro p208 n2344 n3444 p657 p651 p655 p1596 n2654 n2617 n2691 n2666 n2629 p1673 n646 p1114 p3150 p703 n1976 n1939 p359 n346 n2122 n1900 p2043 n1746 n2109
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  have n1415 : ¬ m.v 46 ≤ m.v 102 := (fun tmp => c116804 m tmp)
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  have p3335 : m.v 37 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116417 m tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have p1603 : m.v 110 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116816 m tmp)
  have n347 : ¬ 1 < m.q 686 := (fun tmp => c1387 m tmp p655)
  have p645 : m.q 686 < 1 := Classical.byContradiction (fun tmp => c1363 m n347 tmp n646)
  have n648 : ¬ m.v 110 ≤ m.v 174 := (fun tmp => c1372 m p645 tmp)
  have n2712 : ¬ m.v 111 ≤ m.v 174 := (fun tmp => c111960 m tmp n648)
  have n2716 : ¬ m.v 111 = m.v 174 := (fun tmp => neg_eq_left tmp n2712)
  have n2675 : ¬ m.v 119 ≤ m.v 174 := (fun tmp => c111991 m tmp n648)
  have n2679 : ¬ m.v 119 = m.v 174 := (fun tmp => neg_eq_left tmp n2675)
  have p716 : m.v 92 ≤ m.v 94 := Classical.byContradiction (fun tmp => c1521 m p703 tmp)
  have p2635 : m.v 157 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p2511 p716 tmp)
  have p705 : m.v 230 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1502 m p703 tmp)
  have n2007 : ¬ m.v 46 ≤ m.v 230 := (fun tmp => neg_trans tmp p705 n1415)
  have p708 : m.v 94 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1505 m p703 tmp)
  have n1304 : ¬ m.v 46 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2007)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => neg_trans tmp p2635 n1304)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have p856 : m.v 158 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p577 p708 tmp)
  have n1674 : ¬ m.v 46 ≤ m.v 158 := (fun tmp => neg_trans tmp p856 n2007)
  have n1679 : ¬ m.v 46 = m.v 158 := (fun tmp => neg_eq_left tmp n1674)
  have n702 : ¬ m.q 742 < 1 := (fun tmp => c1492 m tmp p703)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1493 m n702 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c753 m p208 tmp)
  have p363 : 1 < m.q 687 := Classical.byContradiction (fun tmp => c756 m p208 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have n367 : ¬ m.v 175 ≤ m.v 23 := (fun tmp => c765 m p208 tmp)
  have n369 : ¬ m.v 175 ≤ m.v 21 := (fun tmp => c769 m p208 tmp)
  have n373 : ¬ m.v 47 ≤ m.v 21 := (fun tmp => c777 m p208 tmp)
  have n660 : ¬ m.q 687 = 1 := (fun tmp => c1397 m p363 tmp)
  have p379 : 1 < m.q 695 := Classical.byContradiction (fun tmp => c1402 m p363 tmp)
  have n665 : ¬ m.v 175 ≤ m.v 85 := (fun tmp => c1411 m p363 tmp)
  have n669 : ¬ m.v 111 ≤ m.v 85 := (fun tmp => c1419 m p363 tmp)
  have n671 : ¬ m.v 87 ≤ m.v 85 := (fun tmp => c1423 m p363 tmp)
  have n378 : ¬ m.q 183 = 1 := (fun tmp => c787 m p224 tmp)
  have n381 : ¬ m.v 183 ≤ m.v 55 := (fun tmp => c793 m p224 tmp)
  have n385 : ¬ m.v 183 ≤ m.v 22 := (fun tmp => c801 m p224 tmp)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c115993 m p224 n1679 n3198 p3200 p1114 tmp n2109 n2086 n1716 p511 p513 p3150 p3335 n2122 p3483 n514 n2160 p2043 n1900 n268 n1746 n2197 n2087 p417 p413 n409 n394 p1673 p704)
  have n1886 : ¬ m.v 183 ≤ m.v 47 := (fun tmp => c113952 m tmp n365)
  have n1960 : ¬ m.v 175 ≤ m.v 46 := (fun tmp => c113852 m tmp n365)
  have n2700 : ¬ m.v 175 ≤ m.v 110 := (fun tmp => neg_trans tmp p1603 n365)
  have n1874 : ¬ m.v 375 ≤ m.v 23 := (fun tmp => c114044 m tmp n367)
  have n3066 : ¬ m.v 175 ≤ m.v 86 := (fun tmp => neg_trans tmp p1596 n367)
  have n1948 : ¬ m.v 375 ≤ m.v 21 := (fun tmp => c114042 m tmp n369)
  have n2314 : ¬ m.v 183 ≤ m.v 21 := (fun tmp => c113946 m tmp n369)
  have n2326 : ¬ m.v 175 ≤ m.v 22 := (fun tmp => neg_trans tmp p359 n369)
  have n3422 : ¬ m.v 55 ≤ m.v 21 := (fun tmp => c110124 m tmp n373)
  have n3434 : ¬ m.v 47 ≤ m.v 22 := (fun tmp => neg_trans tmp p359 n373)
  have n674 : ¬ m.q 695 = 1 := (fun tmp => c1429 m p379 tmp)
  have n3054 : ¬ m.v 183 ≤ m.v 85 := (fun tmp => c113956 m tmp n665)
  have n3424 : ¬ m.v 119 ≤ m.v 85 := (fun tmp => c112182 m tmp n669)
  have n3436 : ¬ m.v 111 ≤ m.v 86 := (fun tmp => neg_trans tmp p657 n669)
  have n3078 : ¬ m.v 87 ≤ m.v 174 := (fun tmp => neg_trans tmp p651 n671)
  have n3448 : ¬ m.v 87 ≤ m.v 110 := (fun tmp => neg_trans tmp p655 n671)
  have n1923 : ¬ m.v 183 ≤ m.v 46 := (fun tmp => c114126 m tmp n381)
  have n1911 : ¬ m.v 375 ≤ m.v 22 := (fun tmp => c114323 m tmp n385)
  have n223 : ¬ m.q 119 = 1 := (fun tmp => c2478 m tmp p424 p703)
  have n1889 : ¬ m.v 47 = m.v 183 := (fun tmp => neg_eq_right tmp n1886)
  have n1963 : ¬ m.v 46 = m.v 175 := (fun tmp => neg_eq_right tmp n1960)
  have n2703 : ¬ m.v 110 = m.v 175 := (fun tmp => neg_eq_right tmp n2700)
  have n1877 : ¬ m.v 23 = m.v 375 := (fun tmp => neg_eq_right tmp n1874)
  have n3071 : ¬ m.v 86 = m.v 175 := (fun tmp => neg_eq_right tmp n3066)
  have n1951 : ¬ m.v 21 = m.v 375 := (fun tmp => neg_eq_right tmp n1948)
  have n2319 : ¬ m.v 21 = m.v 183 := (fun tmp => neg_eq_right tmp n2314)
  have n2331 : ¬ m.v 22 = m.v 175 := (fun tmp => neg_eq_right tmp n2326)
  have n3420 : ¬ m.v 21 = m.v 55 := (fun tmp => neg_eq_right tmp n3422)
  have n3432 : ¬ m.v 22 = m.v 47 := (fun tmp => neg_eq_right tmp n3434)
  have n3059 : ¬ m.v 85 = m.v 183 := (fun tmp => neg_eq_right tmp n3054)
  have n3429 : ¬ m.v 85 = m.v 119 := (fun tmp => neg_eq_right tmp n3424)
  have n3441 : ¬ m.v 86 = m.v 111 := (fun tmp => neg_eq_right tmp n3436)
  have n3084 : ¬ m.v 87 = m.v 174 := (fun tmp => neg_eq_left tmp n3078)
  have n3454 : ¬ m.v 87 = m.v 110 := (fun tmp => neg_eq_left tmp n3448)
  have n1926 : ¬ m.v 46 = m.v 183 := (fun tmp => neg_eq_right tmp n1923)
  have n1914 : ¬ m.v 22 = m.v 375 := (fun tmp => neg_eq_right tmp n1911)
  have p1902 : m.v 55 = m.v 175 := Classical.byContradiction (fun tmp => c107495 m tmp n1976 n1963 n362 n378 n1889 n346 n3444 n1939 n2331 n1877 n1926 n2319 n1914 n1951 n3420 n3432 n2344)
  have p2642 : m.v 119 = m.v 175 := Classical.byContradiction (fun tmp => c107502 m n2679 n2716 n646 n660 n2703 n3429 n674 n2666 n2617 n2654 n2629 n2691 n3059 n3071 n3084 n3454 tmp n3441)
  have p1898 : m.v 55 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_eq_left p1902 tmp)
  have p1899 : m.v 175 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_eq_right p1902 tmp)
  have p2638 : m.v 119 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_eq_left p2642 tmp)
  have p2639 : m.v 175 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_eq_right p2642 tmp)
  have p225 : m.v 119 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p2638 p1899 tmp)
  have p226 : m.v 55 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p1898 p2639 tmp)
  have n209 : ¬ 1 < m.q 119 := (fun tmp => c457 m tmp p225)
  have n222 : ¬ m.q 119 < 1 := (fun tmp => c458 m tmp p226)
  exact c451 m n209 n222 n223


end RectangularCircumradii.Signed.GPEight
