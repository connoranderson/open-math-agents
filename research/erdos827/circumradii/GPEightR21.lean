import GPEightR20

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c116858 (m : Model) : ¬ m.v 175 ≤ m.v 21 → ¬ 1 < m.q 175 → False := by
  intro n369 n208
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c772 m tmp n369)
  have p370 : m.v 21 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n369)
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c751 m n208 tmp n362)
  exact c770 m p361 p370

theorem c116859 (m : Model) : m.q 119 = 1 → m.v 156 ≤ m.v 37 → m.v 28 ≤ m.v 83 → m.v 28 ≤ m.v 22 → m.q 742 = 1 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → m.v 156 ≤ m.v 22 → ¬ m.v 39 ≤ m.v 156 → ¬ m.v 21 = m.v 158 → False := by
  intro p223 p1673 p1114 p3150 p703 n2122 n1900 p2043 n1746 n2109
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
  have n222 : ¬ m.q 119 < 1 := (fun tmp => c454 m tmp p223)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c2478 m p223 tmp p703)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c455 m n222 tmp)
  exact c115993 m p224 n1679 n3198 p3200 p1114 n424 n2109 n2086 n1716 p511 p513 p3150 p3335 n2122 p3483 n514 n2160 p2043 n1900 n268 n1746 n2197 n2087 p417 p413 n409 n394 p1673 p704

theorem c116860 (m : Model) : m.v 23 ≤ m.v 28 → ¬ m.v 15 = m.v 19 → ¬ m.v 15 = m.v 83 → ¬ m.v 23 = m.v 95 → ¬ m.v 19 = m.v 95 → ¬ m.v 11 = m.v 23 → ¬ m.v 19 = m.v 87 → ¬ m.v 11 = m.v 87 → ¬ m.v 10 = m.v 31 → ¬ m.v 10 = m.v 95 → ¬ m.v 15 = m.v 159 → m.v 31 ≤ m.v 23 → ¬ m.q 87 = 1 → ¬ m.v 10 = m.v 159 → ¬ m.q 671 = 1 → ¬ m.v 11 = m.v 159 → ¬ m.q 159 = 1 → ¬ m.v 83 ≤ m.v 28 → ¬ m.v 31 = m.v 87 → False := by
  intro p3186 n2482 n1742 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p291 n67 n1348 n590 n1200 n283 n1115 n1088
  have p436 : m.v 31 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_trans p291 p3186 tmp)
  have n1374 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans tmp p3186 n1115)
  have n1226 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => neg_trans tmp p436 n1115)
  have n1372 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1374)
  have n1224 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1226)
  exact c107477 m n1088 n1372 n67 n2470 n283 n1063 n1200 n1212 n1075 n1348 n1360 n590 n1718 n1730 n1224 n1742 n2458 n2482

theorem c116861 (m : Model) : ¬ m.v 15 = m.v 19 → ¬ m.v 13 = m.v 23 → ¬ 1 < m.q 175 → ¬ m.v 15 = m.v 83 → ¬ m.v 14 = m.v 19 → ¬ m.q 119 = 1 → ¬ m.v 175 = m.v 302 → ¬ m.v 23 = m.v 95 → ¬ m.v 19 = m.v 95 → ¬ m.v 11 = m.v 23 → ¬ m.v 19 = m.v 87 → ¬ m.v 11 = m.v 87 → ¬ m.v 10 = m.v 31 → ¬ m.v 10 = m.v 95 → ¬ m.v 15 = m.v 159 → m.v 31 ≤ m.v 23 → ¬ m.q 87 = 1 → ¬ m.v 10 = m.v 159 → ¬ m.v 13 = m.v 87 → ¬ m.q 671 = 1 → ¬ m.v 11 = m.v 159 → ¬ m.q 159 = 1 → m.v 159 ≤ m.v 238 → ¬ m.v 183 = m.v 230 → m.v 231 ≤ m.v 111 → m.v 111 ≤ m.v 231 → m.v 231 ≤ m.v 183 → m.q 1253 = 1 → ¬ m.v 156 = m.v 247 → ¬ m.v 46 = m.v 157 → ¬ m.v 46 = m.v 158 → ¬ m.v 158 = m.v 239 → ¬ m.v 158 = m.v 231 → ¬ m.v 166 = m.v 231 → ¬ m.v 158 = m.v 175 → ¬ m.v 158 = m.v 167 → ¬ m.v 156 = m.v 183 → ¬ m.v 83 ≤ m.v 28 → m.v 28 ≤ m.v 83 → 1 < m.q 1254 → ¬ m.v 183 = m.v 231 → m.v 28 ≤ m.v 22 → m.v 22 ≤ m.v 28 → ¬ m.v 30 = m.v 83 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → ¬ m.v 156 = m.v 311 → ¬ m.v 39 ≤ m.v 156 → m.v 21 = m.v 84 → ¬ m.v 31 = m.v 87 → False := by
  intro n2482 n2655 n208 n1742 n2445 n223 n3419 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p291 n67 n1348 n1915 n590 n1200 n283 p3450 n3197 p2750 p2749 p3157 p838 n3393 n1716 n1679 n3442 n3405 n3294 n3590 n3553 n3541 n1115 p1114 p704 n3160 p3150 p3149 n1187 n2122 n1900 n3282 n1746 p1409 n1088
  have n2769 : ¬ m.v 84 ≤ m.v 158 := (fun tmp => c116772 m tmp)
  have n407 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c116176 m tmp)
  have p396 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => c116188 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have p421 : m.v 30 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116689 m tmp)
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p844 p396 tmp)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => neg_trans p3150 tmp n407)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => neg_trans p1411 tmp n2769)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have n3186 : ¬ m.v 23 ≤ m.v 28 := (fun tmp => c116860 m tmp n2482 n1742 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p291 n67 n1348 n590 n1200 n283 n1115 n1088)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c115998 m n3186 tmp p3149)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c116003 m n3186 n2086 n1716 p511 n3222 p513 p3149 n2109 n2122 p3483 n514 n2160 n1900 n268 n1746 n2197 n2087 p421 p417 p413 n409 p1673 n394 tmp p704 p1114)
  have p379 : 1 < m.q 695 := Classical.byContradiction (fun tmp => c790 m p224 tmp)
  have n381 : ¬ m.v 183 ≤ m.v 55 := (fun tmp => c793 m p224 tmp)
  have p429 : m.v 31 ≤ m.v 231 := Classical.byContradiction (fun tmp => c897 m p424 tmp)
  have p435 : m.v 28 ≤ m.v 39 := Classical.byContradiction (fun tmp => c909 m p424 tmp)
  have p437 : m.v 28 ≤ m.v 31 := Classical.byContradiction (fun tmp => c913 m p424 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c2547 m tmp p424 p838)
  have n675 : ¬ m.v 183 ≤ m.v 119 := (fun tmp => c1433 m p379 tmp)
  have n1812 : ¬ m.v 183 ≤ m.v 39 := (fun tmp => c114119 m tmp n381)
  have p1700 : m.v 31 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p429 p3157 tmp)
  have p3396 : m.v 22 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p3149 p435 tmp)
  have p3285 : m.v 22 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p3149 p437 tmp)
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c751 m n208 tmp n362)
  have n371 : ¬ m.v 47 ≤ m.v 23 := (fun tmp => c116046 m tmp p3450 n3419 n2109 n2482 n2445 p3200 n1679 n223 n3198 n3197 p1700 n675 n1812 n381 n1716 p3285 p3396 p2750 p2749 n3160 p3150 n1915 n1062 n2122 n1063 n362 n1187 n1900 n2655 n576 n590 n268 n1163 n1200 n1693 n1730 n283 p424 n3541 n3590 n3553 n3282 n3393 n3442 n3405 n3294 p874 n866 p734 n852 p1410)
  have n372 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c774 m p361 tmp)
  exact neg_total n372 n371

theorem c116862 (m : Model) : m.v 38 = m.v 86 → ¬ m.v 14 = m.v 19 → ¬ m.v 38 ≤ m.v 92 → m.v 21 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro p1124 n2445 n1339 p1409 p1086
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  have n630 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c116666 m tmp)
  have p200 : m.v 46 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116724 m tmp)
  have p2608 : m.v 46 ≤ m.v 10 := Classical.byContradiction (fun tmp => c116719 m tmp)
  have p202 : m.v 46 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116808 m tmp)
  have p406 : m.v 29 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116217 m tmp)
  have n701 : ¬ m.v 92 ≤ m.v 93 := (fun tmp => c116149 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n2826 : ¬ m.v 111 = m.v 229 := (fun tmp => c116194 m tmp)
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  have p986 : m.v 230 ≤ m.v 302 := Classical.byContradiction (fun tmp => c116644 m tmp)
  have n790 : ¬ m.v 102 ≤ m.v 101 := (fun tmp => c116540 m tmp)
  have p990 : m.v 230 ≤ m.v 238 := Classical.byContradiction (fun tmp => c116645 m tmp)
  have n1425 : ¬ m.v 11 ≤ m.v 230 := (fun tmp => c116675 m tmp)
  have n416 : ¬ m.v 28 ≤ m.v 230 := (fun tmp => c116656 m tmp)
  have p1796 : m.v 230 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116731 m tmp)
  have p625 : m.v 102 ≤ m.v 86 := Classical.byContradiction (fun tmp => c116700 m tmp)
  have n620 : ¬ m.v 102 ≤ m.v 166 := (fun tmp => c116661 m tmp)
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c116707 m tmp)
  have p619 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => c116692 m tmp)
  have p1416 : m.v 102 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116822 m tmp)
  have n407 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c116176 m tmp)
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have n1415 : ¬ m.v 46 ≤ m.v 102 := (fun tmp => c116804 m tmp)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  have n2510 : ¬ m.v 92 ≤ m.v 157 := (fun tmp => c116258 m tmp)
  have n2636 : ¬ m.v 102 ≤ m.v 165 := (fun tmp => c116596 m tmp)
  have p700 : m.v 93 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116171 m tmp)
  have n550 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c116268 m tmp)
  have p2329 : m.v 38 ≤ m.v 303 := Classical.byContradiction (fun tmp => c116638 m tmp)
  have p396 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => c116188 m tmp)
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c116658 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  have n2769 : ¬ m.v 84 ≤ m.v 158 := (fun tmp => c116772 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n2606 : ¬ m.v 10 = m.v 46 := (fun tmp => c116782 m tmp)
  have n1148 : ¬ m.v 22 = m.v 110 := (fun tmp => c116829 m tmp)
  have n192 : ¬ m.q 110 = 1 := (fun tmp => c116786 m tmp)
  have n1866 : ¬ m.v 10 = m.v 110 := (fun tmp => c116825 m tmp)
  have n1878 : ¬ m.v 13 = m.v 86 := (fun tmp => c116841 m tmp)
  have n2618 : ¬ m.v 13 = m.v 22 := (fun tmp => c116842 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  have n1443 : ¬ m.v 28 = m.v 94 := (fun tmp => c116756 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have n1247 : ¬ m.v 14 = m.v 230 := (fun tmp => c116740 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n1431 : ¬ m.v 11 = m.v 230 := (fun tmp => c116737 m tmp)
  have n1320 : ¬ m.v 12 = m.v 230 := (fun tmp => c116738 m tmp)
  have n2754 : ¬ m.v 11 = m.v 38 := (fun tmp => c116426 m tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c116375 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n2766 : ¬ m.v 12 = m.v 30 := (fun tmp => c116560 m tmp)
  have n2014 : ¬ m.v 11 = m.v 102 := (fun tmp => c116487 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  have n3482 : ¬ m.v 30 ≤ m.v 37 := (fun tmp => c116684 m tmp)
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  have p3335 : m.v 37 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116417 m tmp)
  have p173 : m.v 14 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116447 m tmp)
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116463 m tmp)
  have n2026 : ¬ m.v 12 = m.v 94 := (fun tmp => c116561 m tmp)
  have n1259 : ¬ m.v 30 = m.v 102 := (fun tmp => c116748 m tmp)
  have n1332 : ¬ m.v 28 = m.v 102 := (fun tmp => c116752 m tmp)
  have n508 : ¬ m.v 303 ≤ m.v 37 := (fun tmp => c116543 m tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  have p787 : m.v 102 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116590 m tmp)
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p1410 p559 tmp)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c116855 m tmp n1339 p1409 p1086)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => neg_trans tmp p276 n360)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1299 tmp n3211)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans p1299 tmp n360)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 tmp n2421 n2433 n2445)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => neg_trans p1411 tmp n2769)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have n1376 : ¬ m.v 39 ≤ m.v 92 := (fun tmp => c109672 m n1339 tmp)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1376)
  have p1340 : m.v 92 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1339 tmp)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_trans p549 p1340 tmp)
  have p2043 : m.v 156 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p1710 p323 tmp)
  have n1450 : ¬ m.v 30 ≤ m.v 92 := (fun tmp => neg_trans p417 tmp n1339)
  have n1894 : ¬ m.v 30 ≤ m.v 157 := (fun tmp => neg_trans tmp p2511 n1450)
  have n1900 : ¬ m.v 30 = m.v 157 := (fun tmp => neg_eq_left tmp n1894)
  have n2116 : ¬ m.v 22 ≤ m.v 157 := (fun tmp => neg_trans p276 tmp n1894)
  have n2122 : ¬ m.v 22 = m.v 157 := (fun tmp => neg_eq_left tmp n2116)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1410 tmp n360)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have n3322 : ¬ m.v 21 ≤ m.v 38 := (fun tmp => neg_trans tmp p323 n360)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans p1410 tmp n3322)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c116856 m tmp n1197 n1187 n1446 n1335 p1086)
  have n2778 : ¬ m.v 14 = m.v 28 := (fun tmp => neg_eq_left tmp n2779)
  have p703 : m.q 742 = 1 := Classical.byContradiction (fun tmp => c116329 m n1339 n2778 tmp n410 n409)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_left tmp n1339)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c115967 m n1339 n2778 n1345 tmp p549 n420 n409 p313)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have p359 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n360 tmp)
  have p1336 : m.v 22 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p359 p1299 tmp)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3150 p1336 tmp)
  have n702 : ¬ m.q 742 < 1 := (fun tmp => c1492 m tmp p703)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1493 m n702 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n1339)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => neg_trans p2329 tmp n1709)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have p710 : m.v 92 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1509 m p703 tmp)
  have n857 : ¬ m.v 230 ≤ m.v 156 := (fun tmp => neg_trans p710 tmp n550)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p705 : m.v 230 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1502 m p703 tmp)
  have p2933 : m.v 230 ≤ m.v 103 := Classical.byContradiction (fun tmp => c114381 m tmp p705)
  have p2956 : m.v 93 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p700 p710 tmp)
  have p3509 : m.v 93 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p2956 p2933 tmp)
  have n3516 : ¬ m.v 157 = m.v 167 := (fun tmp => c8657 m tmp p3509)
  have p714 : m.v 92 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1517 m p703 tmp)
  have p3497 : m.v 92 ≤ m.v 111 := Classical.byContradiction (fun tmp => c110961 m p714 tmp)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => c8631 m tmp p3497)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have p706 : m.v 102 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1501 m p703 tmp)
  have p2919 : m.v 102 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103946 m p706 tmp)
  have n3253 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => neg_trans p2919 tmp n2636)
  have n3257 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3253)
  have p716 : m.v 92 ≤ m.v 94 := Classical.byContradiction (fun tmp => c1521 m p703 tmp)
  have n2634 : ¬ m.v 94 ≤ m.v 157 := (fun tmp => neg_trans p716 tmp n2510)
  have p708 : m.v 94 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1505 m p703 tmp)
  have p3030 : m.v 94 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103811 m p708 tmp)
  have n3364 : ¬ m.v 231 ≤ m.v 157 := (fun tmp => neg_trans p3030 tmp n2634)
  have n3368 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_right tmp n3364)
  have p2981 : m.v 92 ≤ m.v 239 := Classical.byContradiction (fun tmp => c110996 m p710 tmp)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => neg_trans p2981 tmp n550)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c116334 m tmp n3516 n3368 n3257 n866 n3504 n852 n857 n3356 n3245 p734)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p844 p396 tmp)
  have n223 : ¬ m.q 119 = 1 := (fun tmp => c116859 m tmp p1673 p1114 p3150 p703 n2122 n1900 p2043 n1746 n2109)
  have n1742 : ¬ m.v 15 = m.v 83 := (fun tmp => c115983 m tmp n223 p1705)
  have n1817 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => c106912 m tmp n2445 n1087 n1187 n1074 n1062 n61 n560 n1323 n51 n2433 n1693 n1175 n113 n1681 n576 n2421 n268 n1163 n1311)
  have n2631 : ¬ m.v 14 ≤ m.v 21 := (fun tmp => neg_trans tmp p1410 n1817)
  have n2630 : ¬ m.v 14 = m.v 21 := (fun tmp => neg_eq_left tmp n2631)
  have p1081 : m.v 85 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_right p1086 tmp)
  have p2635 : m.v 157 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p2511 p716 tmp)
  have n2007 : ¬ m.v 46 ≤ m.v 230 := (fun tmp => neg_trans tmp p705 n1415)
  have n1304 : ¬ m.v 46 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2007)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => neg_trans tmp p2635 n1304)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c720 m p345 tmp)
  have n3210 : ¬ m.v 21 = m.v 30 := (fun tmp => neg_eq_left tmp n3211)
  have p856 : m.v 158 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p577 p708 tmp)
  have n1674 : ¬ m.v 46 ≤ m.v 158 := (fun tmp => neg_trans tmp p856 n2007)
  have n1679 : ¬ m.v 46 = m.v 158 := (fun tmp => neg_eq_left tmp n1674)
  have n358 : ¬ m.v 21 ≤ m.v 46 := (fun tmp => c744 m p345 tmp)
  have p357 : m.v 46 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n358 tmp)
  have n350 : ¬ m.v 46 ≤ m.v 174 := (fun tmp => c728 m p345 tmp)
  have p349 : m.v 174 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total n350 tmp)
  have n2091 : ¬ m.v 19 ≤ m.v 174 := (fun tmp => neg_trans p3200 tmp n350)
  have n2097 : ¬ m.v 19 = m.v 174 := (fun tmp => neg_eq_left tmp n2091)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => neg_trans p3150 tmp n407)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c115995 m tmp n3210 n2097 p355 p349 p357 n346 n1679 n3198 p3200 n2109 n1716 n3222 n2122 n1900 n268 p734)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c923 m n438 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have p469 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n468)
  have n1413 : ¬ m.v 29 ≤ m.v 92 := (fun tmp => c106919 m p1409 tmp p1416)
  have p1414 : m.v 92 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n1413 tmp)
  have p709 : m.v 230 ≤ m.v 92 := Classical.byContradiction (fun tmp => c1510 m p703 tmp)
  have p2217 : m.v 230 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p709 p1414 tmp)
  have n2303 : ¬ m.v 31 ≤ m.v 230 := (fun tmp => neg_trans tmp p2217 n468)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p619 p706 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => neg_trans p3030 tmp n578)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => c7804 m p3148 tmp)
  have p3018 : m.v 92 ≤ m.v 247 := Classical.byContradiction (fun tmp => c103725 m p710 tmp)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => neg_trans p3018 tmp n550)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => neg_trans p2919 tmp n620)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have p712 : m.v 94 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1513 m p703 tmp)
  have p3546 : m.v 94 ≤ m.v 103 := Classical.byContradiction (fun tmp => c111239 m tmp p712)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => c8747 m tmp p3546)
  have p2824 : m.v 230 ≤ m.v 119 := Classical.byContradiction (fun tmp => c114382 m tmp p705)
  have p3534 : m.v 92 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p710 p2824 tmp)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => c8721 m tmp p3534)
  have n2908 : ¬ m.v 311 ≤ m.v 92 := (fun tmp => c109765 m tmp n1339)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => neg_trans tmp p549 n2908)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have p2353 : m.v 230 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p705 p625 tmp)
  have p3153 : m.v 92 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p710 p2353 tmp)
  have p3151 : m.outer 1254 := Classical.byContradiction (fun tmp => c7773 m p3148 tmp p3153)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => c7776 m p3148 p3151 tmp)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => c104637 m tmp n3156)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have p3413 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116043 m tmp n3197 n3160 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n2303)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c591 m tmp n286)
  have p289 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p3413 p1796 tmp)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c597 m tmp p289)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c581 m n130 tmp n283)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have n3260 : ¬ m.v 23 ≤ m.v 29 := (fun tmp => neg_trans tmp p469 n292)
  have n1558 : ¬ m.v 23 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n3260)
  have n1557 : ¬ m.v 23 = m.v 85 := (fun tmp => neg_eq_left tmp n1558)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c958 m p364 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have p485 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n484)
  have p3557 : m.v 38 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p417 p485 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have p3409 : m.v 38 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p3557 p291 tmp)
  have n3419 : ¬ m.v 175 = m.v 302 := (fun tmp => c116042 m tmp n3197 n3160 p3409 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have p1447 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p359 p1410 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3150 p1447 tmp)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2741 m p1086 tmp p1077)
  have n1082 : ¬ m.v 30 ≤ m.v 86 := (fun tmp => c2742 m p1086 p1079 tmp)
  have p1083 : m.v 86 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n1082 tmp)
  have p3298 : m.v 30 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p485 p291 tmp)
  have p1596 : m.v 86 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p1083 p3298 tmp)
  have p3261 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p469 p291 tmp)
  have p1559 : m.v 85 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p1081 p3261 tmp)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c261 m tmp n130)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have n2890 : ¬ m.v 15 ≤ m.v 29 := (fun tmp => neg_trans tmp p469 n139)
  have n1928 : ¬ m.v 15 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n2890)
  have n1927 : ¬ m.v 15 = m.v 85 := (fun tmp => neg_eq_left tmp n1928)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans tmp p132 n292)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1497 m n702 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have n3043 : ¬ m.v 95 ≤ m.v 230 := (fun tmp => neg_trans tmp p709 n730)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n3043)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1243 m tmp n592)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have p3044 : m.v 230 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p709 p731 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p3413 p3044 tmp)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1241 m tmp p591)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1235 m n284 tmp n590)
  have n600 : ¬ m.v 83 ≤ m.v 95 := (fun tmp => c1258 m p589 tmp)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103242 m tmp n600)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n296 : ¬ m.v 19 ≤ m.v 23 := (fun tmp => c610 m p282 tmp)
  have n2471 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => c101991 m tmp n296)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => neg_eq_left tmp n2471)
  have n1084 : ¬ m.v 31 ≤ m.v 87 := (fun tmp => c2744 m p1086 p1079 tmp)
  have p1085 : m.v 87 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n1084 tmp)
  have n294 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c606 m p282 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n294)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c262 m tmp n130)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c146 m p66 tmp)
  have p75 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n76 tmp)
  have n143 : ¬ m.v 11 ≤ m.v 15 := (fun tmp => c286 m p128 tmp)
  have p142 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n143 tmp)
  have p79 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101919 m p142 tmp)
  have n141 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c282 m p128 tmp)
  have n1731 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n141)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => neg_eq_left tmp n1731)
  have n2459 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c101400 m tmp n141)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => neg_eq_left tmp n2459)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c274 m p128 tmp)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c101412 m tmp n137)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans tmp p591 n135)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c130 m p66 tmp)
  have n478 : ¬ m.v 247 ≤ m.v 30 := (fun tmp => c999 m p380 tmp)
  have n2133 : ¬ m.v 375 ≤ m.v 30 := (fun tmp => c105964 m tmp n478)
  have n2651 : ¬ m.v 375 ≤ m.v 86 := (fun tmp => neg_trans tmp p1083 n2133)
  have n2654 : ¬ m.v 86 = m.v 375 := (fun tmp => neg_eq_right tmp n2651)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n416)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c102563 m tmp n1844)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have p1919 : m.v 159 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p3413 p2217 tmp)
  have n1915 : ¬ m.v 13 = m.v 87 := (fun tmp => c4776 m tmp p1919)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n1425)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n1158 : ¬ m.v 47 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n464)
  have n2614 : ¬ m.v 375 ≤ m.v 87 := (fun tmp => c110248 m tmp n1158)
  have n2617 : ¬ m.v 87 = m.v 375 := (fun tmp => neg_eq_right tmp n2614)
  have p447 : m.v 29 ≤ m.v 238 := Classical.byContradiction (fun tmp => c115996 m tmp n438)
  have n2170 : ¬ m.v 375 ≤ m.v 29 := (fun tmp => c106653 m tmp p447)
  have n2688 : ¬ m.v 375 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n2170)
  have n2691 : ¬ m.v 85 = m.v 375 := (fun tmp => neg_eq_right tmp n2688)
  have n466 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c975 m p364 tmp)
  have n1230 : ¬ m.v 47 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n466)
  have n1235 : ¬ m.v 47 = m.v 85 := (fun tmp => neg_eq_left tmp n1230)
  have p3450 : m.v 159 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p3413 p990 tmp)
  have n2846 : ¬ m.v 230 ≤ m.v 101 := (fun tmp => neg_trans p706 tmp n790)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c104949 m tmp n2846)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have p2734 : m.v 102 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p706 p990 tmp)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => c6773 m tmp p2734)
  have p2722 : m.v 94 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p708 p986 tmp)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => c6747 m tmp p2722)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => neg_trans p2329 tmp n1339)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => neg_trans tmp p700 n2871)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n3006 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => neg_trans tmp p694 n730)
  have n2875 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_right tmp n2871)
  have n2982 : ¬ m.v 239 ≤ m.v 92 := (fun tmp => c105568 m tmp p710)
  have n2986 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_right tmp n2982)
  have n726 : ¬ m.v 103 ≤ m.v 95 := (fun tmp => c1543 m p425 tmp)
  have p727 : m.v 95 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n726)
  have n3473 : ¬ m.v 102 ≤ m.v 93 := (fun tmp => neg_trans p714 tmp n701)
  have n2994 : ¬ m.v 231 ≤ m.v 93 := (fun tmp => neg_trans p2919 tmp n3473)
  have n2998 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_right tmp n2994)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1525 m p425 tmp)
  have n2883 : ¬ m.v 231 ≤ m.v 101 := (fun tmp => neg_trans p2919 tmp n790)
  have n2887 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_right tmp n2883)
  have n3498 : ¬ m.v 111 ≤ m.v 92 := (fun tmp => c112148 m tmp p714)
  have n3503 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_right tmp n3498)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1495 m n702 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p746 : m.v 93 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p700 p716 tmp)
  have n2932 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => c111856 m tmp p705)
  have n3547 : ¬ m.v 103 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2932)
  have n3510 : ¬ m.v 103 ≤ m.v 93 := (fun tmp => neg_trans tmp p746 n3547)
  have n3515 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_right tmp n3510)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c115791 m n2826 n3006 n748 tmp n688 n3503 n3515 n2875 n2986 n2998 n2887 p731 p727 n718 n2801 n2728 n2740 n2813)
  have p2749 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2753 tmp)
  have p3157 : m.v 231 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total n3156 tmp)
  have p2625 : m.v 111 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p2749 p3157 tmp)
  have n2663 : ¬ m.v 183 ≤ m.v 110 := (fun tmp => c112235 m p2625 tmp)
  have n2666 : ¬ m.v 110 = m.v 183 := (fun tmp => neg_eq_right tmp n2663)
  have n2626 : ¬ m.v 183 ≤ m.v 111 := (fun tmp => neg_trans tmp p2749 n3156)
  have n2629 : ¬ m.v 111 = m.v 183 := (fun tmp => neg_eq_right tmp n2626)
  have n1162 : ¬ m.v 47 = m.v 87 := (fun tmp => neg_eq_left tmp n1158)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c921 m n438 tmp)
  have n495 : ¬ m.v 46 ≤ m.v 38 := (fun tmp => c1035 m p441 tmp)
  have p496 : m.v 38 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n495)
  have n2416 : ¬ m.v 111 ≤ m.v 159 := (fun tmp => c116059 m tmp n748 p687)
  have p2417 : m.v 159 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n2416 tmp)
  have p2454 : m.v 159 ≤ m.v 119 := Classical.byContradiction (fun tmp => c112988 m tmp p2417)
  have n646 : ¬ m.q 686 = 1 := (fun tmp => c2631 m tmp p703 p838)
  have p2750 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2753 tmp)
  have n1521 : ¬ m.v 22 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n3223)
  have n1520 : ¬ m.v 22 = m.v 85 := (fun tmp => neg_eq_left tmp n1521)
  have p3067 : m.v 94 ≤ m.v 239 := Classical.byContradiction (fun tmp => c111285 m p708 tmp)
  have n3438 : ¬ m.v 239 ≤ m.v 158 := (fun tmp => neg_trans p3067 tmp n578)
  have n3442 : ¬ m.v 158 = m.v 239 := (fun tmp => neg_eq_right tmp n3438)
  have p3583 : m.v 94 ≤ m.v 111 := Classical.byContradiction (fun tmp => c111240 m tmp p712)
  have n3590 : ¬ m.v 158 = m.v 175 := (fun tmp => c8837 m tmp p3583)
  have p2748 : m.v 230 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p705 p787 tmp)
  have p2415 : m.v 158 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p856 p2748 tmp)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n1337)
  have n3112 : ¬ m.v 21 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n360)
  have n2853 : ¬ m.v 14 ≤ m.v 29 := (fun tmp => neg_trans tmp p406 n2779)
  have n1891 : ¬ m.v 14 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n2853)
  have n1890 : ¬ m.v 14 = m.v 85 := (fun tmp => neg_eq_left tmp n1891)
  have p3149 : m.v 22 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3148 tmp)
  have n1180 : ¬ m.v 21 ≤ m.v 110 := (fun tmp => neg_trans tmp p194 n358)
  have n1185 : ¬ m.v 21 = m.v 110 := (fun tmp => neg_eq_left tmp n1180)
  have n1168 : ¬ m.v 13 ≤ m.v 174 := (fun tmp => neg_trans p202 tmp n350)
  have n1173 : ¬ m.v 13 = m.v 174 := (fun tmp => neg_eq_left tmp n1168)
  have n1497 : ¬ m.v 10 ≤ m.v 174 := (fun tmp => neg_trans p2608 tmp n350)
  have n1496 : ¬ m.v 10 = m.v 174 := (fun tmp => neg_eq_left tmp n1497)
  have n1131 : ¬ m.v 14 ≤ m.v 174 := (fun tmp => neg_trans p200 tmp n350)
  have n1136 : ¬ m.v 14 = m.v 174 := (fun tmp => neg_eq_left tmp n1131)
  have n1972 : ¬ m.v 47 ≤ m.v 174 := (fun tmp => c109962 m tmp n350)
  have n1976 : ¬ m.v 47 = m.v 174 := (fun tmp => neg_eq_left tmp n1972)
  have n1935 : ¬ m.v 55 ≤ m.v 174 := (fun tmp => c109994 m tmp n350)
  have n1939 : ¬ m.v 55 = m.v 174 := (fun tmp => neg_eq_left tmp n1935)
  have n1509 : ¬ m.v 21 ≤ m.v 86 := (fun tmp => neg_trans p1411 tmp n630)
  have n1508 : ¬ m.v 21 = m.v 86 := (fun tmp => neg_eq_left tmp n1509)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have p1117 : m.v 37 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p402 p1080 tmp)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2766 m p1086 tmp)
  have p1120 : m.v 86 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_eq_right p1124 tmp)
  have p1116 : m.outer 84 := Classical.byContradiction (fun tmp => c2841 m p1124 tmp p1117)
  have n1156 : ¬ m.v 46 ≤ m.v 86 := (fun tmp => neg_trans tmp p1120 n495)
  have p1157 : m.v 86 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1120 p496 tmp)
  have n1121 : ¬ m.v 39 ≤ m.v 87 := (fun tmp => c2842 m p1124 p1116 tmp)
  have n1161 : ¬ m.v 46 = m.v 86 := (fun tmp => neg_eq_left tmp n1156)
  have p1198 : m.v 46 = m.v 85 := Classical.byContradiction (fun tmp => c107479 m n1508 n1148 n51 n1890 n2630 n192 n1161 n346 n1136 n1173 n1185 n1496 n646 n1866 n1878 tmp n2606 n2618 n1520)
  have p1193 : m.v 46 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1198 tmp)
  have n652 : ¬ m.v 85 ≤ m.v 174 := (fun tmp => neg_trans p1193 tmp n350)
  have p655 : m.v 110 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p194 p1193 tmp)
  have p651 : m.v 174 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p349 p1193 tmp)
  have p657 : m.v 86 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p1157 p1193 tmp)
  have n3445 : ¬ m.v 23 ≤ m.v 46 := (fun tmp => neg_trans tmp p1193 n1558)
  have n2338 : ¬ m.v 23 ≤ m.v 174 := (fun tmp => neg_trans p1559 tmp n652)
  have n3444 : ¬ m.v 23 = m.v 46 := (fun tmp => neg_eq_left tmp n3445)
  have n2344 : ¬ m.v 23 = m.v 174 := (fun tmp => neg_eq_left tmp n2338)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c116857 m tmp n2344 n3444 p657 p651 p655 p1596 n2654 n2617 n2691 n2666 n2629 p1673 n646 p1114 p3150 p703 n1976 n1939 p359 n346 n2122 n1900 p2043 n1746 n2109)
  have p206 : m.q 111 < 1 := Classical.byContradiction (fun tmp => c423 m tmp n208)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c691 m tmp n208)
  have n207 : ¬ m.q 111 = 1 := (fun tmp => c422 m p206 tmp)
  have n213 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c432 m p206 tmp)
  have n217 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c440 m p206 tmp)
  have n221 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c448 m p206 tmp)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have n1904 : ¬ m.v 10 ≤ m.v 111 := (fun tmp => neg_trans p79 tmp n213)
  have n2644 : ¬ m.v 10 ≤ m.v 47 := (fun tmp => neg_trans p79 tmp n217)
  have p220 : m.v 15 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n221 tmp)
  have n2656 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => neg_trans tmp p75 n221)
  have n1903 : ¬ m.v 10 = m.v 111 := (fun tmp => neg_eq_left tmp n1904)
  have n2643 : ¬ m.v 10 = m.v 47 := (fun tmp => neg_eq_left tmp n2644)
  have n2655 : ¬ m.v 13 = m.v 23 := (fun tmp => neg_eq_left tmp n2656)
  have p369 : m.v 175 ≤ m.v 21 := Classical.byContradiction (fun tmp => c116858 m tmp n208)
  have n1534 : ¬ m.v 10 ≤ m.v 175 := (fun tmp => c107702 m tmp p369)
  have n1205 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => c108184 m tmp p369)
  have n2128 : ¬ m.v 19 ≤ m.v 175 := (fun tmp => c108528 m tmp p369)
  have n2251 : ¬ m.v 21 ≤ m.v 167 := (fun tmp => c113827 m tmp p369)
  have p2252 : m.v 167 ≤ m.v 21 := Classical.byContradiction (fun tmp => c113515 m tmp p369)
  have n1533 : ¬ m.v 10 = m.v 175 := (fun tmp => neg_eq_left tmp n1534)
  have n1210 : ¬ m.v 13 = m.v 175 := (fun tmp => neg_eq_left tmp n1205)
  have n638 : ¬ m.v 84 ≤ m.v 167 := (fun tmp => neg_trans p1410 tmp n2251)
  have p637 : m.v 167 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p2252 p1410 tmp)
  have n632 : ¬ m.q 679 = 1 := (fun tmp => c1349 m tmp n638)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1347 m tmp p637)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1331 m n331 tmp n632)
  have n644 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c1360 m p631 tmp)
  have n1546 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => neg_trans p1411 tmp n644)
  have n1545 : ¬ m.v 21 = m.v 87 := (fun tmp => neg_eq_left tmp n1546)
  have p2482 : m.v 15 = m.v 19 := Classical.byContradiction (fun tmp => c116861 m tmp n2655 n208 n1742 n2445 n223 n3419 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p291 n67 n1348 n1915 n590 n1200 n283 p3450 n3197 p2750 p2749 p3157 p838 n3393 n1716 n1679 n3442 n3405 n3294 n3590 n3553 n3541 n1115 p1114 p704 n3160 p3150 p3149 n1187 n2122 n1900 n3282 n1746 p1409 n1088)
  have p2484 : m.v 19 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2482 tmp)
  have n2668 : ¬ m.v 15 ≤ m.v 21 := (fun tmp => c108407 m tmp p2484)
  have p2410 : m.v 19 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p2484 p220 tmp)
  have n1133 : ¬ m.v 15 ≤ m.v 175 := (fun tmp => neg_trans p2484 tmp n2128)
  have n2667 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_left tmp n2668)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c115999 m p1705 tmp n1443 n2109 n1332 n2086 n1716 p511 p787 p513 n508 n2779 n1247 n1259 p3150 p3149 n2026 p276 p173 p3335 n2122 p3483 n3482 n514 n2160 p2043 n2014 n2766 n113 n160 n2754 n1320 n1431 n1900 n268 n1746 n2197 n2087 p417 p413 n409 p2454 p2415 p687 n394 p1673 p704 p1409 p2410)
  have n1137 : ¬ m.v 15 = m.v 175 := (fun tmp => neg_eq_left tmp n1133)
  have p427 : m.v 39 ≤ m.v 231 := Classical.byContradiction (fun tmp => c893 m p424 tmp)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => c894 m p424 tmp)
  have p434 : m.v 39 ≤ m.v 28 := Classical.byContradiction (fun tmp => c910 m p424 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c2547 m tmp p424 p838)
  have p1404 : m.v 39 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p427 p2750 tmp)
  have p1405 : m.v 111 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p2749 p426 tmp)
  have n3359 : ¬ m.v 21 ≤ m.v 39 := (fun tmp => neg_trans tmp p434 n3112)
  have n667 : ¬ m.v 111 ≤ m.v 87 := (fun tmp => neg_trans p1404 tmp n1121)
  have n1145 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans tmp p1405 n340)
  have n1217 : ¬ m.v 21 ≤ m.v 111 := (fun tmp => neg_trans tmp p1405 n3359)
  have n660 : ¬ m.q 687 = 1 := (fun tmp => c1418 m tmp n667)
  have n1149 : ¬ m.v 23 = m.v 111 := (fun tmp => neg_eq_left tmp n1145)
  have n1222 : ¬ m.v 21 = m.v 111 := (fun tmp => neg_eq_left tmp n1217)
  exact c107480 m n1545 n1903 n67 n1557 n1162 n207 n1927 n362 n1137 n1210 n2643 n2655 n1149 n1533 n1915 n1222 n660 n2667 n1235

theorem c116863 (m : Model) : ¬ m.q 174 < 1 → ¬ m.q 174 = 1 → False := by
  intro n345 n346
  have n193 : ¬ 1 < m.q 174 := (fun tmp => c116712 m tmp)
  exact c717 m n193 n345 n346

theorem c116865 (m : Model) : ¬ m.q 742 < 1 → ¬ m.q 742 = 1 → False := by
  intro n702 n703
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  exact c1489 m n410 n702 n703

theorem c116889 (m : Model) : ¬ m.outer 165 → m.v 29 = m.v 156 → False := by
  intro n1782 p1789
  have p1786 : m.v 166 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116820 m tmp)
  exact c4453 m p1789 n1782 p1786

theorem c116926 (m : Model) : ¬ m.outer 677 → m.v 13 = m.v 20 → False := by
  intro n2522 p2519
  have p2526 : m.v 166 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116759 m tmp)
  exact c6245 m p2519 n2522 p2526

theorem c116968 (m : Model) : ¬ m.v 12 = m.v 19 → ¬ m.v 20 = m.v 83 → ¬ m.v 28 = m.v 84 → ¬ m.v 28 = m.v 83 → ¬ m.v 12 = m.v 83 → False := by
  intro n2371 n1261 n1076 n1113 n1631
  have n548 : ¬ m.q 668 = 1 := (fun tmp => c116267 m tmp)
  exact c107475 m n1076 n2371 n1261 n548 n1631 n1113

theorem c116969 (m : Model) : ¬ m.v 21 = m.v 83 → ¬ m.v 29 = m.v 85 → ¬ m.v 29 = m.v 83 → ¬ m.v 13 = m.v 83 → False := by
  intro n1298 n1086 n1150 n1668
  have n562 : ¬ m.q 669 = 1 := (fun tmp => c116229 m tmp)
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => c116104 m tmp)
  exact c107476 m n562 n1298 n1086 n2408 n1668 n1150

theorem c116970 (m : Model) : ¬ m.v 14 = m.v 83 → ¬ m.v 14 = m.v 19 → ¬ m.v 22 = m.v 83 → ¬ m.v 30 = m.v 83 → ¬ m.v 30 = m.v 86 → False := by
  intro n1705 n2445 n1335 n1187 n1087
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  exact c101084 m n51 n113 n268 n576 n1062 n1074 n1087 n1163 n1175 n1187 n1311 n1323 n1335 n1681 n1693 n1705 n2421 n2433 n2445

theorem c116971 (m : Model) : ¬ m.v 13 = m.v 20 → ¬ m.v 21 = m.v 84 → ¬ m.v 13 = m.v 84 → ¬ m.v 37 = m.v 85 → ¬ m.v 37 = m.v 84 → False := by
  intro n2519 n1409 n1779 n1123 n1160
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c115692 m tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c115731 m tmp)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => c115710 m tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c115721 m tmp)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => c115696 m tmp)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => c115693 m tmp)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => c115724 m tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c115732 m tmp)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => c115697 m tmp)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => c115706 m tmp)
  exact c107478 m n1147 n1160 n1409 n145 n298 n1098 n1767 n1397 n1110 n1135 n1385 n2519 n1779 n1755 n604 n2495 n2507 n1123

theorem c116972 (m : Model) : ¬ m.v 38 = m.v 86 → ¬ m.v 14 = m.v 20 → ¬ m.v 22 = m.v 84 → ¬ m.v 14 = m.v 84 → ¬ m.v 38 = m.v 84 → False := by
  intro n1124 n2556 n1446 n1816 n1197
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c116489 m tmp)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => c116613 m tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c116375 m tmp)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => c116436 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c116484 m tmp)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => c116414 m tmp)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => c116507 m tmp)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => c116413 m tmp)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => c116493 m tmp)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => c116425 m tmp)
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => c116615 m tmp)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c116660 m tmp)
  exact c101087 m n51 n160 n314 n618 n1099 n1111 n1124 n1172 n1184 n1197 n1422 n1434 n1446 n1792 n1804 n1816 n2532 n2544 n2556

theorem c116973 (m : Model) : ¬ m.v 46 = m.v 85 → ¬ m.v 46 = m.v 86 → ¬ m.v 13 = m.v 174 → ¬ m.v 21 = m.v 110 → ¬ m.v 21 = m.v 86 → ¬ m.v 14 = m.v 21 → ¬ m.q 686 = 1 → ¬ m.v 22 = m.v 85 → ¬ m.q 174 = 1 → ¬ m.v 14 = m.v 174 → ¬ m.v 10 = m.v 174 → ¬ m.v 14 = m.v 85 → False := by
  intro n1198 n1161 n1173 n1185 n1508 n2630 n646 n1520 n346 n1136 n1496 n1890
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n2618 : ¬ m.v 13 = m.v 22 := (fun tmp => c116842 m tmp)
  have n1878 : ¬ m.v 13 = m.v 86 := (fun tmp => c116841 m tmp)
  have n1866 : ¬ m.v 10 = m.v 110 := (fun tmp => c116825 m tmp)
  have n192 : ¬ m.q 110 = 1 := (fun tmp => c116786 m tmp)
  have n1148 : ¬ m.v 22 = m.v 110 := (fun tmp => c116829 m tmp)
  have n2606 : ¬ m.v 10 = m.v 46 := (fun tmp => c116782 m tmp)
  exact c107479 m n1508 n1148 n51 n1890 n2630 n192 n1161 n346 n1136 n1173 n1185 n1496 n646 n1866 n1878 n1198 n2606 n2618 n1520

theorem c116975 (m : Model) : ¬ m.v 37 = m.v 93 → ¬ m.v 37 = m.v 92 → ¬ m.v 13 = m.v 92 → ¬ m.v 13 = m.v 28 → ¬ m.v 29 = m.v 92 → False := by
  intro n1271 n1308 n2001 n2741 n1419
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => c115723 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => c116199 m tmp)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => c116196 m tmp)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => c116197 m tmp)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => c116207 m tmp)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => c116210 m tmp)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => c116212 m tmp)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => c115729 m tmp)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => c115698 m tmp)
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => c115730 m tmp)
  exact c107481 m n1406 n1295 n2741 n688 n394 n1977 n145 n1246 n1283 n1394 n1258 n1271 n1419 n1989 n2001 n2717 n2729 n1308

theorem c116983 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.v 37 = m.v 157 → ¬ m.v 29 = m.v 156 → ¬ m.v 21 = m.v 156 → ¬ m.v 21 = m.v 28 → ¬ m.v 37 = m.v 156 → False := by
  intro n838 n1641 n1789 n2011 n3111 n1678
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n1665 : ¬ m.v 28 = m.v 165 := (fun tmp => c116244 m tmp)
  have n3087 : ¬ m.v 19 = m.v 37 := (fun tmp => c115699 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n1653 : ¬ m.v 20 = m.v 229 := (fun tmp => c116198 m tmp)
  have n1764 : ¬ m.v 19 = m.v 229 := (fun tmp => c116203 m tmp)
  have n1986 : ¬ m.v 19 = m.v 165 := (fun tmp => c115694 m tmp)
  have n3099 : ¬ m.v 20 = m.v 29 := (fun tmp => c115712 m tmp)
  have n1616 : ¬ m.v 21 = m.v 229 := (fun tmp => c116200 m tmp)
  have n1776 : ¬ m.v 28 = m.v 157 := (fun tmp => c116246 m tmp)
  have n1628 : ¬ m.v 29 = m.v 165 := (fun tmp => c116243 m tmp)
  have n1998 : ¬ m.v 20 = m.v 157 := (fun tmp => c115711 m tmp)
  exact c107489 m n1764 n1776 n298 n394 n2011 n3087 n1789 n1616 n1628 n1665 n1653 n3111 n1986 n3099 n838 n1678 n1641 n1998

theorem c116984 (m : Model) : ¬ m.q 1254 = 1 → ¬ m.v 38 = m.v 158 → ¬ m.v 22 = m.v 28 → ¬ m.v 38 = m.v 156 → ¬ m.v 30 = m.v 156 → ¬ m.v 22 = m.v 156 → False := by
  intro n852 n1642 n3148 n1715 n1826 n2048
  have n1813 : ¬ m.v 28 = m.v 158 := (fun tmp => c116755 m tmp)
  have n2035 : ¬ m.v 20 = m.v 158 := (fun tmp => c116499 m tmp)
  have n1629 : ¬ m.v 30 = m.v 166 := (fun tmp => c116746 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n1702 : ¬ m.v 28 = m.v 166 := (fun tmp => c116751 m tmp)
  have n1801 : ¬ m.v 19 = m.v 230 := (fun tmp => c116739 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n3136 : ¬ m.v 20 = m.v 30 := (fun tmp => c116501 m tmp)
  have n1617 : ¬ m.v 22 = m.v 230 := (fun tmp => c116735 m tmp)
  have n2023 : ¬ m.v 19 = m.v 166 := (fun tmp => c116415 m tmp)
  have n1690 : ¬ m.v 20 = m.v 230 := (fun tmp => c116736 m tmp)
  have n3124 : ¬ m.v 19 = m.v 38 := (fun tmp => c116427 m tmp)
  exact c101093 m n268 n314 n409 n852 n1617 n1629 n1642 n1690 n1702 n1715 n1801 n1813 n1826 n2023 n2035 n2048 n3124 n3136 n3148

theorem c116991 (m : Model) : ¬ m.v 29 = m.v 39 → ¬ m.v 28 = m.v 47 → ¬ m.q 231 = 1 → ¬ m.q 239 = 1 → ¬ m.v 28 = m.v 239 → ¬ m.v 29 = m.v 303 → ¬ m.v 31 = m.v 303 → ¬ m.v 29 = m.v 231 → ¬ m.v 39 = m.v 239 → ¬ m.v 31 = m.v 229 → ¬ m.v 31 = m.v 37 → ¬ m.v 37 = m.v 239 → ¬ m.v 37 = m.v 231 → ¬ m.v 28 = m.v 303 → ¬ m.v 47 = m.v 231 → False := by
  intro n3506 n3494 n424 n455 n2246 n2061 n1988 n2258 n2000 n2271 n3518 n2073 n2147 n2135 n2013
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c116476 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  exact c101095 m n394 n424 n455 n502 n1988 n2000 n2013 n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 n3518

theorem c116992 (m : Model) : ¬ m.v 30 = m.v 39 → ¬ m.v 30 = m.v 231 → ¬ m.v 38 = m.v 231 → ¬ m.q 247 = 1 → ¬ m.v 28 = m.v 55 → ¬ m.v 55 = m.v 231 → ¬ m.v 31 = m.v 38 → ¬ m.q 231 = 1 → ¬ m.v 39 = m.v 247 → ¬ m.v 38 = m.v 247 → ¬ m.v 28 = m.v 247 → ¬ m.v 31 = m.v 230 → ¬ m.v 30 = m.v 311 → ¬ m.v 31 = m.v 311 → ¬ m.v 28 = m.v 311 → False := by
  intro n3543 n2295 n2184 n471 n3531 n2050 n3555 n424 n2037 n2074 n2283 n2308 n2062 n2025 n2172
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  exact c107496 m n2197 n2050 n409 n3543 n471 n424 n3531 n2295 n2074 n2025 n2037 n2062 n2283 n2184 n2172 n2087 n2308 n3555

theorem c117217 (m : Model) : m.v 11 ≤ m.v 159 → m.v 159 ≤ m.v 230 → False := by
  intro p1201 p3413
  have n1425 : ¬ m.v 11 ≤ m.v 230 := (fun tmp => c116675 m tmp)
  exact neg_trans p1201 p3413 n1425

theorem c117270 (m : Model) : m.v 19 ≤ m.v 14 → m.v 12 ≤ m.v 19 → False := by
  intro p2447 p2372
  have n174 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c116380 m tmp)
  exact neg_trans p2372 p2447 n174

theorem c117322 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 13 → False := by
  intro p1632 p1670
  have n158 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c115683 m tmp)
  exact neg_trans p1632 p1670 n158

theorem c117441 (m : Model) : m.v 12 ≤ m.v 111 → ¬ m.v 13 ≤ m.v 111 → False := by
  intro p2237 n215
  have p157 : m.v 13 ≤ m.v 12 := Classical.byContradiction (fun tmp => c115718 m tmp)
  exact neg_trans p157 p2237 n215

theorem c117456 (m : Model) : m.v 19 ≤ m.v 14 → m.v 13 ≤ m.v 19 → False := by
  intro p2447 p2409
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  exact neg_trans p2409 p2447 n205

theorem c117457 (m : Model) : m.v 20 ≤ m.v 14 → m.v 13 ≤ m.v 20 → False := by
  intro p2558 p2520
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  exact neg_trans p2520 p2558 n205

theorem c117467 (m : Model) : m.v 28 ≤ m.v 22 → m.v 13 ≤ m.v 28 → False := by
  intro p3150 p2742
  have n2619 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c116814 m tmp)
  exact neg_trans p2742 p3150 n2619

theorem c117491 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 14 → False := by
  intro p1669 p1707
  have n205 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c116795 m tmp)
  exact neg_trans p1669 p1707 n205

theorem c117492 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 22 → False := by
  intro p1669 p1337
  have n2619 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c116814 m tmp)
  exact neg_trans p1669 p1337 n2619

theorem c117631 (m : Model) : m.v 12 ≤ m.v 83 → ¬ m.v 14 ≤ m.v 83 → False := by
  intro p1632 n1706
  have p173 : m.v 14 ≤ m.v 12 := Classical.byContradiction (fun tmp => c116447 m tmp)
  exact neg_trans p173 p1632 n1706

theorem c117687 (m : Model) : m.v 14 ≤ m.v 28 → m.v 28 ≤ m.v 22 → False := by
  intro p2779 p3150
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  exact neg_trans p2779 p3150 n61

theorem c117691 (m : Model) : m.v 14 ≤ m.v 29 → ¬ m.v 14 ≤ m.v 28 → False := by
  intro p2853 n2779
  have p406 : m.v 29 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116217 m tmp)
  exact neg_trans p2853 p406 n2779

theorem c118012 (m : Model) : m.v 19 ≤ m.v 14 → ¬ m.v 19 ≤ m.v 13 → False := by
  intro p2447 n2410
  have p204 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116809 m tmp)
  exact neg_trans p2447 p204 n2410

theorem c118310 (m : Model) : m.v 20 ≤ m.v 23 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p344 n376
  have p311 : m.v 21 ≤ m.v 20 := Classical.byContradiction (fun tmp => c115674 m tmp)
  exact neg_trans p311 p344 n376

theorem c118328 (m : Model) : m.v 21 ≤ m.v 30 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro p3211 n360
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116463 m tmp)
  exact neg_trans p3211 p276 n360

theorem c118333 (m : Model) : m.v 21 ≤ m.v 38 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro p3322 n360
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  exact neg_trans p3322 p323 n360

theorem c118345 (m : Model) : m.v 21 ≤ m.v 84 → ¬ m.v 21 ≤ m.v 83 → False := by
  intro p1410 n1299
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p1410 p559 n1299

theorem c118355 (m : Model) : m.v 21 ≤ m.v 110 → ¬ m.v 21 ≤ m.v 46 → False := by
  intro p1180 n358
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  exact neg_trans p1180 p194 n358

theorem c118468 (m : Model) : m.v 14 ≤ m.v 29 → ¬ m.v 22 ≤ m.v 29 → False := by
  intro p2853 n3223
  have p60 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116574 m tmp)
  exact neg_trans p60 p2853 n3223

theorem c118507 (m : Model) : ¬ m.v 22 ≤ m.v 23 → m.v 20 ≤ m.v 23 → False := by
  intro n392 p344
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact neg_trans p327 p344 n392

theorem c118600 (m : Model) : m.v 22 ≤ m.v 156 → m.v 156 ≤ m.v 165 → False := by
  intro p2042 p848
  have n2227 : ¬ m.v 22 ≤ m.v 165 := (fun tmp => c116416 m tmp)
  exact neg_trans p2042 p848 n2227

theorem c118613 (m : Model) : m.v 22 ≤ m.v 157 → m.v 157 ≤ m.v 165 → False := by
  intro p2116 p846
  have n2227 : ¬ m.v 22 ≤ m.v 165 := (fun tmp => c116416 m tmp)
  exact neg_trans p2116 p846 n2227

theorem c118710 (m : Model) : m.v 23 ≤ m.v 37 → ¬ m.v 23 ≤ m.v 20 → False := by
  intro p3371 n343
  have p309 : m.v 37 ≤ m.v 20 := Classical.byContradiction (fun tmp => c115672 m tmp)
  exact neg_trans p3371 p309 n343

theorem c118736 (m : Model) : m.v 23 ≤ m.v 39 → ¬ m.v 23 ≤ m.v 47 → False := by
  intro p340 n372
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p340 p511 n372

theorem c118783 (m : Model) : m.v 23 ≤ m.v 165 → ¬ m.v 23 ≤ m.v 20 → False := by
  intro p2264 n343
  have p305 : m.v 165 ≤ m.v 20 := Classical.byContradiction (fun tmp => c115666 m tmp)
  exact neg_trans p2264 p305 n343

theorem c118805 (m : Model) : m.v 23 ≤ m.v 166 → ¬ m.v 23 ≤ m.v 20 → False := by
  intro p2301 n343
  have p321 : m.v 166 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116360 m tmp)
  exact neg_trans p2301 p321 n343

theorem c118830 (m : Model) : m.v 21 ≤ m.v 30 → m.v 28 ≤ m.v 21 → False := by
  intro p3211 p3113
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c116659 m tmp)
  exact neg_trans p3113 p3211 n422

theorem c118832 (m : Model) : m.v 21 ≤ m.v 158 → m.v 28 ≤ m.v 21 → False := by
  intro p2103 p3113
  have n1807 : ¬ m.v 28 ≤ m.v 158 := (fun tmp => c116690 m tmp)
  exact neg_trans p3113 p2103 n1807

theorem c118834 (m : Model) : ¬ m.v 28 ≤ m.v 13 → m.v 28 ≤ m.v 22 → False := by
  intro n2743 p3150
  have p2620 : m.v 22 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116837 m tmp)
  exact neg_trans p3150 p2620 n2743

theorem c118836 (m : Model) : m.v 22 ≤ m.v 29 → m.v 28 ≤ m.v 22 → False := by
  intro p3223 p3150
  have n407 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c116176 m tmp)
  exact neg_trans p3150 p3223 n407

theorem c118837 (m : Model) : m.v 22 ≤ m.v 157 → m.v 28 ≤ m.v 22 → False := by
  intro p2116 p3150
  have n1770 : ¬ m.v 28 ≤ m.v 157 := (fun tmp => c116218 m tmp)
  exact neg_trans p3150 p2116 n1770

theorem c118858 (m : Model) : ¬ m.v 28 ≤ m.v 47 → m.v 28 ≤ m.v 39 → False := by
  intro n3495 p435
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p435 p511 n3495

theorem c118880 (m : Model) : m.v 83 ≤ m.v 29 → m.v 28 ≤ m.v 83 → False := by
  intro p1152 p1114
  have n407 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c116176 m tmp)
  exact neg_trans p1114 p1152 n407

theorem c118881 (m : Model) : m.v 83 ≤ m.v 30 → m.v 28 ≤ m.v 83 → False := by
  intro p1189 p1114
  have n422 : ¬ m.v 28 ≤ m.v 30 := (fun tmp => c116659 m tmp)
  exact neg_trans p1114 p1189 n422

theorem c118885 (m : Model) : ¬ m.v 28 ≤ m.v 83 → m.v 28 ≤ m.v 84 → False := by
  intro n1114 p1077
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p1077 p559 n1114

theorem c118910 (m : Model) : m.v 28 ≤ m.v 159 → m.v 159 ≤ m.v 230 → False := by
  intro p1844 p3413
  have n416 : ¬ m.v 28 ≤ m.v 230 := (fun tmp => c116656 m tmp)
  exact neg_trans p1844 p3413 n416

theorem c118924 (m : Model) : m.v 231 ≤ m.v 94 → m.v 28 ≤ m.v 231 → False := by
  intro p3031 p431
  have n1437 : ¬ m.v 28 ≤ m.v 94 := (fun tmp => c116691 m tmp)
  exact neg_trans p431 p3031 n1437

theorem c118957 (m : Model) : m.v 247 ≤ m.v 94 → m.v 28 ≤ m.v 247 → False := by
  intro p769 p2278
  have n1437 : ¬ m.v 28 ≤ m.v 94 := (fun tmp => c116691 m tmp)
  exact neg_trans p2278 p769 n1437

theorem c118969 (m : Model) : m.v 303 ≤ m.v 93 → m.v 28 ≤ m.v 303 → False := by
  intro p2797 p2130
  have n1400 : ¬ m.v 28 ≤ m.v 93 := (fun tmp => c116172 m tmp)
  exact neg_trans p2130 p2797 n1400

theorem c119037 (m : Model) : m.v 29 ≤ m.v 85 → m.v 85 ≤ m.v 37 → False := by
  intro p1080 p1118
  have n403 : ¬ m.v 29 ≤ m.v 37 := (fun tmp => c116174 m tmp)
  exact neg_trans p1080 p1118 n403

theorem c119096 (m : Model) : ¬ m.v 29 ≤ m.v 302 → m.v 29 ≤ m.v 238 → False := by
  intro n2019 p447
  have p984 : m.v 238 ≤ m.v 302 := Classical.byContradiction (fun tmp => c116643 m tmp)
  exact neg_trans p447 p984 n2019

theorem c119218 (m : Model) : m.v 22 ≤ m.v 157 → ¬ m.v 30 ≤ m.v 157 → False := by
  intro p2116 n1894
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116463 m tmp)
  exact neg_trans p276 p2116 n1894

theorem c119235 (m : Model) : ¬ m.v 30 ≤ m.v 39 → m.v 28 ≤ m.v 39 → False := by
  intro n3544 p435
  have p421 : m.v 30 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116689 m tmp)
  exact neg_trans p421 p435 n3544

theorem c119267 (m : Model) : m.v 30 ≤ m.v 86 → m.v 86 ≤ m.v 38 → False := by
  intro p1082 p1120
  have n418 : ¬ m.v 30 ≤ m.v 38 := (fun tmp => c116657 m tmp)
  exact neg_trans p1082 p1120 n418

theorem c119306 (m : Model) : ¬ m.v 30 ≤ m.v 92 → m.v 30 ≤ m.v 156 → False := by
  intro n1450 p1820
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  exact neg_trans p1820 p549 n1450

theorem c119311 (m : Model) : m.v 30 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p1820 p844
  have n2229 : ¬ m.v 30 ≤ m.v 229 := (fun tmp => c116680 m tmp)
  exact neg_trans p1820 p844 n2229

theorem c119315 (m : Model) : m.v 30 ≤ m.v 157 → ¬ m.v 30 ≤ m.v 92 → False := by
  intro p1894 n1450
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  exact neg_trans p1894 p2511 n1450

theorem c119320 (m : Model) : m.v 30 ≤ m.v 157 → m.v 157 ≤ m.v 229 → False := by
  intro p1894 p842
  have n2229 : ¬ m.v 30 ≤ m.v 229 := (fun tmp => c116680 m tmp)
  exact neg_trans p1894 p842 n2229

theorem c119399 (m : Model) : m.v 31 ≤ m.v 37 → ¬ m.v 31 ≤ m.v 29 → False := by
  intro p3519 n468
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  exact neg_trans p3519 p402 n468

theorem c119418 (m : Model) : m.v 31 ≤ m.v 38 → ¬ m.v 31 ≤ m.v 30 → False := by
  intro p3556 n484
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  exact neg_trans p3556 p417 n484

theorem c119491 (m : Model) : m.v 31 ≤ m.v 230 → ¬ m.v 31 ≤ m.v 30 → False := by
  intro p2303 n484
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  exact neg_trans p2303 p413 n484

theorem c119582 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 156 → False := by
  intro p2042 n1672
  have p3335 : m.v 37 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116417 m tmp)
  exact neg_trans p3335 p2042 n1672

theorem c119603 (m : Model) : m.v 29 ≤ m.v 85 → ¬ m.v 37 ≤ m.v 85 → False := by
  intro p1080 n1117
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  exact neg_trans p402 p1080 n1117

theorem c119607 (m : Model) : m.v 29 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 156 → False := by
  intro p1783 n1672
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  exact neg_trans p402 p1783 n1672

theorem c119612 (m : Model) : ¬ m.v 37 ≤ m.v 238 → m.v 29 ≤ m.v 238 → False := by
  intro n2031 p447
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  exact neg_trans p402 p447 n2031

theorem c119621 (m : Model) : m.v 30 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 156 → False := by
  intro p1820 n1672
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  exact neg_trans p3483 p1820 n1672

theorem c119622 (m : Model) : m.v 30 ≤ m.v 157 → ¬ m.v 37 ≤ m.v 157 → False := by
  intro p1894 n1635
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  exact neg_trans p3483 p1894 n1635

theorem c119636 (m : Model) : m.v 38 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 156 → False := by
  intro p1709 n1672
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact neg_trans p500 p1709 n1672

theorem c119649 (m : Model) : m.v 39 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 156 → False := by
  intro p1746 n1672
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116390 m tmp)
  exact neg_trans p515 p1746 n1672

theorem c119661 (m : Model) : m.v 46 ≤ m.v 157 → ¬ m.v 37 ≤ m.v 157 → False := by
  intro p1711 n1635
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116469 m tmp)
  exact neg_trans p498 p1711 n1635

theorem c119707 (m : Model) : m.v 37 ≤ m.v 156 → m.v 156 ≤ m.v 165 → False := by
  intro p1672 p848
  have n302 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c115652 m tmp)
  exact neg_trans p1672 p848 n302

theorem c119713 (m : Model) : m.v 37 ≤ m.v 157 → m.v 157 ≤ m.v 101 → False := by
  intro p1635 p2376
  have n148 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c115680 m tmp)
  exact neg_trans p1635 p2376 n148

theorem c119714 (m : Model) : m.v 37 ≤ m.v 157 → m.v 157 ≤ m.v 165 → False := by
  intro p1635 p846
  have n302 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c115652 m tmp)
  exact neg_trans p1635 p846 n302

theorem c119749 (m : Model) : m.v 303 ≤ m.v 156 → ¬ m.v 37 ≤ m.v 156 → False := by
  intro p3241 n1672
  have p509 : m.v 37 ≤ m.v 303 := Classical.byContradiction (fun tmp => c116553 m tmp)
  exact neg_trans p509 p3241 n1672

theorem c119840 (m : Model) : m.v 22 ≤ m.v 156 → ¬ m.v 38 ≤ m.v 156 → False := by
  intro p2042 n1709
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  exact neg_trans p323 p2042 n1709

theorem c119868 (m : Model) : m.v 30 ≤ m.v 86 → ¬ m.v 38 ≤ m.v 86 → False := by
  intro p1082 n1119
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  exact neg_trans p417 p1082 n1119

theorem c119869 (m : Model) : ¬ m.v 38 ≤ m.v 92 → m.v 30 ≤ m.v 92 → False := by
  intro n1339 p1450
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  exact neg_trans p417 p1450 n1339

theorem c119906 (m : Model) : m.v 38 ≤ m.v 92 → m.v 92 ≤ m.v 102 → False := by
  intro p1339 p714
  have n164 : ¬ m.v 38 ≤ m.v 102 := (fun tmp => c116376 m tmp)
  exact neg_trans p1339 p714 n164

theorem c119907 (m : Model) : m.v 92 ≤ m.v 166 → m.v 38 ≤ m.v 92 → False := by
  intro p2436 p1339
  have n318 : ¬ m.v 38 ≤ m.v 166 := (fun tmp => c116345 m tmp)
  exact neg_trans p1339 p2436 n318

theorem c119908 (m : Model) : m.v 38 ≤ m.v 92 → m.v 92 ≤ m.v 230 → False := by
  intro p1339 p710
  have n412 : ¬ m.v 38 ≤ m.v 230 := (fun tmp => c116654 m tmp)
  exact neg_trans p1339 p710 n412

theorem c119922 (m : Model) : ¬ m.v 38 ≤ m.v 92 → m.v 38 ≤ m.v 156 → False := by
  intro n1339 p1709
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  exact neg_trans p1709 p549 n1339

theorem c119927 (m : Model) : m.v 38 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p1709 p844
  have n2118 : ¬ m.v 38 ≤ m.v 229 := (fun tmp => c116404 m tmp)
  exact neg_trans p1709 p844 n2118

theorem c119964 (m : Model) : m.v 303 ≤ m.v 92 → ¬ m.v 38 ≤ m.v 92 → False := by
  intro p2871 n1339
  have p2329 : m.v 38 ≤ m.v 303 := Classical.byContradiction (fun tmp => c116638 m tmp)
  exact neg_trans p2329 p2871 n1339

theorem c119966 (m : Model) : m.v 303 ≤ m.v 156 → ¬ m.v 38 ≤ m.v 156 → False := by
  intro p3241 n1709
  have p2329 : m.v 38 ≤ m.v 303 := Classical.byContradiction (fun tmp => c116638 m tmp)
  exact neg_trans p2329 p3241 n1709

theorem c120026 (m : Model) : ¬ m.v 39 ≤ m.v 23 → m.v 47 ≤ m.v 23 → False := by
  intro n339 p371
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p511 p371 n339

theorem c120040 (m : Model) : m.v 47 ≤ m.v 231 → ¬ m.v 39 ≤ m.v 231 → False := by
  intro p2009 n427
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p511 p2009 n427

theorem c120065 (m : Model) : m.v 39 ≤ m.v 156 → ¬ m.v 39 ≤ m.v 92 → False := by
  intro p1746 n1376
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  exact neg_trans p1746 p549 n1376

theorem c120070 (m : Model) : m.v 39 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p1746 p844
  have n2155 : ¬ m.v 39 ≤ m.v 229 := (fun tmp => c116475 m tmp)
  exact neg_trans p1746 p844 n2155

theorem c120088 (m : Model) : m.v 231 ≤ m.v 102 → m.v 39 ≤ m.v 231 → False := by
  intro p2920 p427
  have n1600 : ¬ m.v 39 ≤ m.v 102 := (fun tmp => c116439 m tmp)
  exact neg_trans p427 p2920 n1600

theorem c120092 (m : Model) : m.v 239 ≤ m.v 101 → m.v 39 ≤ m.v 239 → False := by
  intro p2809 p1996
  have n1563 : ¬ m.v 39 ≤ m.v 101 := (fun tmp => c116472 m tmp)
  exact neg_trans p1996 p2809 n1563

theorem c120120 (m : Model) : m.v 10 ≤ m.v 174 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro p1497 n350
  have p2608 : m.v 46 ≤ m.v 10 := Classical.byContradiction (fun tmp => c116719 m tmp)
  exact neg_trans p2608 p1497 n350

theorem c120146 (m : Model) : m.v 13 ≤ m.v 174 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro p1168 n350
  have p202 : m.v 46 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116808 m tmp)
  exact neg_trans p202 p1168 n350

theorem c120162 (m : Model) : m.v 14 ≤ m.v 174 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro p1131 n350
  have p200 : m.v 46 ≤ m.v 14 := Classical.byContradiction (fun tmp => c116724 m tmp)
  exact neg_trans p200 p1131 n350

theorem c120174 (m : Model) : m.v 19 ≤ m.v 174 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro p2091 n350
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  exact neg_trans p3200 p2091 n350

theorem c120191 (m : Model) : ¬ m.v 46 ≤ m.v 21 → m.v 22 ≤ m.v 21 → False := by
  intro n357 p359
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  exact neg_trans p355 p359 n357

theorem c120248 (m : Model) : m.v 46 ≤ m.v 157 → m.v 157 ≤ m.v 229 → False := by
  intro p1711 p842
  have n2044 : ¬ m.v 46 ≤ m.v 229 := (fun tmp => c116550 m tmp)
  exact neg_trans p1711 p842 n2044

theorem c120273 (m : Model) : m.v 46 ≤ m.v 230 → m.v 230 ≤ m.v 102 → False := by
  intro p2007 p705
  have n1415 : ¬ m.v 46 ≤ m.v 102 := (fun tmp => c116804 m tmp)
  exact neg_trans p2007 p705 n1415

theorem c120404 (m : Model) : m.v 47 ≤ m.v 231 → m.v 231 ≤ m.v 39 → False := by
  intro p2009 p426
  have n510 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c116544 m tmp)
  exact neg_trans p2009 p426 n510

theorem c120539 (m : Model) : ¬ m.v 83 ≤ m.v 12 → m.v 83 ≤ m.v 13 → False := by
  intro n1633 p1670
  have p157 : m.v 13 ≤ m.v 12 := Classical.byContradiction (fun tmp => c115718 m tmp)
  exact neg_trans p1670 p157 n1633

theorem c120540 (m : Model) : m.v 13 ≤ m.v 84 → m.v 83 ≤ m.v 13 → False := by
  intro p1780 p1670
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  exact neg_trans p1670 p1780 n560

theorem c120558 (m : Model) : m.v 21 ≤ m.v 84 → m.v 83 ≤ m.v 21 → False := by
  intro p1410 p1300
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  exact neg_trans p1300 p1410 n560

theorem c120571 (m : Model) : m.v 23 ≤ m.v 84 → m.v 83 ≤ m.v 23 → False := by
  intro p1484 p1374
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  exact neg_trans p1374 p1484 n560

theorem c120582 (m : Model) : m.v 83 ≤ m.v 29 → ¬ m.v 83 ≤ m.v 28 → False := by
  intro p1152 n1115
  have p406 : m.v 29 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116217 m tmp)
  exact neg_trans p1152 p406 n1115

theorem c120586 (m : Model) : m.v 83 ≤ m.v 29 → m.v 29 ≤ m.v 156 → False := by
  intro p1152 p1783
  have n554 : ¬ m.v 83 ≤ m.v 156 := (fun tmp => c116270 m tmp)
  exact neg_trans p1152 p1783 n554

theorem c120587 (m : Model) : m.v 29 ≤ m.v 158 → m.v 83 ≤ m.v 29 → False := by
  intro p1881 p1152
  have n582 : ¬ m.v 83 ≤ m.v 158 := (fun tmp => c116709 m tmp)
  exact neg_trans p1152 p1881 n582

theorem c120589 (m : Model) : ¬ m.v 83 ≤ m.v 13 → m.v 83 ≤ m.v 30 → False := by
  intro n1670 p1189
  have p2842 : m.v 30 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116835 m tmp)
  exact neg_trans p1189 p2842 n1670

theorem c120593 (m : Model) : m.v 83 ≤ m.v 30 → ¬ m.v 83 ≤ m.v 28 → False := by
  intro p1189 n1115
  have p421 : m.v 30 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116689 m tmp)
  exact neg_trans p1189 p421 n1115

theorem c120724 (m : Model) : m.v 83 ≤ m.v 230 → m.v 230 ≤ m.v 102 → False := by
  intro p2535 p705
  have n3127 : ¬ m.v 83 ≤ m.v 102 := (fun tmp => c116703 m tmp)
  exact neg_trans p2535 p705 n3127

theorem c120782 (m : Model) : m.v 21 ≤ m.v 86 → m.v 84 ≤ m.v 21 → False := by
  intro p1509 p1411
  have n630 : ¬ m.v 84 ≤ m.v 86 := (fun tmp => c116666 m tmp)
  exact neg_trans p1411 p1509 n630

theorem c120783 (m : Model) : m.v 21 ≤ m.v 156 → m.v 84 ≤ m.v 21 → False := by
  intro p2005 p1411
  have n552 : ¬ m.v 84 ≤ m.v 156 := (fun tmp => c116269 m tmp)
  exact neg_trans p1411 p2005 n552

theorem c120784 (m : Model) : m.v 21 ≤ m.v 158 → m.v 84 ≤ m.v 21 → False := by
  intro p2103 p1411
  have n2769 : ¬ m.v 84 ≤ m.v 158 := (fun tmp => c116772 m tmp)
  exact neg_trans p1411 p2103 n2769

theorem c120802 (m : Model) : ¬ m.v 84 ≤ m.v 28 → m.v 84 ≤ m.v 37 → False := by
  intro n1078 p1155
  have p404 : m.v 37 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116215 m tmp)
  exact neg_trans p1155 p404 n1078

theorem c120803 (m : Model) : m.v 84 ≤ m.v 37 → ¬ m.v 84 ≤ m.v 38 → False := by
  intro p1155 n1192
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact neg_trans p1155 p500 n1192

theorem c120817 (m : Model) : m.v 84 ≤ m.v 38 → ¬ m.v 84 ≤ m.v 28 → False := by
  intro p1192 n1078
  have p419 : m.v 38 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116686 m tmp)
  exact neg_trans p1192 p419 n1078

theorem c120819 (m : Model) : m.v 84 ≤ m.v 38 → m.v 38 ≤ m.v 92 → False := by
  intro p1192 p1339
  have n556 : ¬ m.v 84 ≤ m.v 92 := (fun tmp => c116271 m tmp)
  exact neg_trans p1192 p1339 n556

theorem c120827 (m : Model) : ¬ m.v 84 ≤ m.v 13 → m.v 83 ≤ m.v 13 → False := by
  intro n1781 p1670
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p559 p1670 n1781

theorem c120831 (m : Model) : ¬ m.v 84 ≤ m.v 22 → m.v 83 ≤ m.v 22 → False := by
  intro n1448 p1337
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p559 p1337 n1448

theorem c120833 (m : Model) : m.v 83 ≤ m.v 28 → ¬ m.v 84 ≤ m.v 28 → False := by
  intro p1115 n1078
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p559 p1115 n1078

theorem c120845 (m : Model) : ¬ m.v 84 ≤ m.v 230 → m.v 83 ≤ m.v 230 → False := by
  intro n2424 p2535
  have p559 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116290 m tmp)
  exact neg_trans p559 p2535 n2424

theorem c120945 (m : Model) : m.v 84 ≤ m.v 230 → ¬ m.v 84 ≤ m.v 28 → False := by
  intro p2424 n1078
  have p415 : m.v 230 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116681 m tmp)
  exact neg_trans p2424 p415 n1078

theorem c120946 (m : Model) : m.v 84 ≤ m.v 230 → ¬ m.v 84 ≤ m.v 38 → False := by
  intro p2424 n1192
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116670 m tmp)
  exact neg_trans p2424 p411 n1192

theorem c121020 (m : Model) : ¬ m.v 85 ≤ m.v 29 → m.v 85 ≤ m.v 37 → False := by
  intro n1081 p1118
  have p402 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c116213 m tmp)
  exact neg_trans p1118 p402 n1081

theorem c121037 (m : Model) : m.v 83 ≤ m.v 29 → ¬ m.v 85 ≤ m.v 29 → False := by
  intro p1152 n1081
  have p573 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116265 m tmp)
  exact neg_trans p573 p1152 n1081

theorem c121055 (m : Model) : m.v 84 ≤ m.v 37 → ¬ m.v 85 ≤ m.v 37 → False := by
  intro p1155 n1118
  have p615 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116228 m tmp)
  exact neg_trans p615 p1155 n1118

theorem c121265 (m : Model) : ¬ m.v 86 ≤ m.v 46 → m.v 22 ≤ m.v 46 → False := by
  intro n1157 p356
  have p54 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116567 m tmp)
  exact neg_trans p54 p356 n1157

theorem c121285 (m : Model) : ¬ m.v 86 ≤ m.v 30 → m.v 86 ≤ m.v 38 → False := by
  intro n1083 p1120
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  exact neg_trans p1120 p417 n1083

theorem c121287 (m : Model) : m.v 38 ≤ m.v 158 → m.v 86 ≤ m.v 38 → False := by
  intro p1637 p1120
  have n580 : ¬ m.v 86 ≤ m.v 158 := (fun tmp => c116708 m tmp)
  exact neg_trans p1120 p1637 n580

theorem c121295 (m : Model) : m.v 83 ≤ m.v 30 → ¬ m.v 86 ≤ m.v 30 → False := by
  intro p1189 n1083
  have p587 : m.v 86 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116771 m tmp)
  exact neg_trans p587 p1189 n1083

theorem c121313 (m : Model) : m.v 84 ≤ m.v 38 → ¬ m.v 86 ≤ m.v 38 → False := by
  intro p1192 n1120
  have p629 : m.v 86 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116704 m tmp)
  exact neg_trans p629 p1192 n1120

theorem c121352 (m : Model) : ¬ m.v 86 ≤ m.v 46 → m.v 86 ≤ m.v 110 → False := by
  intro n1157 p654
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  exact neg_trans p654 p194 n1157

theorem c121365 (m : Model) : m.v 86 ≤ m.v 156 → m.v 156 ≤ m.v 165 → False := by
  intro p2782 p848
  have n2967 : ¬ m.v 86 ≤ m.v 165 := (fun tmp => c116697 m tmp)
  exact neg_trans p2782 p848 n2967

theorem c121561 (m : Model) : m.v 29 ≤ m.v 156 → m.v 92 ≤ m.v 29 → False := by
  intro p1783 p1414
  have n550 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c116268 m tmp)
  exact neg_trans p1414 p1783 n550

theorem c121579 (m : Model) : m.v 37 ≤ m.v 157 → m.v 92 ≤ m.v 37 → False := by
  intro p1635 p1303
  have n2510 : ¬ m.v 92 ≤ m.v 157 := (fun tmp => c116258 m tmp)
  exact neg_trans p1303 p1635 n2510

theorem c121603 (m : Model) : m.v 83 ≤ m.v 230 → ¬ m.v 92 ≤ m.v 230 → False := by
  intro p2535 n710
  have p557 : m.v 92 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116289 m tmp)
  exact neg_trans p557 p2535 n710

theorem c121645 (m : Model) : m.v 94 ≤ m.v 157 → m.v 92 ≤ m.v 94 → False := by
  intro p2634 p716
  have n2510 : ¬ m.v 92 ≤ m.v 157 := (fun tmp => c116258 m tmp)
  exact neg_trans p716 p2634 n2510

theorem c121658 (m : Model) : m.v 102 ≤ m.v 93 → m.v 92 ≤ m.v 102 → False := by
  intro p3473 p714
  have n701 : ¬ m.v 92 ≤ m.v 93 := (fun tmp => c116149 m tmp)
  exact neg_trans p714 p3473 n701

theorem c121676 (m : Model) : m.v 92 ≤ m.v 158 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro p2547 n716
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  exact neg_trans p2547 p577 n716

theorem c121708 (m : Model) : m.v 230 ≤ m.v 93 → m.v 92 ≤ m.v 230 → False := by
  intro p2957 p710
  have n701 : ¬ m.v 92 ≤ m.v 93 := (fun tmp => c116149 m tmp)
  exact neg_trans p710 p2957 n701

theorem c121710 (m : Model) : m.v 92 ≤ m.v 230 → m.v 230 ≤ m.v 156 → False := by
  intro p710 p857
  have n550 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c116268 m tmp)
  exact neg_trans p710 p857 n550

theorem c121715 (m : Model) : m.v 231 ≤ m.v 93 → m.v 92 ≤ m.v 231 → False := by
  intro p2994 p725
  have n701 : ¬ m.v 92 ≤ m.v 93 := (fun tmp => c116149 m tmp)
  exact neg_trans p725 p2994 n701

theorem c121728 (m : Model) : m.v 239 ≤ m.v 156 → m.v 92 ≤ m.v 239 → False := by
  intro p3352 p2981
  have n550 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c116268 m tmp)
  exact neg_trans p2981 p3352 n550

theorem c121732 (m : Model) : m.v 247 ≤ m.v 156 → m.v 92 ≤ m.v 247 → False := by
  intro p3389 p3018
  have n550 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c116268 m tmp)
  exact neg_trans p3018 p3389 n550

theorem c121766 (m : Model) : ¬ m.v 93 ≤ m.v 303 → m.v 28 ≤ m.v 303 → False := by
  intro n2796 p2130
  have p1401 : m.v 93 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116211 m tmp)
  exact neg_trans p1401 p2130 n2796

theorem c121775 (m : Model) : m.v 37 ≤ m.v 157 → m.v 93 ≤ m.v 37 → False := by
  intro p1635 p1266
  have n564 : ¬ m.v 93 ≤ m.v 157 := (fun tmp => c116230 m tmp)
  exact neg_trans p1266 p1635 n564

theorem c121829 (m : Model) : m.v 85 ≤ m.v 156 → ¬ m.v 93 ≤ m.v 156 → False := by
  intro p2745 n2523
  have p569 : m.v 93 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116261 m tmp)
  exact neg_trans p569 p2745 n2523

theorem c121851 (m : Model) : ¬ m.v 93 ≤ m.v 94 → m.v 92 ≤ m.v 94 → False := by
  intro n746 p716
  have p700 : m.v 93 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116171 m tmp)
  exact neg_trans p700 p716 n746

theorem c121860 (m : Model) : ¬ m.v 93 ≤ m.v 230 → m.v 92 ≤ m.v 230 → False := by
  intro n2956 p710
  have p700 : m.v 93 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116171 m tmp)
  exact neg_trans p700 p710 n2956

theorem c122160 (m : Model) : m.v 94 ≤ m.v 166 → ¬ m.v 94 ≤ m.v 102 → False := by
  intro p2364 n712
  have p619 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => c116692 m tmp)
  exact neg_trans p2364 p619 n712

theorem c122181 (m : Model) : m.v 94 ≤ m.v 229 → ¬ m.v 94 ≤ m.v 230 → False := by
  intro p2969 n708
  have p994 : m.v 229 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116647 m tmp)
  exact neg_trans p2969 p994 n708

theorem c122188 (m : Model) : ¬ m.v 94 ≤ m.v 302 → m.v 94 ≤ m.v 230 → False := by
  intro n2722 p708
  have p986 : m.v 230 ≤ m.v 302 := Classical.byContradiction (fun tmp => c116644 m tmp)
  exact neg_trans p708 p986 n2722

theorem c122189 (m : Model) : m.v 94 ≤ m.v 231 → m.v 231 ≤ m.v 158 → False := by
  intro p3030 p3401
  have n578 : ¬ m.v 94 ≤ m.v 158 := (fun tmp => c116707 m tmp)
  exact neg_trans p3030 p3401 n578

theorem c122309 (m : Model) : m.v 95 ≤ m.v 229 → ¬ m.v 95 ≤ m.v 92 → False := by
  intro p3006 n730
  have p694 : m.v 229 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116165 m tmp)
  exact neg_trans p3006 p694 n730

theorem c122412 (m : Model) : ¬ m.v 101 ≤ m.v 239 → m.v 39 ≤ m.v 239 → False := by
  intro n2808 p1996
  have p1564 : m.v 101 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116473 m tmp)
  exact neg_trans p1564 p1996 n2808

theorem c122674 (m : Model) : m.v 86 ≤ m.v 230 → ¬ m.v 102 ≤ m.v 230 → False := by
  intro p2352 n706
  have p625 : m.v 102 ≤ m.v 86 := Classical.byContradiction (fun tmp => c116700 m tmp)
  exact neg_trans p625 p2352 n706

theorem c122706 (m : Model) : m.v 102 ≤ m.v 156 → m.v 156 ≤ m.v 229 → False := by
  intro p2449 p844
  have n2858 : ¬ m.v 102 ≤ m.v 229 := (fun tmp => c116595 m tmp)
  exact neg_trans p2449 p844 n2858

theorem c122715 (m : Model) : m.v 102 ≤ m.v 230 → m.v 230 ≤ m.v 101 → False := by
  intro p706 p2846
  have n790 : ¬ m.v 102 ≤ m.v 101 := (fun tmp => c116540 m tmp)
  exact neg_trans p706 p2846 n790

theorem c122718 (m : Model) : ¬ m.v 102 ≤ m.v 238 → m.v 102 ≤ m.v 230 → False := by
  intro n2734 p706
  have p990 : m.v 230 ≤ m.v 238 := Classical.byContradiction (fun tmp => c116645 m tmp)
  exact neg_trans p706 p990 n2734

theorem c122719 (m : Model) : m.v 102 ≤ m.v 231 → m.v 231 ≤ m.v 101 → False := by
  intro p2919 p2883
  have n790 : ¬ m.v 102 ≤ m.v 101 := (fun tmp => c116540 m tmp)
  exact neg_trans p2919 p2883 n790

theorem c122720 (m : Model) : m.v 102 ≤ m.v 231 → m.v 231 ≤ m.v 165 → False := by
  intro p2919 p3253
  have n2636 : ¬ m.v 102 ≤ m.v 165 := (fun tmp => c116596 m tmp)
  exact neg_trans p2919 p3253 n2636

theorem c122721 (m : Model) : m.v 102 ≤ m.v 231 → m.v 231 ≤ m.v 166 → False := by
  intro p2919 p3290
  have n620 : ¬ m.v 102 ≤ m.v 166 := (fun tmp => c116661 m tmp)
  exact neg_trans p2919 p3290 n620

theorem c122764 (m : Model) : ¬ m.v 103 ≤ m.v 47 → m.v 103 ≤ m.v 39 → False := by
  intro n1418 p179
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p179 p511 n1418

theorem c122909 (m : Model) : m.v 46 ≤ m.v 85 → ¬ m.v 110 ≤ m.v 85 → False := by
  intro p1193 n655
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  exact neg_trans p194 p1193 n655

theorem c122910 (m : Model) : m.v 46 ≤ m.v 86 → ¬ m.v 110 ≤ m.v 86 → False := by
  intro p1156 n653
  have p194 : m.v 110 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116796 m tmp)
  exact neg_trans p194 p1156 n653

theorem c123211 (m : Model) : ¬ m.v 156 ≤ m.v 38 → m.v 156 ≤ m.v 37 → False := by
  intro n1710 p1673
  have p500 : m.v 37 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116355 m tmp)
  exact neg_trans p1673 p500 n1710

theorem c123215 (m : Model) : ¬ m.v 156 ≤ m.v 22 → m.v 156 ≤ m.v 38 → False := by
  intro n2043 p1710
  have p323 : m.v 38 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116364 m tmp)
  exact neg_trans p1710 p323 n2043

theorem c123262 (m : Model) : m.v 92 ≤ m.v 38 → ¬ m.v 156 ≤ m.v 38 → False := by
  intro p1340 n1710
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  exact neg_trans p549 p1340 n1710

theorem c123310 (m : Model) : ¬ m.v 156 ≤ m.v 22 → m.v 156 ≤ m.v 165 → False := by
  intro n2043 p848
  have p2228 : m.v 165 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116418 m tmp)
  exact neg_trans p848 p2228 n2043

theorem c123337 (m : Model) : ¬ m.v 156 ≤ m.v 37 → m.v 156 ≤ m.v 229 → False := by
  intro n1673 p844
  have p396 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => c116188 m tmp)
  exact neg_trans p844 p396 n1673

theorem c123384 (m : Model) : ¬ m.v 157 ≤ m.v 46 → m.v 157 ≤ m.v 37 → False := by
  intro n1712 p1636
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116469 m tmp)
  exact neg_trans p1636 p498 n1712

theorem c123453 (m : Model) : ¬ m.v 157 ≤ m.v 94 → m.v 92 ≤ m.v 94 → False := by
  intro n2635 p716
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  exact neg_trans p2511 p716 n2635

theorem c123495 (m : Model) : m.v 157 ≤ m.v 101 → ¬ m.v 157 ≤ m.v 37 → False := by
  intro p2376 n1636
  have p147 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => c115713 m tmp)
  exact neg_trans p2376 p147 n1636

theorem c123496 (m : Model) : ¬ m.v 157 ≤ m.v 46 → m.v 157 ≤ m.v 101 → False := by
  intro n1712 p2376
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116468 m tmp)
  exact neg_trans p2376 p1453 n1712

theorem c123499 (m : Model) : ¬ m.v 157 ≤ m.v 110 → m.v 157 ≤ m.v 101 → False := by
  intro n2452 p2376
  have p789 : m.v 101 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116591 m tmp)
  exact neg_trans p2376 p789 n2452

theorem c123529 (m : Model) : ¬ m.v 157 ≤ m.v 37 → m.v 157 ≤ m.v 229 → False := by
  intro n1636 p842
  have p396 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => c116188 m tmp)
  exact neg_trans p842 p396 n1636

theorem c123533 (m : Model) : ¬ m.v 157 ≤ m.v 110 → m.v 157 ≤ m.v 229 → False := by
  intro n2452 p842
  have p2785 : m.v 229 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116630 m tmp)
  exact neg_trans p842 p2785 n2452

theorem c123599 (m : Model) : ¬ m.v 158 ≤ m.v 46 → m.v 22 ≤ m.v 46 → False := by
  intro n1675 p356
  have p272 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116459 m tmp)
  exact neg_trans p272 p356 n1675

theorem c123670 (m : Model) : ¬ m.v 158 ≤ m.v 38 → m.v 86 ≤ m.v 38 → False := by
  intro n1638 p1120
  have p579 : m.v 158 ≤ m.v 86 := Classical.byContradiction (fun tmp => c116775 m tmp)
  exact neg_trans p579 p1120 n1638

theorem c123692 (m : Model) : ¬ m.v 158 ≤ m.v 38 → m.v 94 ≤ m.v 38 → False := by
  intro n1638 p1268
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  exact neg_trans p577 p1268 n1638

theorem c123697 (m : Model) : ¬ m.v 158 ≤ m.v 92 → m.v 94 ≤ m.v 92 → False := by
  intro n2548 p715
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  exact neg_trans p577 p715 n2548

theorem c123699 (m : Model) : ¬ m.v 158 ≤ m.v 95 → m.v 94 ≤ m.v 95 → False := by
  intro n2709 p776
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  exact neg_trans p577 p776 n2709

theorem c123708 (m : Model) : ¬ m.v 158 ≤ m.v 230 → m.v 94 ≤ m.v 230 → False := by
  intro n856 p708
  have p577 : m.v 158 ≤ m.v 94 := Classical.byContradiction (fun tmp => c116774 m tmp)
  exact neg_trans p577 p708 n856

theorem c123737 (m : Model) : ¬ m.v 158 ≤ m.v 38 → m.v 158 ≤ m.v 166 → False := by
  intro n1638 p860
  have p317 : m.v 166 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116356 m tmp)
  exact neg_trans p860 p317 n1638

theorem c123776 (m : Model) : ¬ m.v 159 ≤ m.v 47 → m.v 159 ≤ m.v 39 → False := by
  intro n1677 p1640
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p1640 p511 n1677

theorem c123867 (m : Model) : ¬ m.v 159 ≤ m.v 19 → m.v 159 ≤ m.v 230 → False := by
  intro n289 p3413
  have p1796 : m.v 230 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116731 m tmp)
  exact neg_trans p3413 p1796 n289

theorem c123868 (m : Model) : ¬ m.v 159 ≤ m.v 20 → m.v 159 ≤ m.v 230 → False := by
  intro n2067 p3413
  have p1685 : m.v 230 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116728 m tmp)
  exact neg_trans p3413 p1685 n2067

theorem c123870 (m : Model) : m.v 159 ≤ m.v 230 → ¬ m.v 159 ≤ m.v 28 → False := by
  intro p3413 n1845
  have p415 : m.v 230 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116681 m tmp)
  exact neg_trans p3413 p415 n1845

theorem c124120 (m : Model) : m.v 46 ≤ m.v 158 → ¬ m.v 166 ≤ m.v 158 → False := by
  intro p1674 n859
  have p1786 : m.v 166 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116820 m tmp)
  exact neg_trans p1786 p1674 n859

theorem c124167 (m : Model) : ¬ m.v 166 ≤ m.v 230 → m.v 102 ≤ m.v 230 → False := by
  intro n854 p706
  have p619 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => c116692 m tmp)
  exact neg_trans p619 p706 n854

theorem c124230 (m : Model) : m.v 230 ≤ m.v 165 → m.v 166 ≤ m.v 230 → False := by
  intro p3216 p854
  have n934 : ¬ m.v 166 ≤ m.v 165 := (fun tmp => c116585 m tmp)
  exact neg_trans p854 p3216 n934

theorem c124231 (m : Model) : ¬ m.v 166 ≤ m.v 238 → m.v 166 ≤ m.v 230 → False := by
  intro n3104 p854
  have p990 : m.v 230 ≤ m.v 238 := Classical.byContradiction (fun tmp => c116645 m tmp)
  exact neg_trans p854 p990 n3104

theorem c124257 (m : Model) : m.v 167 ≤ m.v 37 → ¬ m.v 167 ≤ m.v 39 → False := by
  intro p1921 n333
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => c116390 m tmp)
  exact neg_trans p1921 p515 n333

theorem c124567 (m : Model) : m.v 175 ≤ m.v 37 → ¬ m.v 175 ≤ m.v 47 → False := by
  intro p1847 n365
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  exact neg_trans p1847 p513 n365

theorem c124880 (m : Model) : ¬ m.v 229 ≤ m.v 174 → m.v 229 ≤ m.v 165 → False := by
  intro n3155 p839
  have p933 : m.v 165 ≤ m.v 174 := Classical.byContradiction (fun tmp => c116627 m tmp)
  exact neg_trans p839 p933 n3155

theorem c124949 (m : Model) : m.v 22 ≤ m.v 84 → ¬ m.v 230 ≤ m.v 84 → False := by
  intro p1447 n2425
  have p1613 : m.v 230 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116727 m tmp)
  exact neg_trans p1613 p1447 n2425

theorem c124969 (m : Model) : m.v 30 ≤ m.v 86 → ¬ m.v 230 ≤ m.v 86 → False := by
  intro p1082 n2353
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  exact neg_trans p413 p1082 n2353

theorem c124995 (m : Model) : m.v 38 ≤ m.v 158 → ¬ m.v 230 ≤ m.v 158 → False := by
  intro p1637 n855
  have p411 : m.v 230 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116670 m tmp)
  exact neg_trans p411 p1637 n855

theorem c125047 (m : Model) : ¬ m.v 230 ≤ m.v 83 → m.v 230 ≤ m.v 102 → False := by
  intro n2536 p705
  have p3128 : m.v 102 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116769 m tmp)
  exact neg_trans p705 p3128 n2536

theorem c125049 (m : Model) : ¬ m.v 230 ≤ m.v 86 → m.v 230 ≤ m.v 102 → False := by
  intro n2353 p705
  have p625 : m.v 102 ≤ m.v 86 := Classical.byContradiction (fun tmp => c116700 m tmp)
  exact neg_trans p705 p625 n2353

theorem c125157 (m : Model) : ¬ m.v 231 ≤ m.v 47 → m.v 231 ≤ m.v 39 → False := by
  intro n2010 p426
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p426 p511 n2010

theorem c125206 (m : Model) : m.v 231 ≤ m.v 157 → ¬ m.v 231 ≤ m.v 92 → False := by
  intro p3364 n724
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  exact neg_trans p3364 p2511 n724

theorem c125231 (m : Model) : m.v 231 ≤ m.v 165 → ¬ m.v 231 ≤ m.v 103 → False := by
  intro p3253 n720
  have p2674 : m.v 165 ≤ m.v 103 := Classical.byContradiction (fun tmp => c116248 m tmp)
  exact neg_trans p3253 p2674 n720

theorem c125246 (m : Model) : m.v 231 ≤ m.v 166 → ¬ m.v 231 ≤ m.v 103 → False := by
  intro p3290 n720
  have p2711 : m.v 166 ≤ m.v 103 := Classical.byContradiction (fun tmp => c116758 m tmp)
  exact neg_trans p3290 p2711 n720

theorem c125372 (m : Model) : m.v 238 ≤ m.v 157 → m.v 157 ≤ m.v 229 → False := by
  intro p885 p842
  have n991 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c116621 m tmp)
  exact neg_trans p885 p842 n991

theorem c125469 (m : Model) : m.v 239 ≤ m.v 37 → ¬ m.v 239 ≤ m.v 47 → False := by
  intro p2069 n458
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  exact neg_trans p2069 p513 n458

theorem c125471 (m : Model) : m.v 239 ≤ m.v 39 → ¬ m.v 239 ≤ m.v 47 → False := by
  intro p1997 n458
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  exact neg_trans p1997 p511 n458

theorem c125495 (m : Model) : m.v 239 ≤ m.v 101 → ¬ m.v 239 ≤ m.v 47 → False := by
  intro p2809 n458
  have p1490 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116547 m tmp)
  exact neg_trans p2809 p1490 n458

theorem c125537 (m : Model) : m.v 239 ≤ m.v 165 → ¬ m.v 239 ≤ m.v 111 → False := by
  intro p3179 n750
  have p2600 : m.v 165 ≤ m.v 111 := Classical.byContradiction (fun tmp => c116247 m tmp)
  exact neg_trans p3179 p2600 n750

theorem c125865 (m : Model) : m.v 303 ≤ m.v 93 → ¬ m.v 303 ≤ m.v 92 → False := by
  intro p2797 n2871
  have p700 : m.v 93 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116171 m tmp)
  exact neg_trans p2797 p700 n2871

theorem c125882 (m : Model) : m.v 303 ≤ m.v 157 → ¬ m.v 303 ≤ m.v 92 → False := by
  intro p3167 n2871
  have p2511 : m.v 157 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116279 m tmp)
  exact neg_trans p3167 p2511 n2871

theorem c125884 (m : Model) : m.v 303 ≤ m.v 159 → m.v 159 ≤ m.v 39 → False := by
  intro p3095 p1640
  have n506 : ¬ m.v 303 ≤ m.v 39 := (fun tmp => c116542 m tmp)
  exact neg_trans p3095 p1640 n506

theorem c125896 (m : Model) : m.v 311 ≤ m.v 22 → ¬ m.v 311 ≤ m.v 20 → False := by
  intro p1837 n1946
  have p327 : m.v 22 ≤ m.v 20 := Classical.byContradiction (fun tmp => c116370 m tmp)
  exact neg_trans p1837 p327 n1946

theorem c125921 (m : Model) : m.v 311 ≤ m.v 156 → ¬ m.v 311 ≤ m.v 92 → False := by
  intro p3278 n2908
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  exact neg_trans p3278 p549 n2908

theorem c125958 (m : Model) : m.v 29 = m.v 156 → ¬ m.v 37 = m.v 84 → ¬ m.v 37 = m.v 85 → False := by
  intro p1789 n1160 n1123
  have p1786 : m.v 166 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116820 m tmp)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => c115706 m tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c115721 m tmp)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => c115710 m tmp)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => c115697 m tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c115731 m tmp)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => c115724 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c115692 m tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c115732 m tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => c115696 m tmp)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => c115693 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  exact c115506 m p1786 p1789 n1160 n1123 n2507 n1110 n1397 n2495 n1767 n1147 n145 n1098 n1755 n298 n1135 n1385 n604

theorem c125964 (m : Model) : m.v 14 ≤ m.v 84 → ¬ m.v 14 = m.v 19 → ¬ m.v 30 = m.v 86 → ¬ m.v 30 = m.v 83 → False := by
  intro p1817 n2445 n1087 n1187
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  exact c106912 m p1817 n2445 n1087 n1187 n1074 n1062 n61 n560 n1323 n51 n2433 n1693 n1175 n113 n1681 n576 n2421 n268 n1163 n1311

theorem c125966 (m : Model) : ¬ m.v 37 = m.v 93 → ¬ m.v 37 = m.v 92 → ¬ m.v 37 = m.v 84 → ¬ m.v 13 = m.v 84 → ¬ m.v 13 ≤ m.v 20 → ¬ m.v 13 = m.v 92 → ¬ m.v 37 = m.v 85 → False := by
  intro n1271 n1308 n1160 n1779 n2520 n2001 n1123
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c115721 m tmp)
  have n2729 : ¬ m.v 12 = m.v 29 := (fun tmp => c115730 m tmp)
  have n2717 : ¬ m.v 11 = m.v 37 := (fun tmp => c115698 m tmp)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => c115697 m tmp)
  have n1258 : ¬ m.v 29 = m.v 101 := (fun tmp => c116207 m tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c115731 m tmp)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => c115706 m tmp)
  have n1989 : ¬ m.v 12 = m.v 93 := (fun tmp => c115729 m tmp)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => c115710 m tmp)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => c115724 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c115692 m tmp)
  have n1246 : ¬ m.v 13 = m.v 229 := (fun tmp => c116199 m tmp)
  have n1977 : ¬ m.v 11 = m.v 101 := (fun tmp => c115723 m tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c115732 m tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => c115696 m tmp)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => c115693 m tmp)
  have n1283 : ¬ m.v 12 = m.v 229 := (fun tmp => c116196 m tmp)
  have n1394 : ¬ m.v 11 = m.v 229 := (fun tmp => c116197 m tmp)
  have n1295 : ¬ m.v 28 = m.v 101 := (fun tmp => c116210 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n1406 : ¬ m.v 28 = m.v 93 := (fun tmp => c116212 m tmp)
  exact c115511 m n1406 n1295 n2001 n1308 n688 n1271 n2520 n1779 n1123 n1110 n2729 n2717 n2495 n1258 n1767 n2507 n1989 n1397 n1147 n145 n1098 n1246 n1977 n1755 n298 n1135 n1385 n1283 n1394 n604 n394 n1160

theorem c125967 (m : Model) : ¬ m.v 38 = m.v 86 → ¬ m.v 20 ≤ m.v 14 → ¬ m.v 30 = m.v 83 → ¬ m.v 38 = m.v 84 → ¬ m.v 22 = m.v 84 → ¬ m.v 30 = m.v 86 → False := by
  intro n1124 n2558 n1187 n1197 n1446 n1087
  have n560 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c116273 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n61 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c116523 m tmp)
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c116489 m tmp)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => c116436 m tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c116484 m tmp)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => c116613 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => c116425 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => c116615 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => c116493 m tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c116375 m tmp)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => c116507 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => c116414 m tmp)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => c116413 m tmp)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c116660 m tmp)
  exact c106915 m n2558 n1446 n1124 n1087 n1187 n1197 n1074 n1062 n61 n1111 n560 n2544 n1099 n1434 n1323 n51 n2532 n2433 n1804 n1693 n1175 n113 n1681 n1184 n160 n1792 n576 n2421 n268 n1163 n1311 n314 n1172 n1422 n618

theorem c125971 (m : Model) : m.v 29 ≤ m.v 92 → m.v 21 = m.v 84 → False := by
  intro p1413 p1409
  have p1416 : m.v 102 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116822 m tmp)
  exact c106919 m p1409 p1413 p1416

theorem c126001 (m : Model) : m.v 13 ≤ m.v 92 → ¬ m.v 37 = m.v 84 → ¬ m.v 37 = m.v 85 → False := by
  intro p2002 n1160 n1123
  have n556 : ¬ m.v 84 ≤ m.v 92 := (fun tmp => c116271 m tmp)
  have n1397 : ¬ m.v 20 = m.v 85 := (fun tmp => c115710 m tmp)
  have n1767 : ¬ m.v 12 = m.v 85 := (fun tmp => c115731 m tmp)
  have n1147 : ¬ m.v 20 = m.v 101 := (fun tmp => c115724 m tmp)
  have n1110 : ¬ m.v 21 = m.v 101 := (fun tmp => c115721 m tmp)
  have n2507 : ¬ m.v 12 = m.v 21 := (fun tmp => c115706 m tmp)
  have n2495 : ¬ m.v 10 = m.v 37 := (fun tmp => c115697 m tmp)
  have n145 : ¬ m.q 101 = 1 := (fun tmp => c115679 m tmp)
  have n1755 : ¬ m.v 10 = m.v 101 := (fun tmp => c115732 m tmp)
  have n1098 : ¬ m.v 13 = m.v 165 := (fun tmp => c115692 m tmp)
  have n1135 : ¬ m.v 12 = m.v 165 := (fun tmp => c115696 m tmp)
  have n1385 : ¬ m.v 10 = m.v 165 := (fun tmp => c115693 m tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c115651 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  exact c115542 m p2002 n1123 n1160 n556 n1397 n1767 n1147 n1110 n2507 n2495 n145 n1755 n1098 n1135 n1385 n298 n604

theorem c126033 (m : Model) : ¬ m.v 157 ≤ m.v 101 → ¬ m.v 93 = m.v 156 → ¬ m.q 1253 = 1 → m.v 157 ≤ m.v 156 → ¬ m.v 85 = m.v 92 → ¬ m.v 85 = m.v 156 → False := by
  intro n2376 n2529 n838 p849 n3121 n2751
  have n2368 : ¬ m.v 93 = m.v 165 := (fun tmp => c116238 m tmp)
  have n2516 : ¬ m.v 92 = m.v 157 := (fun tmp => c116280 m tmp)
  have n3108 : ¬ m.v 84 = m.v 93 := (fun tmp => c116277 m tmp)
  have n269 : ¬ 1 < m.q 670 := (fun tmp => c116668 m tmp)
  have n3096 : ¬ m.v 83 = m.v 101 := (fun tmp => c116283 m tmp)
  have n2356 : ¬ m.v 85 = m.v 229 := (fun tmp => c116252 m tmp)
  have n2393 : ¬ m.v 84 = m.v 229 := (fun tmp => c116254 m tmp)
  have n2726 : ¬ m.v 83 = m.v 165 := (fun tmp => c116285 m tmp)
  have n604 : ¬ m.q 677 = 1 := (fun tmp => c116177 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n2405 : ¬ m.v 92 = m.v 165 := (fun tmp => c116241 m tmp)
  have n2504 : ¬ m.v 83 = m.v 229 := (fun tmp => c116284 m tmp)
  have n2738 : ¬ m.v 84 = m.v 157 := (fun tmp => c116275 m tmp)
  exact c107009 m n2376 n2529 p849 n838 n2751 n2368 n2738 n3108 n2516 n2356 n3096 n2504 n2393 n2726 n604 n688 n2405 n269 n3121

theorem c126095 (m : Model) : m.v 21 = m.v 156 → ¬ m.q 1253 = 1 → False := by
  intro p2011 n838
  have p393 : m.q 229 < 1 := Classical.byContradiction (fun tmp => c116150 m tmp)
  exact c115787 m p2011 n838 p393

theorem c126097 (m : Model) : ¬ m.v 93 = m.v 103 → ¬ m.v 111 = m.v 231 → ¬ m.q 751 = 1 → ¬ m.v 92 = m.v 111 → ¬ m.v 101 = m.v 231 → ¬ m.q 743 = 1 → ¬ m.v 93 = m.v 231 → m.v 92 ≤ m.v 95 → m.v 95 ≤ m.v 103 → ¬ m.v 92 = m.v 239 → ¬ m.v 92 = m.v 303 → ¬ m.v 95 ≤ m.v 229 → ¬ m.v 93 = m.v 303 → ¬ m.v 95 = m.v 303 → ¬ m.v 103 = m.v 239 → ¬ m.v 101 = m.v 239 → False := by
  intro n3515 n2753 n748 n3503 n2887 n718 n2998 p731 p727 n2986 n2875 n3006 n2801 n2728 n2740 n2813
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  have n2826 : ¬ m.v 111 = m.v 229 := (fun tmp => c116194 m tmp)
  exact c115791 m n2826 n3006 n748 n2753 n688 n3503 n3515 n2875 n2986 n2998 n2887 p731 p727 n718 n2801 n2728 n2740 n2813

theorem c126099 (m : Model) : ¬ m.v 111 = m.v 231 → m.v 93 ≤ m.v 95 → ¬ m.q 751 = 1 → ¬ m.v 103 = m.v 239 → 1 < m.q 743 → ¬ m.v 93 = m.v 303 → ¬ m.v 101 = m.v 239 → ¬ m.v 95 = m.v 303 → False := by
  intro n2753 p761 n748 n2740 p425 n2801 n2813 n2728
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  have n688 : ¬ m.q 741 = 1 := (fun tmp => c116143 m tmp)
  exact c115792 m p687 n2753 n688 p425 n2801 n2728 n2740 n2813 p761 n748

theorem c126102 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.q 175 < 1 → 1 < m.q 743 → False := by
  intro n838 n361 p425
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  exact c115799 m p425 n361 n838 n394

theorem c126132 (m : Model) : m.q 238 < 1 → ¬ m.v 22 = m.v 29 → ¬ m.v 46 = m.v 157 → ¬ m.v 46 = m.v 158 → ¬ m.v 19 = m.v 174 → m.v 174 ≤ m.v 238 → ¬ m.v 29 = m.v 158 → m.v 46 ≤ m.v 21 → ¬ m.q 174 = 1 → ¬ m.v 21 = m.v 158 → m.v 174 ≤ m.v 46 → ¬ m.v 21 = m.v 30 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → ¬ m.q 1262 = 1 → False := by
  intro p438 n3222 n1716 n1679 n2097 p882 n1887 p357 n346 n2109 p349 n3210 n2122 n1900 n880
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  exact c115837 m p438 n1887 n3222 n3210 n1716 n1679 p357 p355 p349 n346 n2109 n3198 p3200 n2097 n2122 n1900 p882 n880 n268

theorem c126147 (m : Model) : ¬ m.v 37 = m.v 167 → 1 < m.q 167 → ¬ m.v 38 = m.v 183 → ¬ m.v 39 = m.v 183 → ¬ m.v 23 = m.v 165 → ¬ m.v 23 = m.v 37 → ¬ m.v 23 = m.v 166 → ¬ m.v 23 = m.v 311 → ¬ m.v 37 = m.v 175 → ¬ m.v 39 = m.v 175 → m.v 22 ≤ m.v 23 → ¬ m.v 23 = m.v 303 → ¬ m.v 22 = m.v 311 → m.v 21 ≤ m.v 23 → ¬ m.q 183 = 1 → ¬ m.q 175 = 1 → ¬ m.v 21 = m.v 303 → False := by
  intro n1925 p177 n1852 n1815 n2270 n3370 n2307 n1803 n1851 n1778 p392 n1766 n1840 p376 n378 n362 n1839
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  exact c115867 m p177 n1925 n2307 n1852 n1815 n2270 n3370 n1803 n1766 n1851 n1778 p392 n1839 n1840 p376 n378 n362 p313 n314

theorem c126177 (m : Model) : m.v 103 ≤ m.v 47 → m.v 37 ≤ m.v 156 → ¬ m.v 21 ≤ m.v 84 → ¬ m.v 37 = m.v 85 → m.v 83 ≤ m.v 13 → False := by
  intro p1418 p1672 n1410 n1123 p1670
  have p787 : m.v 102 ≤ m.v 110 := Classical.byContradiction (fun tmp => c116590 m tmp)
  have p163 : m.v 102 ≤ m.v 38 := Classical.byContradiction (fun tmp => c116437 m tmp)
  exact c115916 m n1410 p1670 p787 p163 p1418 n1123 p1672

theorem c126179 (m : Model) : ¬ 1 < m.q 175 → m.v 37 ≤ m.v 156 → m.v 159 ≤ m.v 47 → False := by
  intro n208 p1672 p1677
  have n2408 : ¬ m.v 13 = m.v 19 := (fun tmp => c116104 m tmp)
  exact c115918 m n208 n2408 p1677 p1672

theorem c126192 (m : Model) : ¬ m.v 38 = m.v 94 → m.v 158 ≤ m.v 156 → ¬ m.v 38 = m.v 86 → ¬ m.v 30 = m.v 86 → ¬ m.v 14 = m.v 19 → ¬ m.v 38 = m.v 84 → ¬ m.v 30 = m.v 83 → ¬ m.v 14 = m.v 83 → ¬ m.v 38 = m.v 92 → False := by
  intro n1272 p863 n1124 n1087 n2445 n1197 n1187 n1705 n1345
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have p1453 : m.v 101 ≤ m.v 46 := Classical.byContradiction (fun tmp => c116468 m tmp)
  exact c115939 m n2445 n1087 n1187 n1705 n1345 n1197 n1124 n1272 p863 n268 p1453

theorem c126193 (m : Model) : m.v 19 ≤ m.v 14 → ¬ m.v 38 = m.v 86 → ¬ m.v 38 = m.v 84 → ¬ m.v 38 = m.v 92 → ¬ m.v 38 = m.v 94 → ¬ m.q 742 = 1 → False := by
  intro p2447 n1124 n1197 n1345 n1272 n703
  have n1804 : ¬ m.v 12 = m.v 86 := (fun tmp => c116615 m tmp)
  have n1443 : ¬ m.v 28 = m.v 94 := (fun tmp => c116756 m tmp)
  have n2544 : ¬ m.v 12 = m.v 22 := (fun tmp => c116436 m tmp)
  have n1099 : ¬ m.v 14 = m.v 166 := (fun tmp => c116484 m tmp)
  have n1172 : ¬ m.v 12 = m.v 166 := (fun tmp => c116414 m tmp)
  have n2766 : ¬ m.v 12 = m.v 30 := (fun tmp => c116560 m tmp)
  have n2754 : ¬ m.v 11 = m.v 38 := (fun tmp => c116426 m tmp)
  have n2532 : ¬ m.v 10 = m.v 38 := (fun tmp => c116425 m tmp)
  have n1434 : ¬ m.v 20 = m.v 86 := (fun tmp => c116613 m tmp)
  have n1111 : ¬ m.v 22 = m.v 102 := (fun tmp => c116489 m tmp)
  have n1422 : ¬ m.v 10 = m.v 166 := (fun tmp => c116413 m tmp)
  have n1247 : ¬ m.v 14 = m.v 230 := (fun tmp => c116740 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n1332 : ¬ m.v 28 = m.v 102 := (fun tmp => c116752 m tmp)
  have n1184 : ¬ m.v 20 = m.v 102 := (fun tmp => c116493 m tmp)
  have n160 : ¬ m.q 102 = 1 := (fun tmp => c116375 m tmp)
  have n2014 : ¬ m.v 11 = m.v 102 := (fun tmp => c116487 m tmp)
  have n1792 : ¬ m.v 10 = m.v 102 := (fun tmp => c116507 m tmp)
  have n1320 : ¬ m.v 12 = m.v 230 := (fun tmp => c116738 m tmp)
  have n1431 : ¬ m.v 11 = m.v 230 := (fun tmp => c116737 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c116660 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n1259 : ¬ m.v 30 = m.v 102 := (fun tmp => c116748 m tmp)
  have n2026 : ¬ m.v 12 = m.v 94 := (fun tmp => c116561 m tmp)
  exact c115940 m p2447 n1345 n1197 n1124 n1272 n2544 n1111 n1099 n1172 n2766 n2754 n2532 n1434 n1259 n1422 n1247 n51 n314 n1443 n1332 n1184 n160 n2014 n1792 n1320 n1431 n113 n618 n409 n703 n1804 n2026

theorem c126203 (m : Model) : m.q 1254 < 1 → ¬ m.v 22 = m.v 28 → ¬ m.v 22 = m.v 156 → ¬ m.v 38 = m.v 156 → ¬ m.v 30 = m.v 156 → m.v 156 ≤ m.v 38 → False := by
  intro p851 n3148 n2048 n1715 n1826 p1710
  have n1813 : ¬ m.v 28 = m.v 158 := (fun tmp => c116755 m tmp)
  have n1629 : ¬ m.v 30 = m.v 166 := (fun tmp => c116746 m tmp)
  have n1617 : ¬ m.v 22 = m.v 230 := (fun tmp => c116735 m tmp)
  have n1801 : ¬ m.v 19 = m.v 230 := (fun tmp => c116739 m tmp)
  have n1690 : ¬ m.v 20 = m.v 230 := (fun tmp => c116736 m tmp)
  have n1702 : ¬ m.v 28 = m.v 166 := (fun tmp => c116751 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c115960 m p851 n3148 p1710 n1715 n1813 n1629 n1617 n1801 n1690 n1702 n409 n1826 n2048 p313

theorem c126207 (m : Model) : ¬ m.v 22 = m.v 28 → ¬ m.v 14 = m.v 28 → ¬ m.v 38 ≤ m.v 92 → ¬ m.v 38 = m.v 92 → False := by
  intro n3148 n2778 n1339 n1345
  have p549 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => c116063 m tmp)
  have n420 : ¬ m.v 28 ≤ m.v 38 := (fun tmp => c116658 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  exact c115967 m n1339 n2778 n1345 n3148 p549 n420 n409 p313

theorem c126209 (m : Model) : ¬ m.v 14 = m.v 83 → ¬ m.v 38 = m.v 86 → ¬ m.v 14 = m.v 19 → m.v 29 = m.v 85 → m.v 38 ≤ m.v 92 → m.v 84 ≤ m.v 28 → ¬ m.v 20 ≤ m.v 14 → False := by
  intro n1705 n1124 n2445 p1086 p1339 p1078 n2558
  have p313 : m.q 166 < 1 := Classical.byContradiction (fun tmp => c116342 m tmp)
  have n162 : ¬ 1 < m.q 110 := (fun tmp => c116780 m tmp)
  exact c115971 m p1086 n2445 n2558 p1078 n1705 n1124 p1339 p313 n162

theorem c126212 (m : Model) : ¬ m.v 102 = m.v 156 → ¬ m.q 742 = 1 → ¬ m.v 86 = m.v 156 → ¬ m.v 92 = m.v 158 → ¬ m.v 38 = m.v 156 → ¬ m.v 83 = m.v 230 → m.v 230 ≤ m.v 102 → ¬ m.v 94 = m.v 166 → ¬ m.v 38 = m.v 158 → 1 < m.q 1254 → ¬ m.v 94 = m.v 156 → ¬ m.v 92 = m.v 166 → ¬ m.v 22 = m.v 156 → ¬ m.v 86 = m.v 230 → ¬ m.v 30 = m.v 156 → ¬ m.v 84 = m.v 230 → False := by
  intro n2455 n703 n2788 n2553 n1715 n2541 p705 n2369 n1642 p704 n2566 n2442 n2048 n2357 n1826 n2430
  have n2775 : ¬ m.v 84 = m.v 158 := (fun tmp => c116787 m tmp)
  have n2763 : ¬ m.v 83 = m.v 166 := (fun tmp => c116766 m tmp)
  have n3145 : ¬ m.v 84 = m.v 94 := (fun tmp => c116789 m tmp)
  have n1617 : ¬ m.v 22 = m.v 230 := (fun tmp => c116735 m tmp)
  have n1801 : ¬ m.v 19 = m.v 230 := (fun tmp => c116739 m tmp)
  have n1690 : ¬ m.v 20 = m.v 230 := (fun tmp => c116736 m tmp)
  have n1813 : ¬ m.v 28 = m.v 158 := (fun tmp => c116755 m tmp)
  have n1629 : ¬ m.v 30 = m.v 166 := (fun tmp => c116746 m tmp)
  have n1702 : ¬ m.v 28 = m.v 166 := (fun tmp => c116751 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n3133 : ¬ m.v 83 = m.v 102 := (fun tmp => c116770 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  have n3136 : ¬ m.v 20 = m.v 30 := (fun tmp => c116501 m tmp)
  have n2035 : ¬ m.v 20 = m.v 158 := (fun tmp => c116499 m tmp)
  have n2023 : ¬ m.v 19 = m.v 166 := (fun tmp => c116415 m tmp)
  have n618 : ¬ m.q 678 = 1 := (fun tmp => c116660 m tmp)
  have n3124 : ¬ m.v 19 = m.v 38 := (fun tmp => c116427 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c116344 m tmp)
  have n548 : ¬ m.q 668 = 1 := (fun tmp => c116267 m tmp)
  exact c115975 m p704 n1642 n2553 n2566 n2369 n2541 n1813 n2430 n2357 n1617 n1801 n1690 p705 n1629 n1702 n2442 n703 n409 n1826 n2455 n2788 n2048 n3145 n2775 n2763 n3133 n576 n3136 n2035 n2023 n618 n3124 n268 n1715 n314 n548

theorem c126213 (m : Model) : ¬ m.q 1253 = 1 → ¬ m.q 1253 < 1 → False := by
  intro n838 n837
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have p607 : m.v 165 ≤ m.v 85 := Classical.byContradiction (fun tmp => c116222 m tmp)
  exact c115978 m n838 n394 n837 p607

theorem c126214 (m : Model) : m.v 95 ≤ m.v 103 → ¬ m.v 119 = m.v 231 → ¬ m.v 102 = m.v 231 → ¬ m.q 742 = 1 → ¬ m.v 119 = m.v 230 → m.v 94 ≤ m.v 95 → ¬ m.v 14 ≤ m.v 28 → ¬ m.v 92 = m.v 119 → ¬ m.v 92 = m.v 247 → ¬ m.v 94 = m.v 311 → ¬ m.v 95 = m.v 311 → ¬ m.v 103 = m.v 247 → ¬ m.q 759 = 1 → ¬ m.v 102 = m.v 247 → ¬ m.v 92 = m.v 311 → ¬ m.v 94 = m.v 231 → ¬ m.q 743 = 1 → ¬ m.v 94 = m.v 103 → False := by
  intro p727 n2790 n2924 n703 n2827 p776 n2779 n3540 n3023 n2802 n2765 n2777 n763 n2814 n2912 n3035 n718 n3552
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  have n1332 : ¬ m.v 28 = m.v 102 := (fun tmp => c116752 m tmp)
  have n1443 : ¬ m.v 28 = m.v 94 := (fun tmp => c116756 m tmp)
  exact c115980 m n703 n2827 n2790 n3552 n3035 n2924 p727 n718 p776 n2912 n3540 n3023 n2802 n2765 n2777 n763 n2814 n1443 n1332 n2779 n410

theorem c126222 (m : Model) : ¬ m.q 231 = 1 → 1 < m.q 183 → ¬ m.v 21 = m.v 158 → m.v 28 ≤ m.v 83 → 1 < m.q 1254 → ¬ m.v 46 = m.v 157 → ¬ m.v 22 = m.v 157 → m.v 156 ≤ m.v 22 → ¬ m.v 30 = m.v 157 → m.v 156 ≤ m.v 37 → ¬ m.v 39 ≤ m.v 156 → ¬ m.v 46 = m.v 158 → m.v 28 ≤ m.v 22 → False := by
  intro n424 p224 n2109 p1114 p704 n1716 n2122 p2043 n1900 p1673 n1746 n1679 p3150
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  have p3335 : m.v 37 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116417 m tmp)
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  exact c115993 m p224 n1679 n3198 p3200 p1114 n424 n2109 n2086 n1716 p511 p513 p3150 p3335 n2122 p3483 n514 n2160 p2043 n1900 n268 n1746 n2197 n2087 p417 p413 n409 n394 p1673 p704

theorem c126223 (m : Model) : ¬ m.v 29 ≤ m.v 31 → m.v 158 ≤ m.v 31 → 1 < m.q 1262 → ¬ m.v 19 = m.v 174 → m.v 174 ≤ m.v 46 → m.v 46 ≤ m.v 21 → ¬ m.q 174 = 1 → ¬ m.v 21 = m.v 30 → ¬ m.v 21 = m.v 158 → ¬ m.v 46 = m.v 158 → ¬ m.v 46 = m.v 157 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → ¬ m.v 22 = m.v 29 → False := by
  intro n469 p1969 p734 n2097 p349 p357 n346 n3210 n2109 n1679 n1716 n2122 n1900 n3222
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  exact c115994 m n469 p1969 n3210 n2097 p355 p349 p357 n346 n1679 n3198 p3200 n2109 n1716 n3222 n2122 n1900 n268 p734

theorem c126224 (m : Model) : m.q 238 < 1 → ¬ m.v 22 = m.v 29 → ¬ m.v 19 = m.v 174 → m.v 174 ≤ m.v 46 → m.v 46 ≤ m.v 21 → ¬ m.v 46 = m.v 158 → ¬ m.v 21 = m.v 30 → ¬ m.v 21 = m.v 158 → ¬ m.q 174 = 1 → ¬ m.v 46 = m.v 157 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → 1 < m.q 1262 → False := by
  intro p438 n3222 n2097 p349 p357 n1679 n3210 n2109 n346 n1716 n2122 n1900 p734
  have p355 : m.v 46 ≤ m.v 22 := Classical.byContradiction (fun tmp => c116669 m tmp)
  have n3198 : ¬ m.v 19 = m.v 46 := (fun tmp => c116785 m tmp)
  have p3200 : m.v 46 ≤ m.v 19 := Classical.byContradiction (fun tmp => c116722 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  exact c115995 m p438 n3210 n2097 p355 p349 p357 n346 n1679 n3198 p3200 n2109 n1716 n3222 n2122 n1900 n268 p734

theorem c126228 (m : Model) : ¬ m.v 28 = m.v 311 → ¬ m.q 231 = 1 → 1 < m.q 1254 → m.v 28 ≤ m.v 83 → 1 < m.q 239 → ¬ m.v 31 = m.v 156 → ¬ m.v 31 = m.v 229 → ¬ m.v 23 ≤ m.v 28 → ¬ m.v 31 = m.v 311 → ¬ m.v 38 = m.v 247 → ¬ m.v 39 = m.v 247 → ¬ m.v 28 = m.v 55 → ¬ m.v 31 ≤ m.v 37 → ¬ m.v 30 = m.v 311 → ¬ m.q 247 = 1 → ¬ m.v 28 = m.v 247 → ¬ m.v 39 ≤ m.v 156 → m.v 30 ≤ m.v 31 → m.v 156 ≤ m.v 37 → ¬ m.v 31 = m.v 230 → ¬ m.v 31 = m.v 38 → False := by
  intro n2172 n424 p704 p1114 p364 n1863 n2271 n3186 n2025 n2074 n2037 n3531 n3519 n2062 n471 n2283 n1746 p485 p1673 n2308 n3555
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  exact c116002 m p364 n2172 n2283 n1863 n3555 n2308 n2271 n2062 n2025 n2074 n2037 n3531 n3519 p485 n471 n3186 n2086 p511 p513 n514 n2160 n1746 n2197 n2087 n409 p1673 n394 n424 p704 p1114

theorem c126229 (m : Model) : ¬ m.q 231 = 1 → ¬ m.v 23 ≤ m.v 28 → ¬ m.v 46 = m.v 157 → ¬ m.v 22 = m.v 29 → 1 < m.q 1254 → ¬ m.v 22 = m.v 157 → m.v 156 ≤ m.v 37 → ¬ m.v 30 = m.v 157 → ¬ m.v 21 = m.v 158 → ¬ m.v 39 ≤ m.v 156 → m.v 22 ≤ m.v 28 → m.v 28 ≤ m.v 83 → False := by
  intro n424 n3186 n1716 n3222 p704 n2122 p1673 n1900 n2109 n1746 p3149 p1114
  have p511 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116599 m tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c116608 m tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => c116552 m tmp)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c116393 m tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c116558 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have p3483 : m.v 37 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116744 m tmp)
  have p421 : m.v 30 ≤ m.v 28 := Classical.byContradiction (fun tmp => c116689 m tmp)
  have p417 : m.v 38 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116682 m tmp)
  have p413 : m.v 230 ≤ m.v 30 := Classical.byContradiction (fun tmp => c116679 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => c116733 m tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c116173 m tmp)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => c116734 m tmp)
  exact c116003 m n3186 n2086 n1716 p511 n3222 p513 p3149 n2109 n2122 p3483 n514 n2160 n1900 n268 n1746 n2197 n2087 p421 p417 p413 n409 p1673 n394 n424 p704 p1114

theorem c126244 (m : Model) : ¬ m.q 751 = 1 → m.v 111 ≤ m.v 159 → False := by
  intro n748 p2416
  have p687 : m.q 741 < 1 := Classical.byContradiction (fun tmp => c116141 m tmp)
  exact c116059 m p2416 n748 p687

theorem c126259 (m : Model) : m.v 30 = m.v 156 → m.v 157 ≤ m.v 110 → ¬ m.v 30 = m.v 86 → False := by
  intro p1826 p2452 n1087
  have n486 : ¬ m.q 302 < 1 := (fun tmp => c116389 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  exact c116321 m p1826 n1087 p2452 n486 n268

theorem c126265 (m : Model) : ¬ m.q 742 = 1 → ¬ m.v 14 = m.v 28 → ¬ m.v 38 ≤ m.v 92 → False := by
  intro n703 n2778 n1339
  have n410 : ¬ 1 < m.q 742 := (fun tmp => c116648 m tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c116653 m tmp)
  exact c116329 m n1339 n2778 n703 n410 n409

theorem c126267 (m : Model) : ¬ m.v 83 ≤ m.v 13 → ¬ m.v 14 = m.v 19 → ¬ m.v 30 = m.v 86 → ¬ m.v 30 = m.v 83 → False := by
  intro n1670 n2445 n1087 n1187
  have p2620 : m.v 22 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116837 m tmp)
  have p204 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => c116809 m tmp)
  have n1074 : ¬ m.v 22 = m.v 94 := (fun tmp => c116576 m tmp)
  have n1062 : ¬ m.v 14 = m.v 158 := (fun tmp => c116575 m tmp)
  have n1163 : ¬ m.v 11 = m.v 158 := (fun tmp => c116486 m tmp)
  have n2433 : ¬ m.v 11 = m.v 22 := (fun tmp => c116435 m tmp)
  have n1311 : ¬ m.v 10 = m.v 158 := (fun tmp => c116527 m tmp)
  have n1175 : ¬ m.v 19 = m.v 94 := (fun tmp => c116559 m tmp)
  have n1681 : ¬ m.v 10 = m.v 94 := (fun tmp => c116565 m tmp)
  have n1323 : ¬ m.v 19 = m.v 86 := (fun tmp => c116616 m tmp)
  have n1693 : ¬ m.v 11 = m.v 86 := (fun tmp => c116614 m tmp)
  have n51 : ¬ m.q 86 = 1 := (fun tmp => c116434 m tmp)
  have n268 : ¬ m.q 158 = 1 := (fun tmp => c116383 m tmp)
  have n113 : ¬ m.q 94 = 1 := (fun tmp => c116450 m tmp)
  have n2421 : ¬ m.v 10 = m.v 30 := (fun tmp => c116531 m tmp)
  have n576 : ¬ m.q 670 = 1 := (fun tmp => c116706 m tmp)
  exact c116331 m n1670 n1187 n2445 n1087 p2620 p204 n1074 n1062 n1163 n2433 n1311 n1175 n1681 n1323 n1693 n51 n268 n113 n2421 n576

theorem c126272 (m : Model) : m.q 231 = 1 → ¬ m.v 20 = m.v 87 → m.v 20 ≤ m.v 83 → ¬ m.v 15 = m.v 83 → ¬ m.v 23 = m.v 95 → ¬ m.v 19 = m.v 95 → ¬ m.v 11 = m.v 23 → ¬ m.v 19 = m.v 87 → ¬ m.v 11 = m.v 87 → ¬ m.v 10 = m.v 31 → ¬ m.v 10 = m.v 95 → ¬ m.v 15 = m.v 159 → m.v 31 ≤ m.v 19 → ¬ m.q 87 = 1 → m.v 31 ≤ m.v 11 → ¬ m.v 23 ≤ m.v 31 → ¬ m.v 15 ≤ m.v 31 → ¬ m.v 10 = m.v 159 → ¬ m.v 12 = m.v 23 → ¬ m.q 671 = 1 → ¬ m.v 11 = m.v 159 → ¬ m.q 159 = 1 → ¬ m.v 12 = m.v 87 → m.v 111 ≤ m.v 231 → m.q 1253 = 1 → m.v 167 ≤ m.v 231 → ¬ m.v 31 ≤ m.v 87 → ¬ m.v 231 ≤ m.v 103 → ¬ m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 84 → ¬ m.v 83 ≤ m.v 28 → m.v 28 ≤ m.v 21 → m.v 28 ≤ m.v 83 → m.v 21 = m.v 84 → ¬ m.v 31 = m.v 87 → False := by
  intro p424 n1471 p1262 n1742 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p293 n67 p140 n292 n139 n1348 n2581 n590 n1200 n283 n1841 p2749 p838 p868 n1084 n720 n1078 p1077 n1115 p3113 p1114 p1409 n1088
  have p721 : m.v 103 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n720)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c885 m tmp p424)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => c894 m p424 tmp)
  have p428 : m.v 231 ≤ m.v 31 := Classical.byContradiction (fun tmp => c898 m p424 tmp)
  have p430 : m.v 231 ≤ m.v 28 := Classical.byContradiction (fun tmp => c902 m p424 tmp)
  have p433 : m.v 31 ≤ m.v 39 := Classical.byContradiction (fun tmp => c905 m p424 tmp)
  have p432 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => c906 m p424 tmp)
  have p434 : m.v 39 ≤ m.v 28 := Classical.byContradiction (fun tmp => c910 m p424 tmp)
  have p436 : m.v 31 ≤ m.v 28 := Classical.byContradiction (fun tmp => c914 m p424 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c2547 m tmp p424 p838)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c689 m tmp n332)
  have p1405 : m.v 111 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p2749 p426 tmp)
  have p333 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p868 p426 tmp)
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => neg_trans p426 tmp n720)
  have p179 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p721 p426 tmp)
  have p1463 : m.v 231 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_trans p428 p140 tmp)
  have p1833 : m.v 231 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p428 p293 tmp)
  have p2573 : m.v 231 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p430 p1114 tmp)
  have n1363 : ¬ m.v 28 ≤ m.v 103 := (fun tmp => neg_trans p430 tmp n720)
  have n1121 : ¬ m.v 39 ≤ m.v 87 := (fun tmp => neg_trans p433 tmp n1084)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => neg_trans tmp p432 n292)
  have n186 : ¬ m.v 15 ≤ m.v 39 := (fun tmp => neg_trans tmp p432 n139)
  have n188 : ¬ m.v 12 ≤ m.v 39 := (fun tmp => c101743 m tmp p434)
  have p3360 : m.v 39 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p434 p3113 tmp)
  have n1229 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans tmp p434 n1078)
  have n1226 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => neg_trans tmp p436 n1115)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n344 : ¬ m.v 20 ≤ m.v 23 := (fun tmp => c714 m p329 tmp)
  have p1218 : m.v 111 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p1405 p3360 tmp)
  have n1203 : ¬ m.v 12 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n188)
  have n1096 : ¬ m.v 15 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n186)
  have n176 : ¬ m.q 103 = 1 := (fun tmp => c365 m tmp n180)
  have n1108 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans tmp p179 n340)
  have n1459 : ¬ m.v 10 = m.v 167 := (fun tmp => c3670 m tmp p1463)
  have n1829 : ¬ m.v 10 = m.v 103 := (fun tmp => c4570 m tmp p1833)
  have n2569 : ¬ m.v 10 = m.v 39 := (fun tmp => c6370 m tmp p2573)
  have n642 : ¬ m.v 84 ≤ m.v 103 := (fun tmp => neg_trans p1077 tmp n1363)
  have n1125 : ¬ m.v 39 = m.v 87 := (fun tmp => neg_eq_left tmp n1121)
  have n1234 : ¬ m.v 39 = m.v 84 := (fun tmp => neg_eq_right tmp n1229)
  have n1224 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1226)
  have n1374 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans p1262 tmp n344)
  have n1221 : ¬ m.v 20 = m.v 103 := (fun tmp => c3072 m tmp p1218)
  have n1209 : ¬ m.v 12 = m.v 167 := (fun tmp => neg_eq_left tmp n1203)
  have n1100 : ¬ m.v 15 = m.v 167 := (fun tmp => neg_eq_left tmp n1096)
  have n1112 : ¬ m.v 23 = m.v 103 := (fun tmp => neg_eq_left tmp n1108)
  have n632 : ¬ m.q 679 = 1 := (fun tmp => c1357 m tmp n642)
  have n1372 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1374)
  have p2482 : m.v 15 = m.v 19 := Classical.byContradiction (fun tmp => c107477 m n1088 n1372 n67 n2470 n283 n1063 n1200 n1212 n1075 n1348 n1360 n590 n1718 n1730 n1224 n1742 n2458 tmp)
  have p2484 : m.v 19 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2482 tmp)
  have n2594 : ¬ m.v 15 ≤ m.v 20 := (fun tmp => c102023 m p2484 tmp)
  have n1854 : ¬ m.v 15 ≤ m.v 84 := (fun tmp => c108409 m p2484 tmp)
  have n2593 : ¬ m.v 15 = m.v 20 := (fun tmp => neg_eq_left tmp n2594)
  have n1853 : ¬ m.v 15 = m.v 84 := (fun tmp => neg_eq_left tmp n1854)
  have p1483 : m.v 23 = m.v 84 := Classical.byContradiction (fun tmp => c101088 m n67 n176 n330 n632 n1100 n1112 n1125 n1209 n1221 n1234 n1459 n1471 tmp n1829 n1841 n1853 n2569 n2581 n2593)
  have p1484 : m.v 23 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1483 tmp)
  have p1485 : m.v 84 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_eq_right p1483 tmp)
  have p375 : m.v 23 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p1484 p1411 tmp)
  have p376 : m.v 21 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p1410 p1485 tmp)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c781 m tmp p375)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c782 m tmp p376)
  exact c751 m n208 n361 n362

theorem c126273 (m : Model) : ¬ m.v 14 = m.v 19 → ¬ m.v 38 ≤ m.v 92 → m.v 21 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro n2445 n1339 p1409 p1086
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => c120784 m tmp p1411)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have n1376 : ¬ m.v 39 ≤ m.v 92 := (fun tmp => c109672 m n1339 tmp)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c120065 m tmp n1376)
  have p1340 : m.v 92 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1339 tmp)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => c123262 m p1340 tmp)
  have p2043 : m.v 156 ≤ m.v 22 := Classical.byContradiction (fun tmp => c123215 m tmp p1710)
  have n1450 : ¬ m.v 30 ≤ m.v 92 := (fun tmp => c119869 m n1339 tmp)
  have n1894 : ¬ m.v 30 ≤ m.v 157 := (fun tmp => c119315 m tmp n1450)
  have n1900 : ¬ m.v 30 = m.v 157 := (fun tmp => neg_eq_left tmp n1894)
  have n2116 : ¬ m.v 22 ≤ m.v 157 := (fun tmp => c119218 m tmp n1894)
  have n2122 : ¬ m.v 22 = m.v 157 := (fun tmp => neg_eq_left tmp n2116)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => c118345 m p1410 tmp)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c116855 m tmp n1339 p1409 p1086)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans p1299 tmp n360)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1410 tmp n360)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => c118328 m tmp n360)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1299 tmp n3211)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n3322 : ¬ m.v 21 ≤ m.v 38 := (fun tmp => c118333 m tmp n360)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans p1410 tmp n3322)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c116856 m tmp n1197 n1187 n1446 n1335 p1086)
  have n2778 : ¬ m.v 14 = m.v 28 := (fun tmp => neg_eq_left tmp n2779)
  have p703 : m.q 742 = 1 := Classical.byContradiction (fun tmp => c126265 m tmp n2778 n1339)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_left tmp n1339)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c126207 m tmp n2778 n1339 n1345)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have p359 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n360 tmp)
  have p1336 : m.v 22 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p359 p1299 tmp)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3150 p1336 tmp)
  have n702 : ¬ m.q 742 < 1 := (fun tmp => c1492 m tmp p703)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1493 m n702 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119922 m n1339 tmp)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => c119966 m tmp n1709)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have p710 : m.v 92 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1509 m p703 tmp)
  have n857 : ¬ m.v 230 ≤ m.v 156 := (fun tmp => c121710 m p710 tmp)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p705 : m.v 230 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1502 m p703 tmp)
  have p2933 : m.v 230 ≤ m.v 103 := Classical.byContradiction (fun tmp => c114381 m tmp p705)
  have p2956 : m.v 93 ≤ m.v 230 := Classical.byContradiction (fun tmp => c121860 m tmp p710)
  have p3509 : m.v 93 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p2956 p2933 tmp)
  have n3516 : ¬ m.v 157 = m.v 167 := (fun tmp => c8657 m tmp p3509)
  have p714 : m.v 92 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1517 m p703 tmp)
  have p3497 : m.v 92 ≤ m.v 111 := Classical.byContradiction (fun tmp => c110961 m p714 tmp)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => c8631 m tmp p3497)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have p706 : m.v 102 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1501 m p703 tmp)
  have p2919 : m.v 102 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103946 m p706 tmp)
  have n3253 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => c122720 m p2919 tmp)
  have n3257 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3253)
  have p716 : m.v 92 ≤ m.v 94 := Classical.byContradiction (fun tmp => c1521 m p703 tmp)
  have n2634 : ¬ m.v 94 ≤ m.v 157 := (fun tmp => c121645 m tmp p716)
  have p708 : m.v 94 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1505 m p703 tmp)
  have p3030 : m.v 94 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103811 m p708 tmp)
  have n3364 : ¬ m.v 231 ≤ m.v 157 := (fun tmp => neg_trans p3030 tmp n2634)
  have n3368 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_right tmp n3364)
  have p2981 : m.v 92 ≤ m.v 239 := Classical.byContradiction (fun tmp => c110996 m p710 tmp)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => c121728 m tmp p2981)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c116334 m tmp n3516 n3368 n3257 n866 n3504 n852 n857 n3356 n3245 p734)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have n223 : ¬ m.q 119 = 1 := (fun tmp => c116859 m tmp p1673 p1114 p3150 p703 n2122 n1900 p2043 n1746 n2109)
  have n1413 : ¬ m.v 29 ≤ m.v 92 := (fun tmp => c125971 m tmp p1409)
  have p1414 : m.v 92 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n1413 tmp)
  have p709 : m.v 230 ≤ m.v 92 := Classical.byContradiction (fun tmp => c1510 m p703 tmp)
  have p2217 : m.v 230 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p709 p1414 tmp)
  have p2635 : m.v 157 ≤ m.v 94 := Classical.byContradiction (fun tmp => c123453 m tmp p716)
  have n2007 : ¬ m.v 46 ≤ m.v 230 := (fun tmp => c120273 m tmp p705)
  have n1304 : ¬ m.v 46 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2007)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => neg_trans tmp p2635 n1304)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c720 m p345 tmp)
  have n3210 : ¬ m.v 21 = m.v 30 := (fun tmp => neg_eq_left tmp n3211)
  have p856 : m.v 158 ≤ m.v 230 := Classical.byContradiction (fun tmp => c123708 m tmp p708)
  have n1674 : ¬ m.v 46 ≤ m.v 158 := (fun tmp => neg_trans tmp p856 n2007)
  have n1679 : ¬ m.v 46 = m.v 158 := (fun tmp => neg_eq_left tmp n1674)
  have n358 : ¬ m.v 21 ≤ m.v 46 := (fun tmp => c744 m p345 tmp)
  have p357 : m.v 46 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n358 tmp)
  have n350 : ¬ m.v 46 ≤ m.v 174 := (fun tmp => c728 m p345 tmp)
  have p349 : m.v 174 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total n350 tmp)
  have n2091 : ¬ m.v 19 ≤ m.v 174 := (fun tmp => c120174 m tmp n350)
  have n2097 : ¬ m.v 19 = m.v 174 := (fun tmp => neg_eq_left tmp n2091)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => c118836 m tmp p3150)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c126224 m tmp n3222 n2097 p349 p357 n1679 n3210 n2109 n346 n1716 n2122 n1900 p734)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c923 m n438 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have n2303 : ¬ m.v 31 ≤ m.v 230 := (fun tmp => neg_trans tmp p2217 n468)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => c124167 m tmp p706)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => c122189 m p3030 tmp)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => c7804 m p3148 tmp)
  have p3018 : m.v 92 ≤ m.v 247 := Classical.byContradiction (fun tmp => c103725 m p710 tmp)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => c121732 m tmp p3018)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => c122721 m p2919 tmp)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have p712 : m.v 94 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1513 m p703 tmp)
  have p3546 : m.v 94 ≤ m.v 103 := Classical.byContradiction (fun tmp => c111239 m tmp p712)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => c8747 m tmp p3546)
  have p2824 : m.v 230 ≤ m.v 119 := Classical.byContradiction (fun tmp => c114382 m tmp p705)
  have p3534 : m.v 92 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p710 p2824 tmp)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => c8721 m tmp p3534)
  have n2908 : ¬ m.v 311 ≤ m.v 92 := (fun tmp => c109765 m tmp n1339)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => c125921 m tmp n2908)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have p2353 : m.v 230 ≤ m.v 86 := Classical.byContradiction (fun tmp => c125049 m tmp p705)
  have p3153 : m.v 92 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p710 p2353 tmp)
  have p3151 : m.outer 1254 := Classical.byContradiction (fun tmp => c7773 m p3148 tmp p3153)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => c7776 m p3148 p3151 tmp)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => c104637 m tmp n3156)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have p3413 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116043 m tmp n3197 n3160 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n2303)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c591 m tmp n286)
  have p289 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c123867 m tmp p3413)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c597 m tmp p289)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c581 m n130 tmp n283)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c261 m tmp n130)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans tmp p132 n292)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1497 m n702 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have n3043 : ¬ m.v 95 ≤ m.v 230 := (fun tmp => neg_trans tmp p709 n730)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n3043)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1243 m tmp n592)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have p3044 : m.v 230 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p709 p731 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p3413 p3044 tmp)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1241 m tmp p591)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1235 m n284 tmp n590)
  have n600 : ¬ m.v 83 ≤ m.v 95 := (fun tmp => c1258 m p589 tmp)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103242 m tmp n600)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n296 : ¬ m.v 19 ≤ m.v 23 := (fun tmp => c610 m p282 tmp)
  have n2471 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => c101991 m tmp n296)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => neg_eq_left tmp n2471)
  have p1447 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p359 p1410 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3150 p1447 tmp)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2741 m p1086 tmp p1077)
  have n1084 : ¬ m.v 31 ≤ m.v 87 := (fun tmp => c2744 m p1086 p1079 tmp)
  have p1085 : m.v 87 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n1084 tmp)
  have n294 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c606 m p282 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n294)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have n141 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c282 m p128 tmp)
  have n1731 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n141)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => neg_eq_left tmp n1731)
  have n2459 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c101400 m tmp n141)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => neg_eq_left tmp n2459)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c274 m p128 tmp)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c101412 m tmp n137)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans tmp p591 n135)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have p293 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n294 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c262 m tmp n130)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c130 m p66 tmp)
  have p140 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n141 tmp)
  have n602 : ¬ m.v 83 ≤ m.v 87 := (fun tmp => c1262 m p589 tmp)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => c118910 m tmp p3413)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c102563 m tmp n1844)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have p2585 : m.v 159 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3413 p709 tmp)
  have n2581 : ¬ m.v 12 = m.v 23 := (fun tmp => c6396 m tmp p2585)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c117217 m tmp p3413)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have p1845 : m.v 159 ≤ m.v 28 := Classical.byContradiction (fun tmp => c123870 m p3413 tmp)
  have n1841 : ¬ m.v 12 = m.v 87 := (fun tmp => c4596 m tmp p1845)
  have n2846 : ¬ m.v 230 ≤ m.v 101 := (fun tmp => c122715 m p706 tmp)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c104949 m tmp n2846)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have p2734 : m.v 102 ≤ m.v 238 := Classical.byContradiction (fun tmp => c122718 m tmp p706)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => c6773 m tmp p2734)
  have p2722 : m.v 94 ≤ m.v 302 := Classical.byContradiction (fun tmp => c122188 m tmp p708)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => c6747 m tmp p2722)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => c119964 m tmp n1339)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c125865 m tmp n2871)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n3006 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => c122309 m tmp n730)
  have n2875 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_right tmp n2871)
  have n2982 : ¬ m.v 239 ≤ m.v 92 := (fun tmp => c105568 m tmp p710)
  have n2986 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_right tmp n2982)
  have n726 : ¬ m.v 103 ≤ m.v 95 := (fun tmp => c1543 m p425 tmp)
  have p727 : m.v 95 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n726)
  have n3473 : ¬ m.v 102 ≤ m.v 93 := (fun tmp => c121658 m tmp p714)
  have n2994 : ¬ m.v 231 ≤ m.v 93 := (fun tmp => neg_trans p2919 tmp n3473)
  have n2998 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_right tmp n2994)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1525 m p425 tmp)
  have n2883 : ¬ m.v 231 ≤ m.v 101 := (fun tmp => c122719 m p2919 tmp)
  have n2887 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_right tmp n2883)
  have n3498 : ¬ m.v 111 ≤ m.v 92 := (fun tmp => c112148 m tmp p714)
  have n3503 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_right tmp n3498)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1495 m n702 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p746 : m.v 93 ≤ m.v 94 := Classical.byContradiction (fun tmp => c121851 m tmp p716)
  have n2932 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => c111856 m tmp p705)
  have n3547 : ¬ m.v 103 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2932)
  have n3510 : ¬ m.v 103 ≤ m.v 93 := (fun tmp => neg_trans tmp p746 n3547)
  have n3515 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_right tmp n3510)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126097 m n3515 tmp n748 n3503 n2887 n718 n2998 p731 p727 n2986 n2875 n3006 n2801 n2728 n2740 n2813)
  have p2749 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2753 tmp)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have p868 : m.v 167 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n867)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n1448)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n1337)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p3150 p359 tmp)
  have p3149 : m.v 22 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3148 tmp)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2766 m p1086 tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c116970 m tmp n2445 n1335 n1187 n1087)
  have n1817 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => c125964 m tmp n2445 n1087 n1187)
  have p1706 : m.v 14 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1705 tmp)
  have p1707 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p1705 tmp)
  have n1816 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1817)
  have p2446 : m.v 14 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101901 m p1706 tmp)
  have n1953 : ¬ m.v 14 ≤ m.v 87 := (fun tmp => neg_trans p1707 tmp n602)
  have n1742 : ¬ m.v 15 = m.v 83 := (fun tmp => c115983 m tmp n223 p1705)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => c116862 m tmp n2445 n1339 p1409 p1086)
  have p2558 : m.v 20 ≤ m.v 14 := Classical.byContradiction (fun tmp => c125967 m n1124 tmp n1187 n1197 n1446 n1087)
  have p2556 : m.v 14 = m.v 20 := Classical.byContradiction (fun tmp => c116972 m n1124 tmp n1446 n1816 n1197)
  have p1262 : m.v 20 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p2558 p1706 tmp)
  have p2557 : m.v 14 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2556 tmp)
  have n1472 : ¬ m.v 20 ≤ m.v 87 := (fun tmp => neg_trans p2557 tmp n1953)
  have n1471 : ¬ m.v 20 = m.v 87 := (fun tmp => neg_eq_left tmp n1472)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c126272 m tmp n1471 p1262 n1742 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p293 n67 p140 n292 n139 n1348 n2581 n590 n1200 n283 n1841 p2749 p838 p868 n1084 n720 n1078 p1077 n1115 p3113 p1114 p1409 n1088)
  have n224 : ¬ 1 < m.q 183 := (fun tmp => c126222 m n424 tmp n2109 p1114 p704 n1716 n2122 p2043 n1900 p1673 n1746 n1679 p3150)
  have p3186 : m.v 23 ≤ m.v 28 := Classical.byContradiction (fun tmp => c126229 m n424 tmp n1716 n3222 p704 n2122 p1673 n1900 n2109 n1746 p3149 p1114)
  have p222 : m.q 119 < 1 := Classical.byContradiction (fun tmp => c455 m tmp n224)
  have p2482 : m.v 15 = m.v 19 := Classical.byContradiction (fun tmp => c116860 m p3186 tmp n1742 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p291 n67 n1348 n590 n1200 n283 n1115 n1088)
  have n236 : ¬ m.v 14 ≤ m.v 15 := (fun tmp => c478 m p222 tmp)
  have p2484 : m.v 19 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p2482 tmp)
  exact neg_trans p2446 p2484 n236

theorem c126274 (m : Model) : ¬ m.q 231 = 1 → ¬ m.v 31 = m.v 103 → ¬ m.v 12 = m.v 231 → ¬ m.v 11 = m.v 231 → ¬ m.v 11 = m.v 103 → ¬ m.q 679 = 1 → ¬ m.v 11 = m.v 39 → ¬ m.v 23 ≤ m.v 103 → ¬ m.v 15 = m.v 231 → ¬ m.q 103 = 1 → m.q 167 < 1 → ¬ m.v 39 = m.v 95 → ¬ m.v 39 = m.v 87 → ¬ m.v 15 = m.v 92 → ¬ m.v 23 ≤ m.v 95 → ¬ m.v 12 = m.v 31 → ¬ m.v 12 = m.v 95 → ¬ m.v 31 = m.v 92 → m.v 156 ≤ m.v 37 → ¬ m.v 46 = m.v 157 → ¬ m.v 22 = m.v 29 → ¬ m.q 743 = 1 → ¬ m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 84 → m.v 28 ≤ m.v 83 → 1 < m.q 1254 → m.v 22 ≤ m.v 28 → ¬ m.v 22 = m.v 157 → ¬ m.v 30 = m.v 157 → ¬ m.v 39 ≤ m.v 156 → ¬ m.v 39 = m.v 92 → ¬ m.v 21 = m.v 158 → False := by
  intro n424 n1260 n1357 n1468 n2051 n632 n2791 n1108 n1248 n176 p329 n1273 n1125 n2075 n1071 n2803 n2063 n1493 p1673 n1716 n3222 n718 n1078 p1077 p1114 p704 p3149 n2122 n1900 n1746 n1382 n2109
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have p3186 : m.v 23 ≤ m.v 28 := Classical.byContradiction (fun tmp => c126229 m n424 tmp n1716 n3222 p704 n2122 p1673 n1900 n2109 n1746 p3149 p1114)
  have n1474 : ¬ m.v 28 ≤ m.v 95 := (fun tmp => neg_trans p3186 tmp n1071)
  have p1484 : m.v 23 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3186 p1077 tmp)
  have n1363 : ¬ m.v 28 ≤ m.v 103 := (fun tmp => neg_trans p3186 tmp n1108)
  have n1480 : ¬ m.v 28 = m.v 95 := (fun tmp => neg_eq_left tmp n1474)
  have n1229 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans p1484 tmp n340)
  have n1369 : ¬ m.v 28 = m.v 103 := (fun tmp => neg_eq_left tmp n1363)
  have n1234 : ¬ m.v 39 = m.v 84 := (fun tmp => neg_eq_right tmp n1229)
  have p2815 : m.v 15 = m.v 28 := Classical.byContradiction (fun tmp => c107482 m n1480 n1248 n176 n2075 n1260 n718 n1357 n1369 n1273 n1493 tmp n1468 n424 n2063 n2051 n2791 n2803 n1382)
  have n2816 : ¬ m.v 15 ≤ m.v 28 := (fun tmp => c106994 m n1078 n1234 n1125 tmp n632 p3186 p329)
  exact neg_eq_left p2815 n2816

theorem c126275 (m : Model) : ¬ m.v 38 ≤ m.v 92 → m.v 21 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro n1339 p1409 p1086
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => c120784 m tmp p1411)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have n1509 : ¬ m.v 21 ≤ m.v 86 := (fun tmp => c120782 m tmp p1411)
  have n1508 : ¬ m.v 21 = m.v 86 := (fun tmp => neg_eq_left tmp n1509)
  have n1413 : ¬ m.v 29 ≤ m.v 92 := (fun tmp => c125971 m tmp p1409)
  have p1414 : m.v 92 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n1413 tmp)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => c118345 m p1410 tmp)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => c120558 m p1410 tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have p1117 : m.v 37 ≤ m.v 85 := Classical.byContradiction (fun tmp => c119603 m p1080 tmp)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2766 m p1086 tmp)
  have n1076 : ¬ m.v 28 = m.v 84 := (fun tmp => c2762 m tmp p1086)
  have p1081 : m.v 85 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_right p1086 tmp)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_left tmp n1339)
  have p1340 : m.v 92 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1339 tmp)
  have n1376 : ¬ m.v 39 ≤ m.v 92 := (fun tmp => c109672 m n1339 tmp)
  have n2908 : ¬ m.v 311 ≤ m.v 92 := (fun tmp => c109765 m tmp n1339)
  have n1450 : ¬ m.v 30 ≤ m.v 92 := (fun tmp => c119869 m n1339 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119922 m n1339 tmp)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => c119964 m tmp n1339)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => c123262 m p1340 tmp)
  have n1382 : ¬ m.v 39 = m.v 92 := (fun tmp => neg_eq_left tmp n1376)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c120065 m tmp n1376)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => c125921 m tmp n2908)
  have n1894 : ¬ m.v 30 ≤ m.v 157 := (fun tmp => c119315 m tmp n1450)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => c119966 m tmp n1709)
  have n2875 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_right tmp n2871)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c125865 m tmp n2871)
  have p2043 : m.v 156 ≤ m.v 22 := Classical.byContradiction (fun tmp => c123215 m tmp p1710)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have n1900 : ¬ m.v 30 = m.v 157 := (fun tmp => neg_eq_left tmp n1894)
  have n2116 : ¬ m.v 22 ≤ m.v 157 := (fun tmp => c119218 m tmp n1894)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n2122 : ¬ m.v 22 = m.v 157 := (fun tmp => neg_eq_left tmp n2116)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c116855 m tmp n1339 p1409 p1086)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c720 m p345 tmp)
  have n350 : ¬ m.v 46 ≤ m.v 174 := (fun tmp => c728 m p345 tmp)
  have n358 : ¬ m.v 21 ≤ m.v 46 := (fun tmp => c744 m p345 tmp)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have p349 : m.v 174 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total n350 tmp)
  have n1935 : ¬ m.v 55 ≤ m.v 174 := (fun tmp => c109994 m tmp n350)
  have n1972 : ¬ m.v 47 ≤ m.v 174 := (fun tmp => c109962 m tmp n350)
  have n1131 : ¬ m.v 14 ≤ m.v 174 := (fun tmp => c120162 m tmp n350)
  have n1497 : ¬ m.v 10 ≤ m.v 174 := (fun tmp => c120120 m tmp n350)
  have n2091 : ¬ m.v 19 ≤ m.v 174 := (fun tmp => c120174 m tmp n350)
  have n1168 : ¬ m.v 13 ≤ m.v 174 := (fun tmp => c120146 m tmp n350)
  have p357 : m.v 46 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n358 tmp)
  have n1180 : ¬ m.v 21 ≤ m.v 110 := (fun tmp => c118355 m tmp n358)
  have p359 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n360 tmp)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => c118328 m tmp n360)
  have n3322 : ¬ m.v 21 ≤ m.v 38 := (fun tmp => c118333 m tmp n360)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans p1299 tmp n360)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans p1410 tmp n360)
  have n1939 : ¬ m.v 55 = m.v 174 := (fun tmp => neg_eq_left tmp n1935)
  have n1976 : ¬ m.v 47 = m.v 174 := (fun tmp => neg_eq_left tmp n1972)
  have n1136 : ¬ m.v 14 = m.v 174 := (fun tmp => neg_eq_left tmp n1131)
  have n1496 : ¬ m.v 10 = m.v 174 := (fun tmp => neg_eq_left tmp n1497)
  have n2097 : ¬ m.v 19 = m.v 174 := (fun tmp => neg_eq_left tmp n2091)
  have n1173 : ¬ m.v 13 = m.v 174 := (fun tmp => neg_eq_left tmp n1168)
  have n1185 : ¬ m.v 21 = m.v 110 := (fun tmp => neg_eq_left tmp n1180)
  have p1447 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p359 p1410 tmp)
  have p1336 : m.v 22 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p359 p1299 tmp)
  have n3210 : ¬ m.v 21 = m.v 30 := (fun tmp => neg_eq_left tmp n3211)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1299 tmp n3211)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => neg_trans p1410 tmp n3322)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have p2425 : m.v 230 ≤ m.v 84 := Classical.byContradiction (fun tmp => c124949 m p1447 tmp)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c116856 m tmp n1197 n1187 n1446 n1335 p1086)
  have n2778 : ¬ m.v 14 = m.v 28 := (fun tmp => neg_eq_left tmp n2779)
  have n2853 : ¬ m.v 14 ≤ m.v 29 := (fun tmp => c117691 m tmp n2779)
  have p703 : m.q 742 = 1 := Classical.byContradiction (fun tmp => c126265 m tmp n2778 n1339)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c126207 m tmp n2778 n1339 n1345)
  have n1891 : ¬ m.v 14 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n2853)
  have n702 : ¬ m.q 742 < 1 := (fun tmp => c1492 m tmp p703)
  have p706 : m.v 102 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1501 m p703 tmp)
  have p705 : m.v 230 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1502 m p703 tmp)
  have p708 : m.v 94 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1505 m p703 tmp)
  have p710 : m.v 92 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1509 m p703 tmp)
  have p709 : m.v 230 ≤ m.v 92 := Classical.byContradiction (fun tmp => c1510 m p703 tmp)
  have p712 : m.v 94 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1513 m p703 tmp)
  have p714 : m.v 92 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1517 m p703 tmp)
  have p716 : m.v 92 ≤ m.v 94 := Classical.byContradiction (fun tmp => c1521 m p703 tmp)
  have p3149 : m.v 22 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3148 tmp)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => c7804 m p3148 tmp)
  have n1890 : ¬ m.v 14 = m.v 85 := (fun tmp => neg_eq_left tmp n1891)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1493 m n702 tmp)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1495 m n702 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1497 m n702 tmp)
  have p2919 : m.v 102 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103946 m p706 tmp)
  have n2846 : ¬ m.v 230 ≤ m.v 101 := (fun tmp => c122715 m p706 tmp)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => c124167 m tmp p706)
  have p2734 : m.v 102 ≤ m.v 238 := Classical.byContradiction (fun tmp => c122718 m tmp p706)
  have n2932 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => c111856 m tmp p705)
  have p2933 : m.v 230 ≤ m.v 103 := Classical.byContradiction (fun tmp => c114381 m tmp p705)
  have p2824 : m.v 230 ≤ m.v 119 := Classical.byContradiction (fun tmp => c114382 m tmp p705)
  have p2353 : m.v 230 ≤ m.v 86 := Classical.byContradiction (fun tmp => c125049 m tmp p705)
  have n2007 : ¬ m.v 46 ≤ m.v 230 := (fun tmp => c120273 m tmp p705)
  have p3030 : m.v 94 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103811 m p708 tmp)
  have n3547 : ¬ m.v 103 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2932)
  have p856 : m.v 158 ≤ m.v 230 := Classical.byContradiction (fun tmp => c123708 m tmp p708)
  have p2722 : m.v 94 ≤ m.v 302 := Classical.byContradiction (fun tmp => c122188 m tmp p708)
  have n1304 : ¬ m.v 46 ≤ m.v 94 := (fun tmp => neg_trans tmp p708 n2007)
  have p2981 : m.v 92 ≤ m.v 239 := Classical.byContradiction (fun tmp => c110996 m p710 tmp)
  have p3018 : m.v 92 ≤ m.v 247 := Classical.byContradiction (fun tmp => c103725 m p710 tmp)
  have n2982 : ¬ m.v 239 ≤ m.v 92 := (fun tmp => c105568 m tmp p710)
  have n857 : ¬ m.v 230 ≤ m.v 156 := (fun tmp => c121710 m p710 tmp)
  have p2956 : m.v 93 ≤ m.v 230 := Classical.byContradiction (fun tmp => c121860 m tmp p710)
  have p3153 : m.v 92 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p710 p2353 tmp)
  have p3534 : m.v 92 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p710 p2824 tmp)
  have p2217 : m.v 230 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p709 p1414 tmp)
  have p3546 : m.v 94 ≤ m.v 103 := Classical.byContradiction (fun tmp => c111239 m tmp p712)
  have n3498 : ¬ m.v 111 ≤ m.v 92 := (fun tmp => c112148 m tmp p714)
  have p3497 : m.v 92 ≤ m.v 111 := Classical.byContradiction (fun tmp => c110961 m p714 tmp)
  have n3473 : ¬ m.v 102 ≤ m.v 93 := (fun tmp => c121658 m tmp p714)
  have p746 : m.v 93 ≤ m.v 94 := Classical.byContradiction (fun tmp => c121851 m tmp p716)
  have n2634 : ¬ m.v 94 ≤ m.v 157 := (fun tmp => c121645 m tmp p716)
  have p2635 : m.v 157 ≤ m.v 94 := Classical.byContradiction (fun tmp => c123453 m tmp p716)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => c118836 m tmp p3150)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3150 p1336 tmp)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p3150 p359 tmp)
  have n3112 : ¬ m.v 21 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n360)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n1337)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3150 p1447 tmp)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n1448)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1525 m p425 tmp)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have n726 : ¬ m.v 103 ≤ m.v 95 := (fun tmp => c1543 m p425 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have n2883 : ¬ m.v 231 ≤ m.v 101 := (fun tmp => c122719 m p2919 tmp)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => c122721 m p2919 tmp)
  have n3253 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => c122720 m p2919 tmp)
  have n2994 : ¬ m.v 231 ≤ m.v 93 := (fun tmp => neg_trans p2919 tmp n3473)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c104949 m tmp n2846)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => c6773 m tmp p2734)
  have n3364 : ¬ m.v 231 ≤ m.v 157 := (fun tmp => neg_trans p3030 tmp n2634)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => c122189 m p3030 tmp)
  have n3510 : ¬ m.v 103 ≤ m.v 93 := (fun tmp => neg_trans tmp p746 n3547)
  have n1674 : ¬ m.v 46 ≤ m.v 158 := (fun tmp => neg_trans tmp p856 n2007)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => c6747 m tmp p2722)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => neg_trans tmp p2635 n1304)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => c121728 m tmp p2981)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => c121732 m tmp p3018)
  have n2986 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_right tmp n2982)
  have p3509 : m.v 93 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p2956 p2933 tmp)
  have p3151 : m.outer 1254 := Classical.byContradiction (fun tmp => c7773 m p3148 tmp p3153)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => c8721 m tmp p3534)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => c8747 m tmp p3546)
  have n3503 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_right tmp n3498)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => c8631 m tmp p3497)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have n1521 : ¬ m.v 22 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n3223)
  have n1113 : ¬ m.v 28 = m.v 83 := (fun tmp => neg_eq_right tmp n1115)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2741 m p1086 tmp p1077)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p727 : m.v 95 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n726)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have n3006 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => c122309 m tmp n730)
  have n3043 : ¬ m.v 95 ≤ m.v 230 := (fun tmp => neg_trans tmp p709 n730)
  have n2887 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_right tmp n2883)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have n3257 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3253)
  have n2998 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_right tmp n2994)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n3368 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_right tmp n3364)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have n3515 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_right tmp n3510)
  have n1679 : ¬ m.v 46 = m.v 158 := (fun tmp => neg_eq_left tmp n1674)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n3516 : ¬ m.v 157 = m.v 167 := (fun tmp => c8657 m tmp p3509)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => c7776 m p3148 p3151 tmp)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c126224 m tmp n3222 n2097 p349 p357 n1679 n3210 n2109 n346 n1716 n2122 n1900 p734)
  have n1520 : ¬ m.v 22 = m.v 85 := (fun tmp => neg_eq_left tmp n1521)
  have n1082 : ¬ m.v 30 ≤ m.v 86 := (fun tmp => c2742 m p1086 p1079 tmp)
  have n1084 : ¬ m.v 31 ≤ m.v 87 := (fun tmp => c2744 m p1086 p1079 tmp)
  have p868 : m.v 167 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n867)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have p3044 : m.v 230 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p709 p731 tmp)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126097 m n3515 tmp n748 n3503 n2887 n718 n2998 p731 p727 n2986 n2875 n3006 n2801 n2728 n2740 n2813)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c116334 m tmp n3516 n3368 n3257 n866 n3504 n852 n857 n3356 n3245 p734)
  have p3157 : m.v 231 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total n3156 tmp)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => c104637 m tmp n3156)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c921 m n438 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c923 m n438 tmp)
  have p447 : m.v 29 ≤ m.v 238 := Classical.byContradiction (fun tmp => c115996 m tmp n438)
  have p1083 : m.v 86 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total n1082 tmp)
  have p1085 : m.v 87 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n1084 tmp)
  have p2749 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2753 tmp)
  have p2750 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2753 tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have n646 : ¬ m.q 686 = 1 := (fun tmp => c2631 m tmp p703 p838)
  have p2625 : m.v 111 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p2749 p3157 tmp)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have n495 : ¬ m.v 46 ≤ m.v 38 := (fun tmp => c1035 m p441 tmp)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c958 m p364 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n466 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c975 m p364 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have n2170 : ¬ m.v 375 ≤ m.v 29 := (fun tmp => c106653 m tmp p447)
  have n1158 : ¬ m.v 47 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n464)
  have n2626 : ¬ m.v 183 ≤ m.v 111 := (fun tmp => neg_trans tmp p2749 n3156)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have n2663 : ¬ m.v 183 ≤ m.v 110 := (fun tmp => c112235 m p2625 tmp)
  have p3413 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116043 m tmp n3197 n3160 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have p496 : m.v 38 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n495)
  have n478 : ¬ m.v 247 ≤ m.v 30 := (fun tmp => c999 m p380 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have n1230 : ¬ m.v 47 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n466)
  have p469 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n468)
  have n1487 : ¬ m.v 31 ≤ m.v 92 := (fun tmp => neg_trans tmp p1414 n468)
  have n2303 : ¬ m.v 31 ≤ m.v 230 := (fun tmp => neg_trans tmp p2217 n468)
  have n2688 : ¬ m.v 375 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n2170)
  have n1162 : ¬ m.v 47 = m.v 87 := (fun tmp => neg_eq_left tmp n1158)
  have n2614 : ¬ m.v 375 ≤ m.v 87 := (fun tmp => c110248 m tmp n1158)
  have n2629 : ¬ m.v 111 = m.v 183 := (fun tmp => neg_eq_right tmp n2626)
  have n2666 : ¬ m.v 110 = m.v 183 := (fun tmp => neg_eq_right tmp n2663)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => c118910 m tmp p3413)
  have p1845 : m.v 159 ≤ m.v 28 := Classical.byContradiction (fun tmp => c123870 m p3413 tmp)
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n2303)
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c117217 m tmp p3413)
  have p289 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c123867 m tmp p3413)
  have p2067 : m.v 159 ≤ m.v 20 := Classical.byContradiction (fun tmp => c123868 m tmp p3413)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n3043)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p3413 p3044 tmp)
  have p2585 : m.v 159 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3413 p709 tmp)
  have p2807 : m.v 159 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3413 p2425 tmp)
  have p1919 : m.v 159 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p3413 p2217 tmp)
  have n2133 : ¬ m.v 375 ≤ m.v 30 := (fun tmp => c105964 m tmp n478)
  have p485 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n484)
  have n1235 : ¬ m.v 47 = m.v 85 := (fun tmp => neg_eq_left tmp n1230)
  have n1493 : ¬ m.v 31 = m.v 92 := (fun tmp => neg_eq_left tmp n1487)
  have n2691 : ¬ m.v 85 = m.v 375 := (fun tmp => neg_eq_right tmp n2688)
  have n2617 : ¬ m.v 87 = m.v 375 := (fun tmp => neg_eq_right tmp n2614)
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c102563 m tmp n1844)
  have n1841 : ¬ m.v 12 = m.v 87 := (fun tmp => c4596 m tmp p1845)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c591 m tmp n286)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => neg_eq_left tmp n1201)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c597 m tmp p289)
  have n2063 : ¬ m.v 12 = m.v 95 := (fun tmp => c5136 m tmp p2067)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1243 m tmp n592)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1241 m tmp p591)
  have n2581 : ¬ m.v 12 = m.v 23 := (fun tmp => c6396 m tmp p2585)
  have n2803 : ¬ m.v 12 = m.v 31 := (fun tmp => c6936 m tmp p2807)
  have n1915 : ¬ m.v 13 = m.v 87 := (fun tmp => c4776 m tmp p1919)
  have n2651 : ¬ m.v 375 ≤ m.v 86 := (fun tmp => neg_trans tmp p1083 n2133)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => neg_eq_left tmp n1349)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c261 m tmp n130)
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c262 m tmp n130)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c581 m n130 tmp n283)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1235 m n284 tmp n590)
  have n2654 : ¬ m.v 86 = m.v 375 := (fun tmp => neg_eq_right tmp n2651)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c266 m p128 tmp)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c274 m p128 tmp)
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c278 m p128 tmp)
  have n141 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c282 m p128 tmp)
  have n143 : ¬ m.v 11 ≤ m.v 15 := (fun tmp => c286 m p128 tmp)
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c131 m tmp n68)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c602 m p282 tmp)
  have n294 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c606 m p282 tmp)
  have n296 : ¬ m.v 19 ≤ m.v 23 := (fun tmp => c610 m p282 tmp)
  have n600 : ¬ m.v 83 ≤ m.v 95 := (fun tmp => c1258 m p589 tmp)
  have n602 : ¬ m.v 83 ≤ m.v 87 := (fun tmp => c1262 m p589 tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n133 tmp)
  have n2076 : ¬ m.v 15 ≤ m.v 92 := (fun tmp => neg_trans tmp p731 n135)
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => neg_trans tmp p591 n135)
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c101412 m tmp n137)
  have n2890 : ¬ m.v 15 ≤ m.v 29 := (fun tmp => neg_trans tmp p469 n139)
  have p140 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n141 tmp)
  have n2459 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c101400 m tmp n141)
  have n1731 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n141)
  have p142 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_total n143 tmp)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c130 m p66 tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n292 tmp)
  have n3260 : ¬ m.v 23 ≤ m.v 29 := (fun tmp => neg_trans tmp p469 n292)
  have p293 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n294 tmp)
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => neg_trans tmp p1085 n294)
  have p295 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_total n296 tmp)
  have n2471 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => c101991 m tmp n296)
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c103242 m tmp n600)
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => neg_trans tmp p132 n292)
  have n2075 : ¬ m.v 15 = m.v 92 := (fun tmp => neg_eq_left tmp n2076)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => neg_eq_left tmp n1059)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => neg_eq_left tmp n1719)
  have n1928 : ¬ m.v 15 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n2890)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => neg_eq_left tmp n2459)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => neg_eq_left tmp n1731)
  have p79 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c101919 m p142 tmp)
  have p3261 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p469 p291 tmp)
  have p3298 : m.v 30 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p485 p291 tmp)
  have n1558 : ¬ m.v 23 ≤ m.v 85 := (fun tmp => neg_trans tmp p1081 n3260)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => neg_eq_left tmp n1361)
  have p2472 : m.v 23 ≤ m.v 11 := Classical.byContradiction (fun tmp => c102504 m p295 tmp)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => neg_eq_left tmp n2471)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => neg_eq_left tmp n1213)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => neg_eq_left tmp n1071)
  have n1927 : ¬ m.v 15 = m.v 85 := (fun tmp => neg_eq_left tmp n1928)
  have p1559 : m.v 85 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p1081 p3261 tmp)
  have p1596 : m.v 86 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p1083 p3298 tmp)
  have n1557 : ¬ m.v 23 = m.v 85 := (fun tmp => neg_eq_left tmp n1558)
  have p2445 : m.v 14 = m.v 19 := Classical.byContradiction (fun tmp => c126273 m tmp n1339 p1409 p1086)
  have p2447 : m.v 19 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p2445 tmp)
  have n2557 : ¬ m.v 14 ≤ m.v 20 := (fun tmp => c102020 m p2447 tmp)
  have n2631 : ¬ m.v 14 ≤ m.v 21 := (fun tmp => c108401 m p2447 tmp)
  have n1706 : ¬ m.v 14 ≤ m.v 83 := (fun tmp => c102022 m p2447 tmp)
  have n1817 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => c108403 m p2447 tmp)
  have n2372 : ¬ m.v 12 ≤ m.v 19 := (fun tmp => c117270 m p2447 tmp)
  have n2409 : ¬ m.v 13 ≤ m.v 19 := (fun tmp => c117456 m p2447 tmp)
  have n2556 : ¬ m.v 14 = m.v 20 := (fun tmp => neg_eq_left tmp n2557)
  have n2630 : ¬ m.v 14 = m.v 21 := (fun tmp => neg_eq_left tmp n2631)
  have n1632 : ¬ m.v 12 ≤ m.v 83 := (fun tmp => c117631 m tmp n1706)
  have n1816 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1817)
  have n2371 : ¬ m.v 12 = m.v 19 := (fun tmp => neg_eq_left tmp n2372)
  have n2656 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => neg_trans tmp p295 n2409)
  have p1124 : m.v 38 = m.v 86 := Classical.byContradiction (fun tmp => c116972 m tmp n2556 n1446 n1816 n1197)
  have n1631 : ¬ m.v 12 = m.v 83 := (fun tmp => neg_eq_left tmp n1632)
  have p1261 : m.v 20 = m.v 83 := Classical.byContradiction (fun tmp => c116968 m n2371 tmp n1076 n1113 n1631)
  have n2655 : ¬ m.v 13 = m.v 23 := (fun tmp => neg_eq_left tmp n2656)
  have p1120 : m.v 86 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_eq_right p1124 tmp)
  have n1125 : ¬ m.v 39 = m.v 87 := (fun tmp => c2857 m p1124 tmp)
  have p1116 : m.outer 84 := Classical.byContradiction (fun tmp => c2841 m p1124 tmp p1117)
  have p1262 : m.v 20 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1261 tmp)
  have p1263 : m.v 83 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_right p1261 tmp)
  have n1273 : ¬ m.v 39 = m.v 95 := (fun tmp => c3214 m p1261 tmp)
  have n1156 : ¬ m.v 46 ≤ m.v 86 := (fun tmp => neg_trans tmp p1120 n495)
  have p1157 : m.v 86 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_trans p1120 p496 tmp)
  have n1121 : ¬ m.v 39 ≤ m.v 87 := (fun tmp => c2842 m p1124 p1116 tmp)
  have n1472 : ¬ m.v 20 ≤ m.v 87 := (fun tmp => neg_trans p1263 tmp n602)
  have n1161 : ¬ m.v 46 = m.v 86 := (fun tmp => neg_eq_left tmp n1156)
  have n1471 : ¬ m.v 20 = m.v 87 := (fun tmp => neg_eq_left tmp n1472)
  have p1198 : m.v 46 = m.v 85 := Classical.byContradiction (fun tmp => c116973 m tmp n1161 n1173 n1185 n1508 n2630 n646 n1520 n346 n1136 n1496 n1890)
  have p1193 : m.v 46 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1198 tmp)
  have p655 : m.v 110 ≤ m.v 85 := Classical.byContradiction (fun tmp => c122909 m p1193 tmp)
  have n652 : ¬ m.v 85 ≤ m.v 174 := (fun tmp => neg_trans p1193 tmp n350)
  have p651 : m.v 174 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p349 p1193 tmp)
  have p657 : m.v 86 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p1157 p1193 tmp)
  have n3445 : ¬ m.v 23 ≤ m.v 46 := (fun tmp => neg_trans tmp p1193 n1558)
  have n2338 : ¬ m.v 23 ≤ m.v 174 := (fun tmp => neg_trans p1559 tmp n652)
  have n3444 : ¬ m.v 23 = m.v 46 := (fun tmp => neg_eq_left tmp n3445)
  have n2344 : ¬ m.v 23 = m.v 174 := (fun tmp => neg_eq_left tmp n2338)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c116857 m tmp n2344 n3444 p657 p651 p655 p1596 n2654 n2617 n2691 n2666 n2629 p1673 n646 p1114 p3150 p703 n1976 n1939 p359 n346 n2122 n1900 p2043 n1746 n2109)
  have p206 : m.q 111 < 1 := Classical.byContradiction (fun tmp => c423 m tmp n208)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c424 m tmp n208)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c691 m tmp n208)
  have p369 : m.v 175 ≤ m.v 21 := Classical.byContradiction (fun tmp => c116858 m tmp n208)
  have n207 : ¬ m.q 111 = 1 := (fun tmp => c422 m p206 tmp)
  have n213 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c432 m p206 tmp)
  have n215 : ¬ m.v 13 ≤ m.v 111 := (fun tmp => c436 m p206 tmp)
  have n217 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c440 m p206 tmp)
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c361 m tmp n178)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c706 m p329 tmp)
  have n1534 : ¬ m.v 10 ≤ m.v 175 := (fun tmp => c107702 m tmp p369)
  have n1205 : ¬ m.v 13 ≤ m.v 175 := (fun tmp => c108184 m tmp p369)
  have n2251 : ¬ m.v 21 ≤ m.v 167 := (fun tmp => c113827 m tmp p369)
  have p2252 : m.v 167 ≤ m.v 21 := Classical.byContradiction (fun tmp => c113515 m tmp p369)
  have n2868 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans tmp p369 n1300)
  have n1904 : ¬ m.v 10 ≤ m.v 111 := (fun tmp => neg_trans p79 tmp n213)
  have n2126 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => neg_trans p142 tmp n213)
  have n1244 : ¬ m.v 15 ≤ m.v 231 := (fun tmp => neg_trans tmp p2750 n213)
  have n2237 : ¬ m.v 12 ≤ m.v 111 := (fun tmp => c117441 m tmp n215)
  have n2644 : ¬ m.v 10 ≤ m.v 47 := (fun tmp => neg_trans p79 tmp n217)
  have n176 : ¬ m.q 103 = 1 := (fun tmp => c358 m p175 tmp)
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c364 m p175 tmp)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n340 tmp)
  have n2792 : ¬ m.v 11 ≤ m.v 39 := (fun tmp => neg_trans p2472 tmp n340)
  have n1533 : ¬ m.v 10 = m.v 175 := (fun tmp => neg_eq_left tmp n1534)
  have n1210 : ¬ m.v 13 = m.v 175 := (fun tmp => neg_eq_left tmp n1205)
  have n638 : ¬ m.v 84 ≤ m.v 167 := (fun tmp => neg_trans p1410 tmp n2251)
  have p2055 : m.v 167 ≤ m.v 19 := Classical.byContradiction (fun tmp => c113444 m p2252 tmp)
  have p637 : m.v 167 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p2252 p1410 tmp)
  have n1903 : ¬ m.v 10 = m.v 111 := (fun tmp => neg_eq_left tmp n1904)
  have n1462 : ¬ m.v 11 ≤ m.v 231 := (fun tmp => neg_trans tmp p2750 n2126)
  have n1248 : ¬ m.v 15 = m.v 231 := (fun tmp => neg_eq_left tmp n1244)
  have n1351 : ¬ m.v 12 ≤ m.v 231 := (fun tmp => neg_trans tmp p2750 n2237)
  have n2643 : ¬ m.v 10 = m.v 47 := (fun tmp => neg_eq_left tmp n2644)
  have n1108 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans p339 tmp n180)
  have n2791 : ¬ m.v 11 = m.v 39 := (fun tmp => neg_eq_left tmp n2792)
  have n632 : ¬ m.q 679 = 1 := (fun tmp => c1349 m tmp n638)
  have n2051 : ¬ m.v 11 = m.v 103 := (fun tmp => c5110 m tmp p2055)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1347 m tmp p637)
  have n1468 : ¬ m.v 11 = m.v 231 := (fun tmp => neg_eq_left tmp n1462)
  have n1357 : ¬ m.v 12 = m.v 231 := (fun tmp => neg_eq_left tmp n1351)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1331 m n331 tmp n632)
  have n640 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c1352 m p631 tmp)
  have n644 : ¬ m.v 84 ≤ m.v 87 := (fun tmp => c1360 m p631 tmp)
  have n1256 : ¬ m.v 31 ≤ m.v 103 := (fun tmp => neg_trans p1085 tmp n640)
  have n1546 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => neg_trans p1411 tmp n644)
  have n1260 : ¬ m.v 31 = m.v 103 := (fun tmp => neg_eq_left tmp n1256)
  have n1545 : ¬ m.v 21 = m.v 87 := (fun tmp => neg_eq_left tmp n1546)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c126274 m tmp n1260 n1357 n1468 n2051 n632 n2791 n1108 n1248 n176 p329 n1273 n1125 n2075 n1071 n2803 n2063 n1493 p1673 n1716 n3222 n718 n1078 p1077 p1114 p704 p3149 n2122 n1900 n1746 n1382 n2109)
  have p427 : m.v 39 ≤ m.v 231 := Classical.byContradiction (fun tmp => c893 m p424 tmp)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => c894 m p424 tmp)
  have p434 : m.v 39 ≤ m.v 28 := Classical.byContradiction (fun tmp => c910 m p424 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c2547 m tmp p424 p838)
  have p1742 : m.v 15 = m.v 83 := Classical.byContradiction (fun tmp => c126272 m p424 n1471 p1262 tmp n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p293 n67 p140 n292 n139 n1348 n2581 n590 n1200 n283 n1841 p2749 p838 p868 n1084 n720 n1078 p1077 n1115 p3113 p1114 p1409 n1088)
  have p1404 : m.v 39 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p427 p2750 tmp)
  have p1405 : m.v 111 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p2749 p426 tmp)
  have n3359 : ¬ m.v 21 ≤ m.v 39 := (fun tmp => neg_trans tmp p434 n3112)
  have p1744 : m.v 83 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p1742 tmp)
  have n667 : ¬ m.v 111 ≤ m.v 87 := (fun tmp => neg_trans p1404 tmp n1121)
  have n1145 : ¬ m.v 23 ≤ m.v 111 := (fun tmp => neg_trans tmp p1405 n340)
  have n1217 : ¬ m.v 21 ≤ m.v 111 := (fun tmp => neg_trans tmp p1405 n3359)
  have n2668 : ¬ m.v 15 ≤ m.v 21 := (fun tmp => neg_trans p1744 tmp n1300)
  have n1133 : ¬ m.v 15 ≤ m.v 175 := (fun tmp => neg_trans p1744 tmp n2868)
  have n660 : ¬ m.q 687 = 1 := (fun tmp => c1418 m tmp n667)
  have n1149 : ¬ m.v 23 = m.v 111 := (fun tmp => neg_eq_left tmp n1145)
  have n1222 : ¬ m.v 21 = m.v 111 := (fun tmp => neg_eq_left tmp n1217)
  have n2667 : ¬ m.v 15 = m.v 21 := (fun tmp => neg_eq_left tmp n2668)
  have n1137 : ¬ m.v 15 = m.v 175 := (fun tmp => neg_eq_left tmp n1133)
  exact c107480 m n1545 n1903 n67 n1557 n1162 n207 n1927 n362 n1137 n1210 n2643 n2655 n1149 n1533 n1915 n1222 n660 n2667 n1235


end RectangularCircumradii.Signed.GPEight
