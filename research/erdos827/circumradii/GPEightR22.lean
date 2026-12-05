import GPEightR21

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c126276 (m : Model) : m.q 231 = 1 → ¬ m.v 14 ≤ m.v 28 → ¬ m.q 742 = 1 → False := by
  intro p424 n2779 n703
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c116865 m tmp n703)
  have n706 : ¬ m.v 102 ≤ m.v 230 := (fun tmp => c1500 m p702 tmp)
  have n2823 : ¬ m.v 119 ≤ m.v 230 := (fun tmp => c111646 m tmp n706)
  have n2827 : ¬ m.v 119 = m.v 230 := (fun tmp => neg_eq_left tmp n2823)
  have n716 : ¬ m.v 92 ≤ m.v 94 := (fun tmp => c1520 m p702 tmp)
  have p715 : m.v 94 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n716 tmp)
  have n423 : ¬ m.q 231 < 1 := (fun tmp => c886 m tmp p424)
  have p427 : m.v 39 ≤ m.v 231 := Classical.byContradiction (fun tmp => c893 m p424 tmp)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => c894 m p424 tmp)
  have p431 : m.v 28 ≤ m.v 231 := Classical.byContradiction (fun tmp => c901 m p424 tmp)
  have p435 : m.v 28 ≤ m.v 39 := Classical.byContradiction (fun tmp => c909 m p424 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c887 m n423 tmp)
  have p1996 : m.v 39 ≤ m.v 239 := Classical.byContradiction (fun tmp => c103050 m p427 tmp)
  have p2033 : m.v 39 ≤ m.v 247 := Classical.byContradiction (fun tmp => c103051 m p427 tmp)
  have n2920 : ¬ m.v 231 ≤ m.v 102 := (fun tmp => c120088 m tmp p427)
  have p2047 : m.v 231 ≤ m.v 55 := Classical.byContradiction (fun tmp => c114401 m tmp p426)
  have n724 : ¬ m.v 231 ≤ m.v 92 := (fun tmp => c102745 m p431 tmp)
  have p2278 : m.v 28 ≤ m.v 247 := Classical.byContradiction (fun tmp => c102748 m p431 tmp)
  have p2130 : m.v 28 ≤ m.v 303 := Classical.byContradiction (fun tmp => c102749 m p431 tmp)
  have n3031 : ¬ m.v 231 ≤ m.v 94 := (fun tmp => c118924 m tmp p431)
  have p3532 : m.v 28 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p431 p2047 tmp)
  have n1376 : ¬ m.v 39 ≤ m.v 92 := (fun tmp => c102705 m p435 tmp)
  have p3544 : m.v 30 ≤ m.v 39 := Classical.byContradiction (fun tmp => c119235 m tmp p435)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1525 m p425 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1530 m p425 tmp)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have n722 : ¬ m.v 231 ≤ m.v 95 := (fun tmp => c1535 m p425 tmp)
  have n726 : ¬ m.v 103 ≤ m.v 95 := (fun tmp => c1543 m p425 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c120092 m tmp p1996)
  have p2808 : m.v 101 ≤ m.v 239 := Classical.byContradiction (fun tmp => c122412 m tmp p1996)
  have n3019 : ¬ m.v 247 ≤ m.v 92 := (fun tmp => neg_trans p2033 tmp n1376)
  have n2924 : ¬ m.v 102 = m.v 231 := (fun tmp => neg_eq_right tmp n2920)
  have n2908 : ¬ m.v 311 ≤ m.v 92 := (fun tmp => c105287 m tmp n724)
  have n769 : ¬ m.v 247 ≤ m.v 94 := (fun tmp => c118957 m tmp p2278)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c118969 m tmp p2130)
  have p2796 : m.v 93 ≤ m.v 303 := Classical.byContradiction (fun tmp => c121766 m tmp p2130)
  have n3035 : ¬ m.v 94 = m.v 231 := (fun tmp => neg_eq_right tmp n3031)
  have n3540 : ¬ m.v 92 = m.v 119 := (fun tmp => c8715 m tmp p3532)
  have n3552 : ¬ m.v 94 = m.v 103 := (fun tmp => c8741 m tmp p3544)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have n760 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c1619 m p456 tmp)
  have n2737 : ¬ m.v 239 ≤ m.v 103 := (fun tmp => c105190 m tmp n720)
  have n2774 : ¬ m.v 247 ≤ m.v 103 := (fun tmp => c105224 m tmp n720)
  have n2725 : ¬ m.v 303 ≤ m.v 95 := (fun tmp => c105256 m tmp n722)
  have n2762 : ¬ m.v 311 ≤ m.v 95 := (fun tmp => c105289 m tmp n722)
  have p727 : m.v 95 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n726)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n2814 : ¬ m.v 102 = m.v 247 := (fun tmp => c6953 m tmp p2808)
  have n3023 : ¬ m.v 92 = m.v 247 := (fun tmp => neg_eq_right tmp n3019)
  have n2912 : ¬ m.v 92 = m.v 311 := (fun tmp => neg_eq_right tmp n2908)
  have n763 : ¬ m.q 759 = 1 := (fun tmp => c1642 m tmp n769)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n2802 : ¬ m.v 94 = m.v 311 := (fun tmp => c6927 m tmp p2796)
  have p761 : m.v 93 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n760)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_right tmp n2737)
  have n2777 : ¬ m.v 103 = m.v 247 := (fun tmp => neg_eq_right tmp n2774)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_right tmp n2725)
  have n2765 : ¬ m.v 95 = m.v 311 := (fun tmp => neg_eq_right tmp n2762)
  have p776 : m.v 94 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p715 p731 tmp)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126099 m tmp p761 n748 n2740 p425 n2801 n2813 n2728)
  have p2790 : m.v 119 = m.v 231 := Classical.byContradiction (fun tmp => c126214 m p727 tmp n2924 n703 n2827 p776 n2779 n3540 n3023 n2802 n2765 n2777 n763 n2814 n2912 n3035 n718 n3552)
  have p2750 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2753 tmp)
  have p2786 : m.v 119 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2790 tmp)
  exact c112480 m p2786 p2750

theorem c126277 (m : Model) : 1 < m.q 743 → ¬ m.v 14 ≤ m.v 28 → ¬ m.q 742 = 1 → False := by
  intro p425 n2779 n703
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c116865 m tmp n703)
  have n706 : ¬ m.v 102 ≤ m.v 230 := (fun tmp => c1500 m p702 tmp)
  have n2823 : ¬ m.v 119 ≤ m.v 230 := (fun tmp => c111646 m tmp n706)
  have n2827 : ¬ m.v 119 = m.v 230 := (fun tmp => neg_eq_left tmp n2823)
  have n716 : ¬ m.v 92 ≤ m.v 94 := (fun tmp => c1520 m p702 tmp)
  have p715 : m.v 94 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n716 tmp)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1525 m p425 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1530 m p425 tmp)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have n722 : ¬ m.v 231 ≤ m.v 95 := (fun tmp => c1535 m p425 tmp)
  have n724 : ¬ m.v 231 ≤ m.v 92 := (fun tmp => c1539 m p425 tmp)
  have n726 : ¬ m.v 103 ≤ m.v 95 := (fun tmp => c1543 m p425 tmp)
  have n728 : ¬ m.v 103 ≤ m.v 92 := (fun tmp => c1547 m p425 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p472 : 1 < m.q 759 := Classical.byContradiction (fun tmp => c1598 m p456 tmp)
  have n750 : ¬ m.v 239 ≤ m.v 111 := (fun tmp => c1599 m p456 tmp)
  have n754 : ¬ m.v 239 ≤ m.v 93 := (fun tmp => c1607 m p456 tmp)
  have n760 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c1619 m p456 tmp)
  have n2737 : ¬ m.v 239 ≤ m.v 103 := (fun tmp => c105190 m tmp n720)
  have n2774 : ¬ m.v 247 ≤ m.v 103 := (fun tmp => c105224 m tmp n720)
  have n2920 : ¬ m.v 231 ≤ m.v 102 := (fun tmp => c114409 m tmp n720)
  have n2725 : ¬ m.v 303 ≤ m.v 95 := (fun tmp => c105256 m tmp n722)
  have n2762 : ¬ m.v 311 ≤ m.v 95 := (fun tmp => c105289 m tmp n722)
  have n3019 : ¬ m.v 247 ≤ m.v 92 := (fun tmp => c105219 m tmp n724)
  have n2908 : ¬ m.v 311 ≤ m.v 92 := (fun tmp => c105287 m tmp n724)
  have n3031 : ¬ m.v 231 ≤ m.v 94 := (fun tmp => neg_trans tmp p715 n724)
  have p727 : m.v 95 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n726)
  have n3535 : ¬ m.v 119 ≤ m.v 92 := (fun tmp => c111813 m tmp n728)
  have n3547 : ¬ m.v 103 ≤ m.v 94 := (fun tmp => neg_trans tmp p715 n728)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have n763 : ¬ m.q 759 = 1 := (fun tmp => c1625 m p472 tmp)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c114495 m tmp n750)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c105685 m tmp n754)
  have p761 : m.v 93 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n760)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_right tmp n2737)
  have n2777 : ¬ m.v 103 = m.v 247 := (fun tmp => neg_eq_right tmp n2774)
  have n2811 : ¬ m.v 247 ≤ m.v 102 := (fun tmp => c114646 m tmp n2774)
  have n2924 : ¬ m.v 102 = m.v 231 := (fun tmp => neg_eq_right tmp n2920)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_right tmp n2725)
  have n2765 : ¬ m.v 95 = m.v 311 := (fun tmp => neg_eq_right tmp n2762)
  have n3023 : ¬ m.v 92 = m.v 247 := (fun tmp => neg_eq_right tmp n3019)
  have n2912 : ¬ m.v 92 = m.v 311 := (fun tmp => neg_eq_right tmp n2908)
  have n2799 : ¬ m.v 311 ≤ m.v 94 := (fun tmp => neg_trans tmp p715 n2908)
  have n3035 : ¬ m.v 94 = m.v 231 := (fun tmp => neg_eq_right tmp n3031)
  have n3540 : ¬ m.v 92 = m.v 119 := (fun tmp => neg_eq_right tmp n3535)
  have n3552 : ¬ m.v 94 = m.v 103 := (fun tmp => neg_eq_right tmp n3547)
  have p776 : m.v 94 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p715 p731 tmp)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126099 m tmp p761 n748 n2740 p425 n2801 n2813 n2728)
  have n2814 : ¬ m.v 102 = m.v 247 := (fun tmp => neg_eq_right tmp n2811)
  have n2802 : ¬ m.v 94 = m.v 311 := (fun tmp => neg_eq_right tmp n2799)
  have p2790 : m.v 119 = m.v 231 := Classical.byContradiction (fun tmp => c126214 m p727 tmp n2924 n703 n2827 p776 n2779 n3540 n3023 n2802 n2765 n2777 n763 n2814 n2912 n3035 n718 n3552)
  have p2750 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2753 tmp)
  have p2786 : m.v 119 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2790 tmp)
  exact c112480 m p2786 p2750

theorem c126281 (m : Model) : ¬ m.v 231 ≤ m.v 156 → ¬ 1 < m.q 1255 → False := by
  intro n871 n719
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1860 m tmp n871)
  have p872 : m.v 156 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n871)
  have p865 : m.q 1255 < 1 := Classical.byContradiction (fun tmp => c1843 m n719 tmp n866)
  exact c1858 m p865 p872

theorem c126282 (m : Model) : m.v 21 = m.v 28 → m.v 21 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro p3111 p1409 p1086
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1409 tmp)
  have p3112 : m.v 21 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3111 tmp)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p3111 tmp)
  have p1078 : m.v 84 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_trans p1411 p3112 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3113 p1410 tmp)
  exact c106973 m p1086 p1078 p1077

theorem c126283 (m : Model) : m.v 37 ≤ m.v 157 → ¬ m.v 13 = m.v 28 → ¬ m.v 29 = m.v 92 → ¬ m.v 13 = m.v 92 → False := by
  intro p1635 n2741 n1419 n2001
  have n1303 : ¬ m.v 92 ≤ m.v 37 := (fun tmp => c121579 m p1635 tmp)
  have n1266 : ¬ m.v 93 ≤ m.v 37 := (fun tmp => c121775 m p1635 tmp)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => neg_eq_right tmp n1303)
  have n1271 : ¬ m.v 37 = m.v 93 := (fun tmp => neg_eq_right tmp n1266)
  exact c116975 m n1271 n1308 n2001 n2741 n1419

theorem c126284 (m : Model) : ¬ m.v 83 ≤ m.v 13 → ¬ m.v 30 = m.v 83 → ¬ m.v 30 = m.v 86 → False := by
  intro n1670 n1187 n1087
  have n2410 : ¬ m.v 19 ≤ m.v 13 := (fun tmp => c103228 m tmp n1670)
  have p2445 : m.v 14 = m.v 19 := Classical.byContradiction (fun tmp => c126267 m n1670 tmp n1087 n1187)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c118012 m tmp n2410)
  exact neg_eq_right p2445 n2447

theorem c126285 (m : Model) : m.v 37 = m.v 156 → m.v 83 ≤ m.v 13 → m.v 159 ≤ m.v 31 → False := by
  intro p1678 p1670 p285
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_right p1678 tmp)
  have n1677 : ¬ m.v 159 ≤ m.v 47 := (fun tmp => c106972 m p1678 tmp p1670)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  exact c123776 m n1677 p1640

theorem c126286 (m : Model) : m.q 1253 = 1 → m.v 157 ≤ m.v 37 → m.v 159 ≤ m.v 31 → ¬ m.v 22 = m.v 156 → m.v 38 ≤ m.v 92 → ¬ m.v 30 = m.v 86 → False := by
  intro p838 p1636 p285 n2048 p1339 n1087
  have n714 : ¬ m.v 92 ≤ m.v 102 := (fun tmp => c119906 m p1339 tmp)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1517 m tmp n714)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c116865 m tmp n703)
  have n716 : ¬ m.v 92 ≤ m.v 94 := (fun tmp => c1520 m p702 tmp)
  have n2547 : ¬ m.v 92 ≤ m.v 158 := (fun tmp => c121676 m tmp n716)
  have n2553 : ¬ m.v 92 = m.v 158 := (fun tmp => neg_eq_left tmp n2547)
  have n712 : ¬ m.v 94 ≤ m.v 102 := (fun tmp => c1512 m p702 tmp)
  have n2364 : ¬ m.v 94 ≤ m.v 166 := (fun tmp => c122160 m tmp n712)
  have n2369 : ¬ m.v 94 = m.v 166 := (fun tmp => neg_eq_left tmp n2364)
  have n706 : ¬ m.v 102 ≤ m.v 230 := (fun tmp => c1500 m p702 tmp)
  have n2352 : ¬ m.v 86 ≤ m.v 230 := (fun tmp => c122674 m tmp n706)
  have n2357 : ¬ m.v 86 = m.v 230 := (fun tmp => neg_eq_left tmp n2352)
  have n708 : ¬ m.v 94 ≤ m.v 230 := (fun tmp => c1504 m p702 tmp)
  have n2969 : ¬ m.v 94 ≤ m.v 229 := (fun tmp => c122181 m tmp n708)
  have p705 : m.v 230 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total n706 tmp)
  have n710 : ¬ m.v 92 ≤ m.v 230 := (fun tmp => c119908 m p1339 tmp)
  have n2535 : ¬ m.v 83 ≤ m.v 230 := (fun tmp => c121603 m tmp n710)
  have n2541 : ¬ m.v 83 = m.v 230 := (fun tmp => neg_eq_left tmp n2535)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c120819 m tmp p1339)
  have n2424 : ¬ m.v 84 ≤ m.v 230 := (fun tmp => c120946 m tmp n1192)
  have n2430 : ¬ m.v 84 = m.v 230 := (fun tmp => neg_eq_left tmp n2424)
  have n2436 : ¬ m.v 92 ≤ m.v 166 := (fun tmp => c119907 m tmp p1339)
  have n2442 : ¬ m.v 92 = m.v 166 := (fun tmp => neg_eq_left tmp n2436)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p842 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1793 m p838 tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p848 : m.v 156 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1805 m p838 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => c123533 m tmp p842)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119927 m tmp p844)
  have n2449 : ¬ m.v 102 ≤ m.v 156 := (fun tmp => c122706 m tmp p844)
  have n2560 : ¬ m.v 94 ≤ m.v 156 := (fun tmp => neg_trans tmp p844 n2969)
  have n2782 : ¬ m.v 86 ≤ m.v 156 := (fun tmp => c121365 m tmp p848)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => c126259 m tmp p2452 n1087)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n2455 : ¬ m.v 102 = m.v 156 := (fun tmp => neg_eq_left tmp n2449)
  have n2566 : ¬ m.v 94 = m.v 156 := (fun tmp => neg_eq_left tmp n2560)
  have n2788 : ¬ m.v 86 = m.v 156 := (fun tmp => neg_eq_left tmp n2782)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  exact c126212 m n2455 n703 n2788 n2553 n1715 n2541 p705 n2369 n1642 p704 n2566 n2442 n2048 n2357 n1826 n2430

theorem c126287 (m : Model) : ¬ m.v 83 ≤ m.v 13 → ¬ m.v 30 = m.v 86 → False := by
  intro n1670 n1087
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120589 m n1670 tmp)
  have p1187 : m.v 30 = m.v 83 := Classical.byContradiction (fun tmp => c126284 m n1670 tmp n1087)
  exact neg_eq_right p1187 n1189

theorem c126288 (m : Model) : m.v 37 = m.v 156 → m.v 83 ≤ m.v 13 → False := by
  intro p1678 p1670
  have p1672 : m.v 37 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_eq_left p1678 tmp)
  have n285 : ¬ m.v 159 ≤ m.v 31 := (fun tmp => c126285 m p1678 p1670 tmp)
  have n848 : ¬ m.v 156 ≤ m.v 165 := (fun tmp => c119707 m p1672 tmp)
  have p286 : m.v 31 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n285)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c1805 m tmp n848)
  have n282 : ¬ m.q 159 < 1 := (fun tmp => c590 m tmp p286)
  have p284 : 1 < m.q 671 := Classical.byContradiction (fun tmp => c585 m n282 tmp)
  have p177 : 1 < m.q 167 := Classical.byContradiction (fun tmp => c587 m n282 tmp)
  have p331 : 1 < m.q 679 := Classical.byContradiction (fun tmp => c1240 m p284 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c692 m p177 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1336 m p331 tmp)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c752 m p208 tmp)
  exact c126102 m n838 n361 p425

theorem c126289 (m : Model) : 1 < m.q 167 → False := by
  intro p177
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c692 m p177 tmp)
  have n333 : ¬ m.v 167 ≤ m.v 39 := (fun tmp => c693 m p177 tmp)
  have n335 : ¬ m.v 167 ≤ m.v 23 := (fun tmp => c697 m p177 tmp)
  have n337 : ¬ m.v 167 ≤ m.v 20 := (fun tmp => c701 m p177 tmp)
  have n343 : ¬ m.v 23 ≤ m.v 20 := (fun tmp => c713 m p177 tmp)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c753 m p208 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have n369 : ¬ m.v 175 ≤ m.v 21 := (fun tmp => c769 m p208 tmp)
  have n375 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c781 m p208 tmp)
  have n1775 : ¬ m.v 175 ≤ m.v 39 := (fun tmp => c113520 m tmp n333)
  have n1812 : ¬ m.v 183 ≤ m.v 39 := (fun tmp => c113550 m tmp n333)
  have n1921 : ¬ m.v 167 ≤ m.v 37 := (fun tmp => c124257 m tmp n333)
  have n1763 : ¬ m.v 303 ≤ m.v 23 := (fun tmp => c113605 m tmp n335)
  have n1800 : ¬ m.v 311 ≤ m.v 23 := (fun tmp => c113626 m tmp n335)
  have n1946 : ¬ m.v 311 ≤ m.v 20 := (fun tmp => c113624 m tmp n337)
  have p344 : m.v 20 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n343)
  have n2264 : ¬ m.v 23 ≤ m.v 165 := (fun tmp => c118783 m tmp n343)
  have n3371 : ¬ m.v 23 ≤ m.v 37 := (fun tmp => c118710 m tmp n343)
  have n2301 : ¬ m.v 23 ≤ m.v 166 := (fun tmp => c118805 m tmp n343)
  have n378 : ¬ m.q 183 = 1 := (fun tmp => c787 m p224 tmp)
  have n1847 : ¬ m.v 175 ≤ m.v 37 := (fun tmp => c124567 m tmp n365)
  have n1835 : ¬ m.v 303 ≤ m.v 21 := (fun tmp => c114012 m tmp n369)
  have p376 : m.v 21 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n375)
  have n1778 : ¬ m.v 39 = m.v 175 := (fun tmp => neg_eq_right tmp n1775)
  have n1815 : ¬ m.v 39 = m.v 183 := (fun tmp => neg_eq_right tmp n1812)
  have n1849 : ¬ m.v 183 ≤ m.v 38 := (fun tmp => c114112 m tmp n1812)
  have n1925 : ¬ m.v 37 = m.v 167 := (fun tmp => neg_eq_right tmp n1921)
  have n1766 : ¬ m.v 23 = m.v 303 := (fun tmp => neg_eq_right tmp n1763)
  have n1803 : ¬ m.v 23 = m.v 311 := (fun tmp => neg_eq_right tmp n1800)
  have n1837 : ¬ m.v 311 ≤ m.v 22 := (fun tmp => c125896 m tmp n1946)
  have p392 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => c118507 m tmp p344)
  have n2270 : ¬ m.v 23 = m.v 165 := (fun tmp => neg_eq_left tmp n2264)
  have n3370 : ¬ m.v 23 = m.v 37 := (fun tmp => neg_eq_left tmp n3371)
  have n2307 : ¬ m.v 23 = m.v 166 := (fun tmp => neg_eq_left tmp n2301)
  have n1851 : ¬ m.v 37 = m.v 175 := (fun tmp => neg_eq_right tmp n1847)
  have n1839 : ¬ m.v 21 = m.v 303 := (fun tmp => neg_eq_right tmp n1835)
  have n1852 : ¬ m.v 38 = m.v 183 := (fun tmp => neg_eq_right tmp n1849)
  have p1840 : m.v 22 = m.v 311 := Classical.byContradiction (fun tmp => c126147 m n1925 p177 n1852 n1815 n2270 n3370 n2307 n1803 n1851 n1778 p392 n1766 tmp p376 n378 n362 n1839)
  exact neg_eq_right p1840 n1837

theorem c126290 (m : Model) : ¬ m.q 103 < 1 → False := by
  intro n175
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c126289 m tmp)
  exact c359 m n175 n177

theorem c126291 (m : Model) : 1 < m.q 103 → False := by
  intro p131
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c126289 m tmp)
  exact c360 m p131 n177

theorem c126292 (m : Model) : ¬ m.q 159 < 1 → False := by
  intro n282
  have n177 : ¬ 1 < m.q 167 := (fun tmp => c126289 m tmp)
  exact c587 m n282 n177

theorem c126294 (m : Model) : m.q 103 = 1 → False := by
  intro p176
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c126290 m tmp)
  exact c358 m p175 p176

theorem c126295 (m : Model) : m.v 39 ≤ m.v 103 → False := by
  intro p180
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c126290 m tmp)
  exact c364 m p175 p180

theorem c126297 (m : Model) : m.v 12 ≤ m.v 103 → False := by
  intro p184
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c126290 m tmp)
  exact c372 m p175 p184

theorem c126298 (m : Model) : m.v 15 ≤ m.v 39 → False := by
  intro p186
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c126290 m tmp)
  exact c376 m p175 p186

theorem c126299 (m : Model) : m.v 12 ≤ m.v 39 → False := by
  intro p188
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c126290 m tmp)
  exact c380 m p175 p188

theorem c126300 (m : Model) : m.v 12 ≤ m.v 15 → False := by
  intro p190
  have p175 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c126290 m tmp)
  exact c384 m p175 p190

theorem c126301 (m : Model) : ¬ m.q 95 < 1 → False := by
  intro n128
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c126291 m tmp)
  exact c263 m n128 n131

theorem c126302 (m : Model) : 1 < m.q 95 → False := by
  intro p68
  have n131 : ¬ 1 < m.q 103 := (fun tmp => c126291 m tmp)
  exact c264 m p68 n131

theorem c126303 (m : Model) : m.q 159 = 1 → False := by
  intro p283
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c584 m p282 p283

theorem c126304 (m : Model) : m.v 31 ≤ m.v 159 → False := by
  intro p286
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c590 m p282 p286

theorem c126305 (m : Model) : m.v 23 ≤ m.v 159 → False := by
  intro p288
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c594 m p282 p288

theorem c126306 (m : Model) : m.v 19 ≤ m.v 159 → False := by
  intro p290
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c598 m p282 p290

theorem c126307 (m : Model) : m.v 23 ≤ m.v 31 → False := by
  intro p292
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c602 m p282 p292

theorem c126308 (m : Model) : m.v 19 ≤ m.v 31 → False := by
  intro p294
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c606 m p282 p294

theorem c126309 (m : Model) : m.v 19 ≤ m.v 23 → False := by
  intro p296
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c126292 m tmp)
  exact c610 m p282 p296

theorem c126310 (m : Model) : ¬ m.v 103 ≤ m.v 39 → False := by
  intro n179
  have n180 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c126295 m tmp)
  exact neg_total n180 n179

theorem c126315 (m : Model) : m.v 10 ≤ m.v 103 → False := by
  intro p1830
  have n184 : ¬ m.v 12 ≤ m.v 103 := (fun tmp => c126297 m tmp)
  exact c101665 m p1830 n184

theorem c126317 (m : Model) : ¬ m.v 39 ≤ m.v 15 → False := by
  intro n185
  have n186 : ¬ m.v 15 ≤ m.v 39 := (fun tmp => c126298 m tmp)
  exact neg_total n186 n185

theorem c126320 (m : Model) : ¬ m.v 39 ≤ m.v 12 → False := by
  intro n187
  have n188 : ¬ m.v 12 ≤ m.v 39 := (fun tmp => c126299 m tmp)
  exact neg_total n188 n187

theorem c126321 (m : Model) : m.v 10 ≤ m.v 39 → False := by
  intro p2570
  have n188 : ¬ m.v 12 ≤ m.v 39 := (fun tmp => c126299 m tmp)
  exact c101653 m p2570 n188

theorem c126323 (m : Model) : ¬ m.v 15 ≤ m.v 12 → False := by
  intro n189
  have n190 : ¬ m.v 12 ≤ m.v 15 := (fun tmp => c126300 m tmp)
  exact neg_total n190 n189

theorem c126324 (m : Model) : m.v 10 ≤ m.v 15 → False := by
  intro p80
  have n190 : ¬ m.v 12 ≤ m.v 15 := (fun tmp => c126300 m tmp)
  exact c101644 m p80 n190

theorem c126326 (m : Model) : m.v 31 ≤ m.v 95 → False := by
  intro p133
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c126301 m tmp)
  exact c266 m p128 p133

theorem c126328 (m : Model) : m.v 11 ≤ m.v 95 → False := by
  intro p137
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c126301 m tmp)
  exact c274 m p128 p137

theorem c126329 (m : Model) : m.v 15 ≤ m.v 31 → False := by
  intro p139
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c126301 m tmp)
  exact c278 m p128 p139

theorem c126331 (m : Model) : ¬ m.q 87 < 1 → False := by
  intro n66
  have n68 : ¬ 1 < m.q 95 := (fun tmp => c126302 m tmp)
  exact c131 m n66 n68

theorem c126333 (m : Model) : ¬ m.v 159 ≤ m.v 31 → False := by
  intro n285
  have n286 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c126304 m tmp)
  exact neg_total n286 n285

theorem c126335 (m : Model) : ¬ m.v 159 ≤ m.v 23 → False := by
  intro n287
  have n288 : ¬ m.v 23 ≤ m.v 159 := (fun tmp => c126305 m tmp)
  exact neg_total n288 n287

theorem c126338 (m : Model) : m.v 10 ≤ m.v 159 → False := by
  intro p1349
  have n290 : ¬ m.v 19 ≤ m.v 159 := (fun tmp => c126306 m tmp)
  exact c101979 m p1349 n290

theorem c126339 (m : Model) : m.v 11 ≤ m.v 159 → False := by
  intro p1201
  have n290 : ¬ m.v 19 ≤ m.v 159 := (fun tmp => c126306 m tmp)
  exact c102009 m p1201 n290

theorem c126340 (m : Model) : ¬ m.v 31 ≤ m.v 23 → False := by
  intro n291
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c126307 m tmp)
  exact neg_total n292 n291

theorem c126341 (m : Model) : ¬ m.v 31 ≤ m.v 19 → False := by
  intro n293
  have n294 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c126308 m tmp)
  exact neg_total n294 n293

theorem c126342 (m : Model) : m.v 10 ≤ m.v 31 → False := by
  intro p2459
  have n294 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c126308 m tmp)
  exact c101964 m p2459 n294

theorem c126343 (m : Model) : ¬ m.v 23 ≤ m.v 19 → False := by
  intro n295
  have n296 : ¬ m.v 19 ≤ m.v 23 := (fun tmp => c126309 m tmp)
  exact neg_total n296 n295

theorem c126345 (m : Model) : m.v 11 ≤ m.v 23 → False := by
  intro p2471
  have n296 : ¬ m.v 19 ≤ m.v 23 := (fun tmp => c126309 m tmp)
  exact c101991 m p2471 n296

theorem c126352 (m : Model) : m.v 10 = m.v 103 → False := by
  intro p1829
  have n1830 : ¬ m.v 10 ≤ m.v 103 := (fun tmp => c126315 m tmp)
  exact neg_eq_left p1829 n1830

theorem c126359 (m : Model) : ¬ m.v 39 ≤ m.v 11 → False := by
  intro n2793
  have p187 : m.v 39 ≤ m.v 12 := Classical.byContradiction (fun tmp => c126320 m tmp)
  exact c103015 m p187 n2793

theorem c126360 (m : Model) : m.v 10 = m.v 39 → False := by
  intro p2569
  have n2570 : ¬ m.v 10 ≤ m.v 39 := (fun tmp => c126321 m tmp)
  exact neg_eq_left p2569 n2570

theorem c126363 (m : Model) : ¬ m.v 15 ≤ m.v 11 → False := by
  intro n142
  have p189 : m.v 15 ≤ m.v 12 := Classical.byContradiction (fun tmp => c126323 m tmp)
  exact c101921 m p189 n142

theorem c126366 (m : Model) : m.q 87 = 1 → False := by
  intro p67
  have n80 : ¬ m.v 10 ≤ m.v 15 := (fun tmp => c126324 m tmp)
  exact c155 m p67 n80

theorem c126367 (m : Model) : ¬ m.v 95 ≤ m.v 31 → False := by
  intro n132
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c126326 m tmp)
  exact neg_total n133 n132

theorem c126370 (m : Model) : m.v 10 ≤ m.v 95 → False := by
  intro p1719
  have n137 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c126328 m tmp)
  exact c101412 m p1719 n137

theorem c126372 (m : Model) : m.v 15 ≤ m.v 159 → False := by
  intro p1059
  have n139 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c126329 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  exact neg_trans p1059 p285 n139

theorem c126374 (m : Model) : m.v 23 ≤ m.v 87 → False := by
  intro p70
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c126331 m tmp)
  exact c134 m p66 p70

theorem c126375 (m : Model) : m.v 15 ≤ m.v 87 → False := by
  intro p72
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c126331 m tmp)
  exact c138 m p66 p72

theorem c126377 (m : Model) : m.v 15 ≤ m.v 23 → False := by
  intro p76
  have p66 : m.q 87 < 1 := Classical.byContradiction (fun tmp => c126331 m tmp)
  exact c146 m p66 p76

theorem c126378 (m : Model) : ¬ m.v 158 ≤ m.v 31 → False := by
  intro n1969
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  exact c112832 m n1969 p285

theorem c126384 (m : Model) : m.v 10 = m.v 159 → False := by
  intro p1348
  have n1349 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c126338 m tmp)
  exact neg_eq_left p1348 n1349

theorem c126385 (m : Model) : m.v 11 = m.v 159 → False := by
  intro p1200
  have n1201 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c126339 m tmp)
  exact neg_eq_left p1200 n1201

theorem c126386 (m : Model) : m.v 23 ≤ m.v 95 → False := by
  intro p1071
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c126326 m tmp)
  exact neg_trans p291 p1071 n133

theorem c126387 (m : Model) : ¬ m.v 95 ≤ m.v 23 → False := by
  intro n1072
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have p132 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126367 m tmp)
  exact neg_trans p132 p291 n1072

theorem c126389 (m : Model) : m.v 19 ≤ m.v 95 → False := by
  intro p1213
  have p293 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126341 m tmp)
  have n133 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c126326 m tmp)
  exact neg_trans p293 p1213 n133

theorem c126390 (m : Model) : m.v 10 = m.v 31 → False := by
  intro p2458
  have n2459 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c126342 m tmp)
  exact neg_eq_left p2458 n2459

theorem c126393 (m : Model) : m.v 19 ≤ m.v 87 → False := by
  intro p1361
  have p295 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126343 m tmp)
  have n70 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c126374 m tmp)
  exact neg_trans p295 p1361 n70

theorem c126394 (m : Model) : m.v 11 = m.v 23 → False := by
  intro p2470
  have n2471 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => c126345 m tmp)
  exact neg_eq_left p2470 n2471

theorem c126396 (m : Model) : m.v 11 ≤ m.v 87 → False := by
  intro p1731
  have p142 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c126363 m tmp)
  have n72 : ¬ m.v 15 ≤ m.v 87 := (fun tmp => c126375 m tmp)
  exact neg_trans p142 p1731 n72

theorem c126402 (m : Model) : m.v 10 = m.v 95 → False := by
  intro p1718
  have n1719 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c126370 m tmp)
  exact neg_eq_left p1718 n1719

theorem c126404 (m : Model) : m.v 15 = m.v 159 → False := by
  intro p1063
  have n1059 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => c126372 m tmp)
  exact neg_eq_left p1063 n1059

theorem c126407 (m : Model) : m.v 12 ≤ m.v 87 → False := by
  intro p1842
  have n72 : ¬ m.v 15 ≤ m.v 87 := (fun tmp => c126375 m tmp)
  have p189 : m.v 15 ≤ m.v 12 := Classical.byContradiction (fun tmp => c126323 m tmp)
  exact neg_trans p189 p1842 n72

theorem c126409 (m : Model) : ¬ m.v 23 ≤ m.v 15 → False := by
  intro n75
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c126377 m tmp)
  exact neg_total n76 n75

theorem c126410 (m : Model) : m.v 12 ≤ m.v 23 → False := by
  intro p2582
  have n76 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c126377 m tmp)
  have p189 : m.v 15 ≤ m.v 12 := Classical.byContradiction (fun tmp => c126323 m tmp)
  exact neg_trans p189 p2582 n76

theorem c126411 (m : Model) : m.v 23 = m.v 95 → False := by
  intro p1075
  have n1071 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c126386 m tmp)
  exact neg_eq_left p1075 n1071

theorem c126412 (m : Model) : m.v 19 = m.v 95 → False := by
  intro p1212
  have n1213 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c126389 m tmp)
  exact neg_eq_left p1212 n1213

theorem c126413 (m : Model) : m.v 19 = m.v 87 → False := by
  intro p1360
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c126393 m tmp)
  exact neg_eq_left p1360 n1361

theorem c126414 (m : Model) : ¬ m.v 87 ≤ m.v 19 → False := by
  intro n1362
  have n1361 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c126393 m tmp)
  exact neg_total n1361 n1362

theorem c126415 (m : Model) : m.v 11 = m.v 87 → False := by
  intro p1730
  have n1731 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => c126396 m tmp)
  exact neg_eq_left p1730 n1731

theorem c126418 (m : Model) : m.v 12 = m.v 87 → False := by
  intro p1841
  have n1842 : ¬ m.v 12 ≤ m.v 87 := (fun tmp => c126407 m tmp)
  exact neg_eq_left p1841 n1842

theorem c126420 (m : Model) : m.v 12 = m.v 23 → False := by
  intro p2581
  have n2582 : ¬ m.v 12 ≤ m.v 23 := (fun tmp => c126410 m tmp)
  exact neg_eq_left p2581 n2582

theorem c126421 (m : Model) : m.q 1253 = 1 → m.v 38 ≤ m.v 92 → ¬ m.v 30 = m.v 86 → False := by
  intro p838 p1339 n1087
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p842 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1793 m p838 tmp)
  have p848 : m.v 156 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1805 m p838 tmp)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123529 m tmp p842)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c118600 m tmp p848)
  have p2048 : m.v 22 = m.v 156 := Classical.byContradiction (fun tmp => c126286 m p838 p1636 p285 tmp p1339 n1087)
  exact neg_eq_left p2048 n2042

theorem c126422 (m : Model) : m.v 21 = m.v 84 → m.v 29 = m.v 85 → False := by
  intro p1409 p1086
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c126288 m tmp p1670)
  have p1633 : m.v 83 ≤ m.v 12 := Classical.byContradiction (fun tmp => c120539 m tmp p1670)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => c126001 m tmp n1160 n1123)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => c125958 m tmp n1160 n1123)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p1409 tmp)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => c3572 m p1409 tmp)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c108099 m tmp p1411)
  have p1781 : m.v 84 ≤ m.v 13 := Classical.byContradiction (fun tmp => c110504 m tmp p1411)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => c120783 m tmp p1411)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have p1339 : m.v 38 ≤ m.v 92 := Classical.byContradiction (fun tmp => c126275 m tmp p1409 p1086)
  have n714 : ¬ m.v 92 ≤ m.v 102 := (fun tmp => c119906 m p1339 tmp)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c120819 m tmp p1339)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1517 m tmp n714)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c116865 m tmp n703)
  have n716 : ¬ m.v 92 ≤ m.v 94 := (fun tmp => c1520 m p702 tmp)
  have p715 : m.v 94 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n716 tmp)
  have p2548 : m.v 158 ≤ m.v 92 := Classical.byContradiction (fun tmp => c123697 m tmp p715)
  have n3111 : ¬ m.v 21 = m.v 28 := (fun tmp => c126282 m tmp p1409 p1086)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126421 m tmp p1339 n1087)
  have p1641 : m.v 37 = m.v 157 := Classical.byContradiction (fun tmp => c116983 m n838 tmp n1789 n2011 n3111 n1678)
  have p1635 : m.v 37 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_eq_left p1641 tmp)
  have n1638 : ¬ m.v 158 ≤ m.v 38 := (fun tmp => c106957 m p1641 p1633 tmp)
  have n1303 : ¬ m.v 92 ≤ m.v 37 := (fun tmp => c121579 m p1635 tmp)
  have n1266 : ¬ m.v 93 ≤ m.v 37 := (fun tmp => c121775 m p1635 tmp)
  have p2741 : m.v 13 = m.v 28 := Classical.byContradiction (fun tmp => c126283 m p1635 tmp n1419 n2001)
  have n1268 : ¬ m.v 94 ≤ m.v 38 := (fun tmp => c123692 m n1638 tmp)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => c123670 m n1638 tmp)
  have n1340 : ¬ m.v 92 ≤ m.v 38 := (fun tmp => neg_trans p2548 tmp n1638)
  have n1308 : ¬ m.v 37 = m.v 92 := (fun tmp => neg_eq_right tmp n1303)
  have n1271 : ¬ m.v 37 = m.v 93 := (fun tmp => neg_eq_right tmp n1266)
  have p2742 : m.v 13 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p2741 tmp)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116848 m p2741 p1086 tmp)
  have n1272 : ¬ m.v 38 = m.v 94 := (fun tmp => neg_eq_right tmp n1268)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_right tmp n1340)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => c125966 m n1271 n1308 n1160 n1779 tmp n2001 n1123)
  have p1078 : m.v 84 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_trans p1781 p2742 tmp)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c126193 m tmp n1124 n1197 n1345 n1272 n703)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c117457 m tmp p2520)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  exact c126209 m n1705 n1124 n2445 p1086 p1339 p1078 n2558

theorem c126426 (m : Model) : ¬ m.v 103 ≤ m.v 47 → False := by
  intro n1418
  have p179 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => c126310 m tmp)
  exact c122764 m n1418 p179

theorem c126429 (m : Model) : m.v 37 = m.v 157 → m.v 38 ≤ m.v 92 → m.v 29 = m.v 85 → False := by
  intro p1641 p1339 p1086
  have n714 : ¬ m.v 92 ≤ m.v 102 := (fun tmp => c119906 m p1339 tmp)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1517 m tmp n714)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c116865 m tmp n703)
  have n716 : ¬ m.v 92 ≤ m.v 94 := (fun tmp => c1520 m p702 tmp)
  have p715 : m.v 94 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n716 tmp)
  have p2548 : m.v 158 ≤ m.v 92 := Classical.byContradiction (fun tmp => c123697 m tmp p715)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c120819 m tmp p1339)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c126422 m tmp p1086)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2519 tmp)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101859 m p2520 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c117457 m tmp p2520)
  have p1633 : m.v 83 ≤ m.v 12 := Classical.byContradiction (fun tmp => c120539 m tmp p1670)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_right p1641 tmp)
  have n1638 : ¬ m.v 158 ≤ m.v 38 := (fun tmp => c106957 m p1641 p1633 tmp)
  have p1712 : m.v 157 ≤ m.v 46 := Classical.byContradiction (fun tmp => c123384 m tmp p1636)
  have p1637 : m.v 38 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_total tmp n1638)
  have n860 : ¬ m.v 158 ≤ m.v 166 := (fun tmp => c123737 m n1638 tmp)
  have n1268 : ¬ m.v 94 ≤ m.v 38 := (fun tmp => c123692 m n1638 tmp)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => c123670 m n1638 tmp)
  have n1340 : ¬ m.v 92 ≤ m.v 38 := (fun tmp => neg_trans p2548 tmp n1638)
  have p855 : m.v 230 ≤ m.v 158 := Classical.byContradiction (fun tmp => c124995 m p1637 tmp)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1833 m tmp n860)
  have n1272 : ¬ m.v 38 = m.v 94 := (fun tmp => neg_eq_right tmp n1268)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1345 : ¬ m.v 38 = m.v 92 := (fun tmp => neg_eq_right tmp n1340)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1823 m tmp p855)
  have p851 : m.q 1254 < 1 := Classical.byContradiction (fun tmp => c1811 m n704 tmp n852)
  have n864 : ¬ m.v 156 ≤ m.v 158 := (fun tmp => c1840 m p851 tmp)
  have p863 : m.v 158 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n864 tmp)
  have p1709 : m.v 38 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p1637 p863 tmp)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => c115937 m tmp p1712 p1709)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => c126209 m n1705 n1124 n2445 p1086 p1339 tmp n2558)
  have p1187 : m.v 30 = m.v 83 := Classical.byContradiction (fun tmp => c126192 m n1272 p863 n1124 n1087 n2445 n1197 tmp n1705 n1345)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have p1189 : m.v 83 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_eq_right p1187 tmp)
  exact c120593 m p1189 n1115

theorem c126430 (m : Model) : m.v 84 ≤ m.v 22 → m.v 21 ≤ m.v 84 → ¬ m.v 84 ≤ m.v 21 → False := by
  intro p1448 p1410 n1411
  have p360 : m.v 21 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p1410 p1448 tmp)
  have n359 : ¬ m.v 22 ≤ m.v 21 := (fun tmp => neg_trans p1448 tmp n1411)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c748 m tmp p360)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c750 m tmp n359)
  exact c116863 m n345 n346

theorem c126431 (m : Model) : ¬ m.v 84 ≤ m.v 28 → m.v 38 ≤ m.v 92 → ¬ m.q 1253 = 1 → m.v 29 = m.v 85 → False := by
  intro n1078 p1339 n838 p1086
  have p293 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126341 m tmp)
  have p1362 : m.v 87 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126414 m tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c126303 m tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c126422 m tmp p1086)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have p2522 : m.outer 677 := Classical.byContradiction (fun tmp => c116926 m tmp p2519)
  have n2523 : ¬ m.v 93 ≤ m.v 156 := (fun tmp => c6242 m p2519 p2522 tmp)
  have n2745 : ¬ m.v 85 ≤ m.v 156 := (fun tmp => c121829 m tmp n2523)
  have n2751 : ¬ m.v 85 = m.v 156 := (fun tmp => neg_eq_left tmp n2745)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126213 m n838 tmp)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have n2529 : ¬ m.v 93 = m.v 156 := (fun tmp => c6272 m p2519 tmp)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c126288 m tmp p1670)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => c111118 m tmp n2523)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => c125958 m tmp n1160 n1123)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => c126429 m tmp p1339 p1086)
  have p3111 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c116983 m n838 n1641 n1789 n2011 tmp n1678)
  have n3121 : ¬ m.v 85 = m.v 92 := (fun tmp => c7712 m p3111 tmp)
  have p2376 : m.v 157 ≤ m.v 101 := Classical.byContradiction (fun tmp => c126033 m tmp n2529 n838 p849 n3121 n2751)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => c123499 m tmp p2376)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => c126259 m tmp p2452 n1087)
  have p1712 : m.v 157 ≤ m.v 46 := Classical.byContradiction (fun tmp => c123496 m tmp p2376)
  have n3123 : ¬ m.v 175 = m.v 231 := (fun tmp => c7714 m p3111 tmp)
  have p3112 : m.v 21 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3111 tmp)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c120819 m tmp p1339)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n714 : ¬ m.v 92 ≤ m.v 102 := (fun tmp => c119906 m p1339 tmp)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1517 m tmp n714)
  have n840 : ¬ m.v 165 ≤ m.v 229 := (fun tmp => c1788 m p837 tmp)
  have p839 : m.v 229 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n840 tmp)
  have p3155 : m.v 229 ≤ m.v 174 := Classical.byContradiction (fun tmp => c124880 m tmp p839)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2519 tmp)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101859 m p2520 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c117457 m tmp p2520)
  have n2556 : ¬ m.v 14 = m.v 20 := (fun tmp => neg_eq_right tmp n2558)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1078)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have n1411 : ¬ m.v 84 ≤ m.v 21 := (fun tmp => neg_trans tmp p3112 n1078)
  have p1410 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3112 p1077 tmp)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2741 m p1086 tmp p1077)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1084 : ¬ m.v 31 ≤ m.v 87 := (fun tmp => c2744 m p1086 p1079 tmp)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p1085 : m.v 87 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n1084 tmp)
  have n1817 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => c125964 m tmp n2445 n1087 n1187)
  have n1816 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1817)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => neg_trans tmp p1077 n1817)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c126276 m tmp n2779 n703)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c126277 m tmp n2779 n703)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c888 m tmp n425)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1335 m tmp n425)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n429 : ¬ m.v 31 ≤ m.v 231 := (fun tmp => c896 m p423 tmp)
  have n431 : ¬ m.v 28 ≤ m.v 231 := (fun tmp => c900 m p423 tmp)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c689 m tmp n332)
  have n636 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c1344 m p631 tmp)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n427 tmp)
  have n1614 : ¬ m.v 23 ≤ m.v 231 := (fun tmp => neg_trans p291 tmp n429)
  have n1832 : ¬ m.v 19 ≤ m.v 231 := (fun tmp => neg_trans p293 tmp n429)
  have n1721 : ¬ m.v 20 ≤ m.v 231 := (fun tmp => c102688 m tmp n431)
  have p432 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n433 tmp)
  have n3162 : ¬ m.v 19 ≤ m.v 39 := (fun tmp => neg_trans p293 tmp n433)
  have p434 : m.v 39 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n435 tmp)
  have n3174 : ¬ m.v 20 ≤ m.v 31 := (fun tmp => c102669 m tmp n437)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => neg_trans tmp p285 n437)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have n2054 : ¬ m.v 19 ≤ m.v 167 := (fun tmp => neg_trans p1362 tmp n636)
  have n1626 : ¬ m.v 31 ≤ m.v 167 := (fun tmp => neg_trans p1085 tmp n636)
  have n1618 : ¬ m.v 23 = m.v 231 := (fun tmp => neg_eq_left tmp n1614)
  have n1838 : ¬ m.v 19 = m.v 231 := (fun tmp => neg_eq_left tmp n1832)
  have n1727 : ¬ m.v 20 = m.v 231 := (fun tmp => neg_eq_left tmp n1721)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p432 p291 tmp)
  have n3161 : ¬ m.v 19 = m.v 39 := (fun tmp => neg_eq_left tmp n3162)
  have n1733 : ¬ m.v 28 ≤ m.v 167 := (fun tmp => neg_trans p434 tmp n334)
  have n3173 : ¬ m.v 20 = m.v 31 := (fun tmp => neg_eq_left tmp n3174)
  have n2066 : ¬ m.v 20 ≤ m.v 159 := (fun tmp => neg_trans tmp p285 n3174)
  have n1850 : ¬ m.v 28 = m.v 159 := (fun tmp => neg_eq_left tmp n1844)
  have n2060 : ¬ m.v 19 = m.v 167 := (fun tmp => neg_eq_left tmp n2054)
  have n1630 : ¬ m.v 31 = m.v 167 := (fun tmp => neg_eq_left tmp n1626)
  have n1739 : ¬ m.v 28 = m.v 167 := (fun tmp => neg_eq_left tmp n1733)
  have n2072 : ¬ m.v 20 = m.v 159 := (fun tmp => neg_eq_left tmp n2066)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => c126430 m tmp p1410 n1411)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c120831 m n1448 tmp)
  have p1124 : m.v 38 = m.v 86 := Classical.byContradiction (fun tmp => c116972 m tmp n2556 n1446 n1816 n1197)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p1120 : m.v 86 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_eq_right p1124 tmp)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c116970 m tmp n2445 n1335 n1187 n1087)
  have n1637 : ¬ m.v 38 ≤ m.v 158 := (fun tmp => c121287 m tmp p1120)
  have p3152 : m.v 86 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p1120 p1339 tmp)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => c4292 m p1705 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c115937 m p1705 p1712 tmp)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => neg_eq_left tmp n1637)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => c115933 m tmp p3152 p3155)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => c119966 m tmp n1709)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c119840 m tmp n1709)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have p852 : m.q 1254 = 1 := Classical.byContradiction (fun tmp => c116984 m tmp n1642 n3148 n1715 n1826 n2048)
  have p858 : m.v 156 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1829 m p852 tmp)
  have p862 : m.v 156 ≤ m.v 166 := Classical.byContradiction (fun tmp => c1837 m p852 tmp)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => c105603 m tmp p858)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => c113921 m tmp p862)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => neg_eq_right tmp n3500)
  exact c115958 m p852 n850 n840 n838 n2072 n1850 n330 n1630 n1618 n1739 n2060 p339 n3173 n283 n3161 n1727 n1838 n3123 p432 p426 n424 n3356 n3245 n3504

theorem c126432 (m : Model) : m.v 38 ≤ m.v 92 → ¬ m.q 1253 = 1 → m.v 29 = m.v 85 → False := by
  intro p1339 n838 p1086
  have p1418 : m.v 103 ≤ m.v 47 := Classical.byContradiction (fun tmp => c126426 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126213 m n838 tmp)
  have n840 : ¬ m.v 165 ≤ m.v 229 := (fun tmp => c1788 m p837 tmp)
  have n3265 : ¬ m.v 167 ≤ m.v 229 := (fun tmp => c113162 m tmp n840)
  have n3270 : ¬ m.v 167 = m.v 229 := (fun tmp => neg_eq_left tmp n3265)
  have n3191 : ¬ m.v 175 ≤ m.v 229 := (fun tmp => c113193 m tmp n840)
  have n3196 : ¬ m.v 175 = m.v 229 := (fun tmp => neg_eq_left tmp n3191)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have n848 : ¬ m.v 156 ≤ m.v 165 := (fun tmp => c1804 m p837 tmp)
  have p847 : m.v 165 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n848 tmp)
  have n844 : ¬ m.v 156 ≤ m.v 229 := (fun tmp => c1796 m p837 tmp)
  have p843 : m.v 229 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n844 tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c126422 m tmp p1086)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have p2522 : m.outer 677 := Classical.byContradiction (fun tmp => c116926 m tmp p2519)
  have n2523 : ¬ m.v 93 ≤ m.v 156 := (fun tmp => c6242 m p2519 p2522 tmp)
  have n2745 : ¬ m.v 85 ≤ m.v 156 := (fun tmp => c121829 m tmp n2523)
  have n2751 : ¬ m.v 85 = m.v 156 := (fun tmp => neg_eq_left tmp n2745)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => c111118 m tmp n2523)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2519 tmp)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c117457 m tmp p2520)
  have n2529 : ¬ m.v 93 = m.v 156 := (fun tmp => c6272 m p2519 tmp)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c126288 m tmp p1670)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => c125958 m tmp n1160 n1123)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c120819 m tmp p1339)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => c126429 m tmp p1339 p1086)
  have p3111 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c116983 m n838 n1641 n1789 n2011 tmp n1678)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p3111 tmp)
  have n3121 : ¬ m.v 85 = m.v 92 := (fun tmp => c7712 m p3111 tmp)
  have n3123 : ¬ m.v 175 = m.v 231 := (fun tmp => c7714 m p3111 tmp)
  have p2376 : m.v 157 ≤ m.v 101 := Classical.byContradiction (fun tmp => c126033 m tmp n2529 n838 p849 n3121 n2751)
  have n3167 : ¬ m.v 303 ≤ m.v 157 := (fun tmp => c114956 m tmp p2376)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123495 m p2376 tmp)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => c123499 m tmp p2376)
  have n3171 : ¬ m.v 157 = m.v 303 := (fun tmp => neg_eq_right tmp n3167)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => c126259 m tmp p2452 n1087)
  have p1078 : m.v 84 ≤ m.v 28 := Classical.byContradiction (fun tmp => c126431 m tmp p1339 n838 p1086)
  have n1077 : ¬ m.v 28 ≤ m.v 84 := (fun tmp => c106973 m p1086 p1078 tmp)
  have n1079 : ¬ m.outer 83 := (fun tmp => c2740 m p1086 tmp p1078)
  have n1410 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans p3113 tmp n1077)
  have n1083 : ¬ m.v 86 ≤ m.v 30 := (fun tmp => c2743 m p1086 n1079 tmp)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => c126177 m p1418 tmp n1410 n1123 p1670)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => c121285 m n1083 tmp)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c121295 m tmp n1083)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n1672 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119636 m tmp n1672)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c119582 m tmp n1672)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => c119749 m tmp n1672)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => c123211 m tmp p1673)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have p1446 : m.v 22 = m.v 84 := Classical.byContradiction (fun tmp => c125967 m n1124 n2558 n1187 n1197 tmp n1087)
  have n3095 : ¬ m.v 303 ≤ m.v 159 := (fun tmp => c125884 m tmp p1640)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  have p1447 : m.v 22 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1446 tmp)
  have p1448 : m.v 84 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p1446 tmp)
  have n3098 : ¬ m.v 159 = m.v 303 := (fun tmp => neg_eq_right tmp n3095)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => c116854 m tmp p1447 p1448 p1086)
  have n851 : ¬ m.q 1254 < 1 := (fun tmp => c126203 m tmp n3148 n2048 n1715 n1826 p1710)
  have p852 : m.q 1254 = 1 := Classical.byContradiction (fun tmp => c116984 m tmp n1642 n3148 n1715 n1826 n2048)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1815 m n851 tmp)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1817 m n851 tmp)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1821 m p852 tmp)
  have p858 : m.v 156 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1829 m p852 tmp)
  have p862 : m.v 156 ≤ m.v 166 := Classical.byContradiction (fun tmp => c1837 m p852 tmp)
  have p749 : 1 < m.q 1263 := Classical.byContradiction (fun tmp => c1880 m p734 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c1857 m p719 tmp)
  have n875 : ¬ m.v 167 ≤ m.v 156 := (fun tmp => c1865 m p719 tmp)
  have n877 : ¬ m.v 159 ≤ m.v 156 := (fun tmp => c1869 m p719 tmp)
  have n3216 : ¬ m.v 230 ≤ m.v 165 := (fun tmp => c124230 m tmp p854)
  have p3104 : m.v 166 ≤ m.v 238 := Classical.byContradiction (fun tmp => c124231 m tmp p854)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => c105603 m tmp p858)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => c113921 m tmp p862)
  have n894 : ¬ m.q 1263 = 1 := (fun tmp => c1907 m p749 tmp)
  have n3253 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => c114421 m tmp n867)
  have n3364 : ¬ m.v 231 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n871)
  have n3512 : ¬ m.v 167 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n875)
  have n3376 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => neg_trans tmp p843 n877)
  have n3524 : ¬ m.v 159 ≤ m.v 165 := (fun tmp => neg_trans tmp p847 n877)
  have n3179 : ¬ m.v 239 ≤ m.v 165 := (fun tmp => c104957 m tmp n3216)
  have n3110 : ¬ m.v 167 = m.v 239 := (fun tmp => c7673 m tmp p3104)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => neg_eq_right tmp n3500)
  have n3257 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3253)
  have n3368 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_right tmp n3364)
  have n3516 : ¬ m.v 157 = m.v 167 := (fun tmp => neg_eq_right tmp n3512)
  have n3381 : ¬ m.v 159 = m.v 229 := (fun tmp => neg_eq_left tmp n3376)
  have n3529 : ¬ m.v 159 = m.v 165 := (fun tmp => neg_eq_left tmp n3524)
  have n3183 : ¬ m.v 165 = m.v 239 := (fun tmp => neg_eq_right tmp n3179)
  exact c107507 m n3123 n3529 n3270 n3245 n3381 n894 n3098 n3171 n3183 n3196 n3110 n838 n3257 n3356 n3368 n3504 n3516 n866

theorem c126433 (m : Model) : m.v 175 = m.v 231 → ¬ m.q 1253 = 1 → m.v 29 = m.v 85 → False := by
  intro p3123 n838 p1086
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126213 m n838 tmp)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c126422 m tmp p1086)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have p2522 : m.outer 677 := Classical.byContradiction (fun tmp => c116926 m tmp p2519)
  have n2523 : ¬ m.v 93 ≤ m.v 156 := (fun tmp => c6242 m p2519 p2522 tmp)
  have n2745 : ¬ m.v 85 ≤ m.v 156 := (fun tmp => c121829 m tmp n2523)
  have n2751 : ¬ m.v 85 = m.v 156 := (fun tmp => neg_eq_left tmp n2745)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => c111118 m tmp n2523)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have n2529 : ¬ m.v 93 = m.v 156 := (fun tmp => c6272 m p2519 tmp)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c126288 m tmp p1670)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => c125958 m tmp n1160 n1123)
  have n3111 : ¬ m.v 21 = m.v 28 := (fun tmp => c7714 m tmp p3123)
  have n3121 : ¬ m.v 85 = m.v 92 := (fun tmp => c7716 m tmp p3123)
  have p1641 : m.v 37 = m.v 157 := Classical.byContradiction (fun tmp => c116983 m n838 tmp n1789 n2011 n3111 n1678)
  have p2376 : m.v 157 ≤ m.v 101 := Classical.byContradiction (fun tmp => c126033 m tmp n2529 n838 p849 n3121 n2751)
  have p1635 : m.v 37 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_eq_left p1641 tmp)
  exact c119713 m p1635 p2376

theorem c126436 (m : Model) : m.q 1254 < 1 → ¬ m.v 38 ≤ m.v 92 → False := by
  intro p851 n1339
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119922 m n1339 tmp)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c119840 m tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n1450 : ¬ m.v 30 ≤ m.v 92 := (fun tmp => c119869 m n1339 tmp)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119306 m n1450 tmp)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have p1340 : m.v 92 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total n1339 tmp)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => c123262 m p1340 tmp)
  have n704 : ¬ 1 < m.q 1254 := (fun tmp => c1812 m tmp p851)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c126203 m p851 tmp n2048 n1715 n1826 p1710)
  have p702 : m.q 742 < 1 := Classical.byContradiction (fun tmp => c1493 m tmp n704)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have n703 : ¬ m.q 742 = 1 := (fun tmp => c1492 m p702 tmp)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c117687 m tmp p3150)
  have p2778 : m.v 14 = m.v 28 := Classical.byContradiction (fun tmp => c126265 m n703 tmp n1339)
  exact neg_eq_left p2778 n2779

theorem c126437 (m : Model) : ¬ m.q 1253 = 1 → m.v 29 = m.v 85 → False := by
  intro n838 p1086
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126213 m n838 tmp)
  have n840 : ¬ m.v 165 ≤ m.v 229 := (fun tmp => c1788 m p837 tmp)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have n3191 : ¬ m.v 175 ≤ m.v 229 := (fun tmp => c113193 m tmp n840)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have n3196 : ¬ m.v 175 = m.v 229 := (fun tmp => neg_eq_left tmp n3191)
  have n1339 : ¬ m.v 38 ≤ m.v 92 := (fun tmp => c126432 m tmp n838 p1086)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119922 m n1339 tmp)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => c119966 m tmp n1709)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have n3123 : ¬ m.v 175 = m.v 231 := (fun tmp => c126433 m tmp n838 p1086)
  have n851 : ¬ m.q 1254 < 1 := (fun tmp => c126436 m tmp n1339)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1815 m n851 tmp)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1817 m n851 tmp)
  have n881 : ¬ m.v 238 ≤ m.v 174 := (fun tmp => c1881 m p734 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c1857 m p719 tmp)
  have n875 : ¬ m.v 167 ≤ m.v 156 := (fun tmp => c1865 m p719 tmp)
  have p882 : m.v 174 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n881)
  have n3253 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => c114421 m tmp n867)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => c105193 m tmp n871)
  have n3364 : ¬ m.v 231 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n871)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => c113533 m n875 tmp)
  have n3512 : ¬ m.v 167 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n875)
  have n3257 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3253)
  have n3368 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_right tmp n3364)
  have n3516 : ¬ m.v 157 = m.v 167 := (fun tmp => neg_eq_right tmp n3512)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => neg_eq_right tmp n3500)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  exact c115898 m n840 n3123 n838 n3516 n3368 n3257 n3504 n3245 n3356 n866 n3196 p882

theorem c126439 (m : Model) : m.v 28 ≤ m.v 21 → ¬ m.v 84 ≤ m.v 28 → m.v 29 = m.v 85 → False := by
  intro p3113 n1078 p1086
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have n190 : ¬ m.v 12 ≤ m.v 15 := (fun tmp => c126300 m tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have p2793 : m.v 39 ≤ m.v 11 := Classical.byContradiction (fun tmp => c126359 m tmp)
  have n292 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c126307 m tmp)
  have p185 : m.v 39 ≤ m.v 15 := Classical.byContradiction (fun tmp => c126317 m tmp)
  have p187 : m.v 39 ≤ m.v 12 := Classical.byContradiction (fun tmp => c126320 m tmp)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => c126402 m tmp)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => c126415 m tmp)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => c126413 m tmp)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => c126390 m tmp)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => c126384 m tmp)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => c126411 m tmp)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => c126412 m tmp)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => c126385 m tmp)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => c126404 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c126303 m tmp)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => c126394 m tmp)
  have p75 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c126409 m tmp)
  have n2581 : ¬ m.v 12 = m.v 23 := (fun tmp => c126420 m tmp)
  have n1829 : ¬ m.v 10 = m.v 103 := (fun tmp => c126352 m tmp)
  have n176 : ¬ m.q 103 = 1 := (fun tmp => c126294 m tmp)
  have n2569 : ¬ m.v 10 = m.v 39 := (fun tmp => c126360 m tmp)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c126366 m tmp)
  have n1841 : ¬ m.v 12 = m.v 87 := (fun tmp => c126418 m tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1632 : ¬ m.v 12 ≤ m.v 83 := (fun tmp => c117322 m tmp p1670)
  have n1631 : ¬ m.v 12 = m.v 83 := (fun tmp => neg_eq_left tmp n1632)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have n1113 : ¬ m.v 28 = m.v 83 := (fun tmp => neg_eq_right tmp n1115)
  have n1076 : ¬ m.v 28 = m.v 84 := (fun tmp => c2762 m tmp p1086)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c126422 m tmp p1086)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2519 tmp)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c117457 m tmp p2520)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101859 m p2520 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c126437 m tmp p1086)
  have p848 : m.v 156 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1805 m p838 tmp)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c118600 m tmp p848)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have p842 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1793 m p838 tmp)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => c123533 m tmp p842)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => c126259 m tmp p2452 n1087)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119927 m tmp p844)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123529 m tmp p842)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c116984 m n852 n1642 tmp n1715 n1826 n2048)
  have p3149 : m.v 22 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3148 tmp)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans tmp p3149 n1115)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p1705 : m.v 14 = m.v 83 := Classical.byContradiction (fun tmp => c116970 m tmp n2445 n1335 n1187 n1087)
  have p1707 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p1705 tmp)
  have n1262 : ¬ m.v 20 ≤ m.v 83 := (fun tmp => neg_trans tmp p1707 n2558)
  have n1261 : ¬ m.v 20 = m.v 83 := (fun tmp => neg_eq_left tmp n1262)
  have p2371 : m.v 12 = m.v 19 := Classical.byContradiction (fun tmp => c116968 m tmp n1261 n1076 n1113 n1631)
  have p2372 : m.v 12 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_eq_left p2371 tmp)
  have n2484 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => neg_trans p2372 tmp n190)
  have n2482 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2484)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c120817 m tmp n1078)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n1448 : ¬ m.v 84 ≤ m.v 22 := (fun tmp => neg_trans tmp p3149 n1078)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_right tmp n1448)
  have p1124 : m.v 38 = m.v 86 := Classical.byContradiction (fun tmp => c125967 m tmp n2558 n1187 n1197 n1446 n1087)
  have n1125 : ¬ m.v 39 = m.v 87 := (fun tmp => c2857 m p1124 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1078)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => c118885 m tmp p1077)
  have p1263 : m.v 83 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_trans p1670 p2520 tmp)
  have n1339 : ¬ m.v 38 ≤ m.v 92 := (fun tmp => c126421 m p838 tmp n1087)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c117687 m tmp p3150)
  have n2778 : ¬ m.v 14 = m.v 28 := (fun tmp => neg_eq_left tmp n2779)
  have p703 : m.q 742 = 1 := Classical.byContradiction (fun tmp => c126265 m tmp n2778 n1339)
  have p705 : m.v 230 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1502 m p703 tmp)
  have n2535 : ¬ m.v 83 ≤ m.v 230 := (fun tmp => c120724 m tmp p705)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c105152 m tmp p844)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1860 m tmp n871)
  have n853 : ¬ m.v 230 ≤ m.v 166 := (fun tmp => c1819 m p704 tmp)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total tmp n853)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => c104925 m tmp n853)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have n855 : ¬ m.v 230 ≤ m.v 158 := (fun tmp => c1823 m p704 tmp)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => c104922 m tmp n855)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => c105881 m tmp p844)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => c7804 m p3148 tmp)
  have n859 : ¬ m.v 166 ≤ m.v 158 := (fun tmp => c1831 m p704 tmp)
  have n3549 : ¬ m.v 167 ≤ m.v 158 := (fun tmp => c113309 m tmp n859)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => neg_eq_right tmp n3549)
  have n3537 : ¬ m.v 183 ≤ m.v 156 := (fun tmp => c114232 m tmp p848)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => neg_eq_right tmp n3537)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => c106526 m tmp p844)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have p839 : m.v 229 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1790 m p838 tmp)
  have p3155 : m.v 229 ≤ m.v 174 := Classical.byContradiction (fun tmp => c124880 m tmp p839)
  have p3151 : m.outer 1254 := Classical.byContradiction (fun tmp => c7775 m p3148 tmp p3155)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => c7776 m p3148 p3151 tmp)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => c104637 m tmp n3156)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have p3413 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116043 m tmp n3197 n3160 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have n596 : ¬ m.v 83 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n2535)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1251 m tmp n596)
  have p2536 : m.v 230 ≤ m.v 83 := Classical.byContradiction (fun tmp => c125047 m tmp p705)
  have p595 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3413 p2536 tmp)
  have n284 : ¬ 1 < m.q 671 := (fun tmp => c1249 m tmp p595)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1235 m n284 tmp n590)
  have n602 : ¬ m.v 83 ≤ m.v 87 := (fun tmp => c1262 m p589 tmp)
  have n1472 : ¬ m.v 20 ≤ m.v 87 := (fun tmp => neg_trans p1263 tmp n602)
  have n1471 : ¬ m.v 20 = m.v 87 := (fun tmp => neg_eq_left tmp n1472)
  have p706 : m.v 102 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1501 m p703 tmp)
  have n2846 : ¬ m.v 230 ≤ m.v 101 := (fun tmp => c122715 m p706 tmp)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c104949 m tmp n2846)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have p2734 : m.v 102 ≤ m.v 238 := Classical.byContradiction (fun tmp => c122718 m tmp p706)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => c6773 m tmp p2734)
  have p710 : m.v 92 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1509 m p703 tmp)
  have p725 : m.v 92 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103724 m p710 tmp)
  have n2994 : ¬ m.v 231 ≤ m.v 93 := (fun tmp => c121715 m tmp p725)
  have n2998 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_right tmp n2994)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => c119964 m tmp n1339)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c125865 m tmp n2871)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n702 : ¬ m.q 742 < 1 := (fun tmp => c1492 m tmp p703)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1497 m n702 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have n3006 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => c122309 m tmp n730)
  have n2875 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_right tmp n2871)
  have n2982 : ¬ m.v 239 ≤ m.v 92 := (fun tmp => c105568 m tmp p710)
  have n2986 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_right tmp n2982)
  have n726 : ¬ m.v 103 ≤ m.v 95 := (fun tmp => c1543 m p425 tmp)
  have p727 : m.v 95 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n726)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have p714 : m.v 92 ≤ m.v 102 := Classical.byContradiction (fun tmp => c1517 m p703 tmp)
  have n3498 : ¬ m.v 111 ≤ m.v 92 := (fun tmp => c112148 m tmp p714)
  have n3503 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_right tmp n3498)
  have n718 : ¬ m.q 743 = 1 := (fun tmp => c1525 m p425 tmp)
  have p2919 : m.v 102 ≤ m.v 231 := Classical.byContradiction (fun tmp => c103946 m p706 tmp)
  have n2883 : ¬ m.v 231 ≤ m.v 101 := (fun tmp => c122719 m p2919 tmp)
  have n2887 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_right tmp n2883)
  have p708 : m.v 94 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1505 m p703 tmp)
  have p2722 : m.v 94 ≤ m.v 302 := Classical.byContradiction (fun tmp => c122188 m tmp p708)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => c6747 m tmp p2722)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1495 m n702 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p2933 : m.v 230 ≤ m.v 103 := Classical.byContradiction (fun tmp => c114381 m tmp p705)
  have n2957 : ¬ m.v 230 ≤ m.v 93 := (fun tmp => c121708 m tmp p710)
  have n3510 : ¬ m.v 103 ≤ m.v 93 := (fun tmp => neg_trans p2933 tmp n2957)
  have n3515 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_right tmp n3510)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126097 m n3515 tmp n748 n3503 n2887 n718 n2998 p731 p727 n2986 n2875 n3006 n2801 n2728 n2740 n2813)
  have p2749 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2753 tmp)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have p721 : m.v 103 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n720)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => c118836 m tmp p3150)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have p868 : m.v 167 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n867)
  have p846 : m.v 157 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1801 m p838 tmp)
  have n2116 : ¬ m.v 22 ≤ m.v 157 := (fun tmp => c118613 m tmp p846)
  have n2122 : ¬ m.v 22 = m.v 157 := (fun tmp => neg_eq_left tmp n2116)
  have n1894 : ¬ m.v 30 ≤ m.v 157 := (fun tmp => c119320 m tmp p842)
  have n1900 : ¬ m.v 30 = m.v 157 := (fun tmp => neg_eq_left tmp n1894)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => c120248 m tmp p842)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have p2043 : m.v 156 ≤ m.v 22 := Classical.byContradiction (fun tmp => c123310 m tmp p848)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c120070 m tmp p844)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2766 m p1086 tmp)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => c118832 m tmp p3113)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have n223 : ¬ m.q 119 = 1 := (fun tmp => c116859 m tmp p1673 p1114 p3150 p703 n2122 n1900 p2043 n1746 n2109)
  have n1742 : ¬ m.v 15 = m.v 83 := (fun tmp => c115983 m tmp n223 p1705)
  have n3186 : ¬ m.v 23 ≤ m.v 28 := (fun tmp => c116860 m tmp n2482 n1742 n1075 n1212 n2470 n1360 n1730 n2458 n1718 n1063 p291 n67 n1348 n590 n1200 n283 n1115 n1088)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c126229 m tmp n3186 n1716 n3222 p704 n2122 p1673 n1900 n2109 n1746 p3149 p1114)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c885 m tmp p424)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => c894 m p424 tmp)
  have p428 : m.v 231 ≤ m.v 31 := Classical.byContradiction (fun tmp => c898 m p424 tmp)
  have p430 : m.v 231 ≤ m.v 28 := Classical.byContradiction (fun tmp => c902 m p424 tmp)
  have p434 : m.v 39 ≤ m.v 28 := Classical.byContradiction (fun tmp => c910 m p424 tmp)
  have p436 : m.v 31 ≤ m.v 28 := Classical.byContradiction (fun tmp => c914 m p424 tmp)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c689 m tmp n332)
  have n2009 : ¬ m.v 47 ≤ m.v 231 := (fun tmp => c120404 m tmp p426)
  have p2010 : m.v 231 ≤ m.v 47 := Classical.byContradiction (fun tmp => c125157 m tmp p426)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => neg_trans p426 tmp n867)
  have p1463 : m.v 231 ≤ m.v 11 := Classical.byContradiction (fun tmp => neg_trans p426 p2793 tmp)
  have p1405 : m.v 111 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p2749 p426 tmp)
  have n1614 : ¬ m.v 23 ≤ m.v 231 := (fun tmp => neg_trans tmp p428 n292)
  have n2461 : ¬ m.v 84 ≤ m.v 231 := (fun tmp => neg_trans tmp p430 n1078)
  have n1229 : ¬ m.v 84 ≤ m.v 39 := (fun tmp => neg_trans tmp p434 n1078)
  have p3360 : m.v 39 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p434 p3113 tmp)
  have n1226 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => neg_trans tmp p436 n1115)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n211 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => neg_trans tmp p2749 n2009)
  have p210 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p2749 p2010 tmp)
  have n1096 : ¬ m.v 15 ≤ m.v 167 := (fun tmp => neg_trans p185 tmp n334)
  have n1203 : ¬ m.v 12 ≤ m.v 167 := (fun tmp => neg_trans p187 tmp n334)
  have n1459 : ¬ m.v 10 = m.v 167 := (fun tmp => c3670 m tmp p1463)
  have p1218 : m.v 111 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p1405 p3360 tmp)
  have n1108 : ¬ m.v 23 ≤ m.v 103 := (fun tmp => neg_trans tmp p721 n1614)
  have n638 : ¬ m.v 84 ≤ m.v 167 := (fun tmp => neg_trans tmp p868 n2461)
  have n1234 : ¬ m.v 39 = m.v 84 := (fun tmp => neg_eq_right tmp n1229)
  have n1224 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1226)
  have n207 : ¬ m.q 111 = 1 := (fun tmp => c429 m tmp n211)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c427 m tmp p210)
  have n1100 : ¬ m.v 15 = m.v 167 := (fun tmp => neg_eq_left tmp n1096)
  have n1209 : ¬ m.v 12 = m.v 167 := (fun tmp => neg_eq_left tmp n1203)
  have n1221 : ¬ m.v 20 = m.v 103 := (fun tmp => c3072 m tmp p1218)
  have n1112 : ¬ m.v 23 = m.v 103 := (fun tmp => neg_eq_left tmp n1108)
  have n632 : ¬ m.q 679 = 1 := (fun tmp => c1349 m tmp n638)
  have p1372 : m.v 23 = m.v 83 := Classical.byContradiction (fun tmp => c107477 m n1088 tmp n67 n2470 n283 n1063 n1200 n1212 n1075 n1348 n1360 n590 n1718 n1730 n1224 n1742 n2458 n2482)
  have p206 : m.q 111 < 1 := Classical.byContradiction (fun tmp => c419 m n178 tmp n207)
  have p1374 : m.v 83 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_eq_right p1372 tmp)
  have n221 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c448 m p206 tmp)
  have n1484 : ¬ m.v 23 ≤ m.v 84 := (fun tmp => c120571 m tmp p1374)
  have n2595 : ¬ m.v 20 ≤ m.v 15 := (fun tmp => neg_trans p2520 tmp n221)
  have n1483 : ¬ m.v 23 = m.v 84 := (fun tmp => neg_eq_left tmp n1484)
  have n1854 : ¬ m.v 15 ≤ m.v 84 := (fun tmp => neg_trans p75 tmp n1484)
  have n2593 : ¬ m.v 15 = m.v 20 := (fun tmp => neg_eq_right tmp n2595)
  have p1853 : m.v 15 = m.v 84 := Classical.byContradiction (fun tmp => c101088 m n67 n176 n330 n632 n1100 n1112 n1125 n1209 n1221 n1234 n1459 n1471 n1483 n1829 n1841 tmp n2569 n2581 n2593)
  exact neg_eq_left p1853 n1854

theorem c126440 (m : Model) : ¬ m.v 28 ≤ m.v 21 → m.v 28 ≤ m.v 22 → False := by
  intro n3113 p3150
  have p3112 : m.v 21 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total tmp n3113)
  have n359 : ¬ m.v 22 ≤ m.v 21 := (fun tmp => neg_trans p3150 tmp n3113)
  have p360 : m.v 21 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p3112 p3150 tmp)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c750 m tmp n359)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c748 m tmp p360)
  exact c116863 m n345 n346

theorem c126441 (m : Model) : m.v 29 = m.v 85 → False := by
  intro p1086
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_eq_left p1086 tmp)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c2765 m p1086 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c119037 m p1080 tmp)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c121055 m tmp n1118)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126287 m tmp n1087)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c126422 m tmp p1086)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have p2520 : m.v 13 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_eq_left p2519 tmp)
  have n2558 : ¬ m.v 20 ≤ m.v 14 := (fun tmp => c117457 m tmp p2520)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c126437 m tmp p1086)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p842 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1793 m p838 tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p848 : m.v 156 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1805 m p838 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123529 m tmp p842)
  have p2452 : m.v 157 ≤ m.v 110 := Classical.byContradiction (fun tmp => c123533 m tmp p842)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119927 m tmp p844)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c118600 m tmp p848)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => c126259 m tmp p2452 n1087)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c116984 m n852 n1642 tmp n1715 n1826 n2048)
  have p3150 : m.v 28 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_eq_right p3148 tmp)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => c126440 m tmp p3150)
  have p1078 : m.v 84 ≤ m.v 28 := Classical.byContradiction (fun tmp => c126439 m p3113 tmp p1086)
  have n1077 : ¬ m.v 28 ≤ m.v 84 := (fun tmp => c106973 m p1086 p1078 tmp)
  have n1079 : ¬ m.outer 83 := (fun tmp => c2740 m p1086 tmp p1078)
  have n1447 : ¬ m.v 22 ≤ m.v 84 := (fun tmp => neg_trans p3150 tmp n1077)
  have n1083 : ¬ m.v 86 ≤ m.v 30 := (fun tmp => c2743 m p1086 n1079 tmp)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_left tmp n1447)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => c121285 m n1083 tmp)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c121295 m tmp n1083)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c121313 m tmp n1120)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p1197 : m.v 38 = m.v 84 := Classical.byContradiction (fun tmp => c125967 m n1124 n2558 n1187 tmp n1446 n1087)
  exact neg_eq_right p1197 n1192

theorem c126442 (m : Model) : m.v 14 = m.v 83 → ¬ m.v 21 = m.v 83 → ¬ m.v 14 ≤ m.v 29 → False := by
  intro p1705 n1298 n2853
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have p1706 : m.v 14 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1705 tmp)
  have p1707 : m.v 83 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p1705 tmp)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans p1706 tmp n2853)
  have n1669 : ¬ m.v 13 ≤ m.v 83 := (fun tmp => c117491 m tmp p1707)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => neg_eq_left tmp n1669)
  exact c116969 m n1298 n1086 n1150 n1668

theorem c126443 (m : Model) : m.v 29 = m.v 83 → m.v 86 ≤ m.v 46 → m.v 37 ≤ m.v 84 → False := by
  intro p1150 p1157 p1154
  have n1153 : ¬ m.outer 85 := (fun tmp => c2912 m p1150 tmp p1154)
  exact c2915 m p1150 n1153 p1157

theorem c126444 (m : Model) : m.q 231 = 1 → ¬ m.v 111 ≤ m.v 31 → ¬ m.v 95 = m.v 303 → ¬ m.v 103 = m.v 239 → ¬ m.v 101 = m.v 239 → ¬ m.v 93 = m.v 303 → m.v 93 ≤ m.v 95 → ¬ m.q 751 = 1 → False := by
  intro p424 n1294 n2728 n2740 n2813 n2801 p761 n748
  have n423 : ¬ m.q 231 < 1 := (fun tmp => c886 m tmp p424)
  have p428 : m.v 231 ≤ m.v 31 := Classical.byContradiction (fun tmp => c898 m p424 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c887 m n423 tmp)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126099 m tmp p761 n748 n2740 p425 n2801 n2813 n2728)
  have p2749 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2753 tmp)
  exact neg_trans p2749 p428 n1294

theorem c126445 (m : Model) : ¬ m.q 174 < 1 → m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 22 → False := by
  intro n345 p1078 p3150
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126387 m tmp)
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c117467 m p3150 tmp)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => c101875 m tmp n2742)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => c126440 m tmp p3150)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p1078 p3113 tmp)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => c116846 m tmp p1411)
  have p1154 : m.v 37 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116338 m tmp n1419 n2741 n2001)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c117687 m tmp p3150)
  have n1817 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => neg_trans tmp p1078 n2779)
  have n1816 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1817)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans tmp p1078 n2742)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => c118830 m tmp p3113)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => c118836 m tmp p3150)
  have n2853 : ¬ m.v 14 ≤ m.v 29 := (fun tmp => c118468 m tmp n3223)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have p346 : m.q 174 = 1 := Classical.byContradiction (fun tmp => c116863 m n345 tmp)
  have n371 : ¬ m.v 47 ≤ m.v 23 := (fun tmp => c773 m p208 tmp)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => c741 m p346 tmp)
  have p372 : m.v 23 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n371)
  have p1157 : m.v 86 ≤ m.v 46 := Classical.byContradiction (fun tmp => c121265 m tmp p356)
  have p1307 : m.v 95 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p1072 p372 tmp)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => c116337 m tmp p1307 n1419 n2741 n2001)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => c126442 m tmp n1298 n2853)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => c126443 m tmp p1157 p1154)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116844 m tmp n1086 n1150)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c116969 m n1298 n1086 n1150 tmp)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3113 p1299 tmp)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1299 tmp n3211)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_eq_left p1668 tmp)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c117492 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c116970 m n1705 n2445 n1335 n1187 tmp)
  have p1082 : m.v 30 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1087 tmp)
  have n1077 : ¬ m.v 28 ≤ m.v 84 := (fun tmp => c107273 m p1087 tmp p1078)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => c119267 m p1082 tmp)
  have p1119 : m.v 38 ≤ m.v 86 := Classical.byContradiction (fun tmp => c119868 m p1082 tmp)
  have n1410 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans p3113 tmp n1077)
  have n1447 : ¬ m.v 22 ≤ m.v 84 := (fun tmp => neg_trans p3150 tmp n1077)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c121313 m tmp n1120)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1410)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_left tmp n1447)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c120803 m tmp n1192)
  have p2556 : m.v 14 = m.v 20 := Classical.byContradiction (fun tmp => c116972 m n1124 tmp n1446 n1816 n1197)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have p2558 : m.v 20 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p2556 tmp)
  have n2520 : ¬ m.v 13 ≤ m.v 20 := (fun tmp => c117457 m p2558 tmp)
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_left tmp n2520)
  have p1123 : m.v 37 = m.v 85 := Classical.byContradiction (fun tmp => c116971 m n2519 n1409 n1779 tmp n1160)
  have p1116 : m.outer 84 := Classical.byContradiction (fun tmp => c2831 m p1123 tmp p1114)
  exact c2832 m p1123 p1116 p1119

theorem c126446 (m : Model) : m.v 30 = m.v 86 → m.v 28 ≤ m.v 83 → m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 22 → False := by
  intro p1087 p1114 p1078 p3150
  have p1448 : m.v 84 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_trans p1078 p3150 tmp)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c126445 m tmp p1078 p3150)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have n1410 : ¬ m.v 21 ≤ m.v 84 := (fun tmp => neg_trans tmp p1448 n360)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => neg_eq_left tmp n1410)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c117687 m tmp p3150)
  have n1817 : ¬ m.v 14 ≤ m.v 84 := (fun tmp => neg_trans tmp p1078 n2779)
  have n1816 : ¬ m.v 14 = m.v 84 := (fun tmp => neg_eq_left tmp n1817)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c117467 m p3150 tmp)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans tmp p1078 n2742)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have p1082 : m.v 30 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1087 tmp)
  have n1077 : ¬ m.v 28 ≤ m.v 84 := (fun tmp => c107273 m p1087 tmp p1078)
  have n1120 : ¬ m.v 86 ≤ m.v 38 := (fun tmp => c119267 m p1082 tmp)
  have p1119 : m.v 38 ≤ m.v 86 := Classical.byContradiction (fun tmp => c119868 m p1082 tmp)
  have n1447 : ¬ m.v 22 ≤ m.v 84 := (fun tmp => neg_trans p3150 tmp n1077)
  have n1124 : ¬ m.v 38 = m.v 86 := (fun tmp => neg_eq_right tmp n1120)
  have n1192 : ¬ m.v 84 ≤ m.v 38 := (fun tmp => c121313 m tmp n1120)
  have n1446 : ¬ m.v 22 = m.v 84 := (fun tmp => neg_eq_left tmp n1447)
  have n1197 : ¬ m.v 38 = m.v 84 := (fun tmp => neg_eq_right tmp n1192)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c120803 m tmp n1192)
  have p2556 : m.v 14 = m.v 20 := Classical.byContradiction (fun tmp => c116972 m n1124 tmp n1446 n1816 n1197)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have p2558 : m.v 20 ≤ m.v 14 := Classical.byContradiction (fun tmp => neg_eq_right p2556 tmp)
  have n2520 : ¬ m.v 13 ≤ m.v 20 := (fun tmp => c117457 m p2558 tmp)
  have n2519 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_left tmp n2520)
  have p1123 : m.v 37 = m.v 85 := Classical.byContradiction (fun tmp => c116971 m n2519 n1409 n1779 tmp n1160)
  have p1116 : m.outer 84 := Classical.byContradiction (fun tmp => c2831 m p1123 tmp p1114)
  exact c2832 m p1123 p1116 p1119

theorem c126447 (m : Model) : ¬ m.v 13 ≤ m.v 83 → ¬ m.v 29 = m.v 83 → False := by
  intro n1669 n1150
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => neg_eq_left tmp n1669)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => c116847 m tmp n1669)
  exact c116969 m n1298 n1086 n1150 n1668

theorem c126448 (m : Model) : m.v 28 ≤ m.v 83 → m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 22 → False := by
  intro p1114 p1078 p3150
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c126445 m tmp p1078 p3150)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c118880 m tmp p1114)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c118881 m tmp p1114)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p1299 : m.v 21 ≤ m.v 83 := Classical.byContradiction (fun tmp => c116844 m tmp n1086 n1150)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => neg_trans p1299 tmp n360)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n1087 : ¬ m.v 30 = m.v 86 := (fun tmp => c126446 m tmp p1114 p1078 p3150)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126447 m tmp n1150)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  exact c116970 m n1705 n2445 n1335 n1187 n1087

theorem c126449 (m : Model) : m.v 84 ≤ m.v 28 → m.v 28 ≤ m.v 22 → False := by
  intro p1078 p3150
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => c126440 m tmp p3150)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => c118832 m tmp p3113)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => c118830 m tmp p3113)
  have n3210 : ¬ m.v 21 = m.v 30 := (fun tmp => neg_eq_left tmp n3211)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => c102692 m p3113 tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c117467 m p3150 tmp)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => c101875 m tmp n2742)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have n2116 : ¬ m.v 22 ≤ m.v 157 := (fun tmp => c118837 m tmp p3150)
  have n2122 : ¬ m.v 22 = m.v 157 := (fun tmp => neg_eq_left tmp n2116)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => c118836 m tmp p3150)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have p2743 : m.v 28 ≤ m.v 13 := Classical.byContradiction (fun tmp => c118834 m tmp p3150)
  have p1411 : m.v 84 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p1078 p3113 tmp)
  have n1419 : ¬ m.v 29 = m.v 92 := (fun tmp => c116846 m tmp p1411)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => c126283 m tmp n2741 n1419 n2001)
  have p1154 : m.v 37 ≤ m.v 84 := Classical.byContradiction (fun tmp => c116338 m tmp n1419 n2741 n2001)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1635)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => c119661 m tmp n1635)
  have n1894 : ¬ m.v 30 ≤ m.v 157 := (fun tmp => c119622 m tmp n1635)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have n1900 : ¬ m.v 30 = m.v 157 := (fun tmp => neg_eq_left tmp n1894)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c126445 m tmp p1078 p3150)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c720 m p345 tmp)
  have n350 : ¬ m.v 46 ≤ m.v 174 := (fun tmp => c728 m p345 tmp)
  have n358 : ¬ m.v 21 ≤ m.v 46 := (fun tmp => c744 m p345 tmp)
  have n360 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c748 m p345 tmp)
  have p349 : m.v 174 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total n350 tmp)
  have n2091 : ¬ m.v 19 ≤ m.v 174 := (fun tmp => c120174 m tmp n350)
  have p357 : m.v 46 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n358 tmp)
  have n3112 : ¬ m.v 21 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n360)
  have n2097 : ¬ m.v 19 = m.v 174 := (fun tmp => neg_eq_left tmp n2091)
  have n3111 : ¬ m.v 21 = m.v 28 := (fun tmp => neg_eq_left tmp n3112)
  have n1114 : ¬ m.v 28 ≤ m.v 83 := (fun tmp => c126448 m tmp p1078 p3150)
  have p1115 : m.v 83 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n1114 tmp)
  have n1669 : ¬ m.v 13 ≤ m.v 83 := (fun tmp => neg_trans p2743 tmp n1114)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p1115 p2743 tmp)
  have p1150 : m.v 29 = m.v 83 := Classical.byContradiction (fun tmp => c126447 m n1669 tmp)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c126288 m tmp p1670)
  have p1152 : m.v 83 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_right p1150 tmp)
  have n1157 : ¬ m.v 86 ≤ m.v 46 := (fun tmp => c126443 m p1150 tmp p1154)
  have n1783 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => c120586 m p1152 tmp)
  have p1081 : m.v 85 ≤ m.v 29 := Classical.byContradiction (fun tmp => c121037 m p1152 tmp)
  have n1881 : ¬ m.v 29 ≤ m.v 158 := (fun tmp => c120587 m tmp p1152)
  have p1156 : m.v 46 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total tmp n1157)
  have n654 : ¬ m.v 86 ≤ m.v 110 := (fun tmp => c121352 m n1157 tmp)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => neg_eq_left tmp n1783)
  have n1887 : ¬ m.v 29 = m.v 158 := (fun tmp => neg_eq_left tmp n1881)
  have p653 : m.v 110 ≤ m.v 86 := Classical.byContradiction (fun tmp => c122910 m p1156 tmp)
  have n646 : ¬ m.q 686 = 1 := (fun tmp => c1385 m tmp n654)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c116983 m tmp n1641 n1789 n2011 n3111 n1678)
  have n347 : ¬ 1 < m.q 686 := (fun tmp => c1383 m tmp p653)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p842 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1793 m p838 tmp)
  have p645 : m.q 686 < 1 := Classical.byContradiction (fun tmp => c1363 m n347 tmp n646)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have n885 : ¬ m.v 238 ≤ m.v 157 := (fun tmp => c125372 m tmp p842)
  have n658 : ¬ m.v 85 ≤ m.v 86 := (fun tmp => c1392 m p645 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have n859 : ¬ m.v 166 ≤ m.v 158 := (fun tmp => c1831 m p704 tmp)
  have n880 : ¬ m.q 1262 = 1 := (fun tmp => c1892 m tmp n885)
  have p657 : m.v 86 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n658 tmp)
  have n1194 : ¬ m.v 85 ≤ m.v 46 := (fun tmp => neg_trans tmp p1156 n658)
  have n881 : ¬ m.v 238 ≤ m.v 174 := (fun tmp => c1881 m p734 tmp)
  have n1674 : ¬ m.v 46 ≤ m.v 158 := (fun tmp => c124120 m tmp n859)
  have p1193 : m.v 46 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p1156 p657 tmp)
  have n451 : ¬ m.v 29 ≤ m.v 46 := (fun tmp => neg_trans p1081 tmp n1194)
  have p882 : m.v 174 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n881)
  have n1679 : ¬ m.v 46 = m.v 158 := (fun tmp => neg_eq_left tmp n1674)
  have p450 : m.v 46 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p1193 p1081 tmp)
  have n439 : ¬ m.q 238 = 1 := (fun tmp => c943 m tmp n451)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c126132 m tmp n3222 n1716 n1679 n2097 p882 n1887 p357 n346 n2109 p349 n3210 n2122 n1900 n880)
  have n348 : ¬ 1 < m.q 238 := (fun tmp => c941 m tmp p450)
  exact c915 m n348 n438 n439

theorem c126453 (m : Model) : m.q 111 < 1 → ¬ m.q 671 = 1 → m.v 31 ≤ m.v 47 → ¬ m.v 83 ≤ m.v 28 → False := by
  intro p206 n590 p465 n1115
  have p75 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c126409 m tmp)
  have n1718 : ¬ m.v 10 = m.v 95 := (fun tmp => c126402 m tmp)
  have n1730 : ¬ m.v 11 = m.v 87 := (fun tmp => c126415 m tmp)
  have n1360 : ¬ m.v 19 = m.v 87 := (fun tmp => c126413 m tmp)
  have n2458 : ¬ m.v 10 = m.v 31 := (fun tmp => c126390 m tmp)
  have n1348 : ¬ m.v 10 = m.v 159 := (fun tmp => c126384 m tmp)
  have n1075 : ¬ m.v 23 = m.v 95 := (fun tmp => c126411 m tmp)
  have n1212 : ¬ m.v 19 = m.v 95 := (fun tmp => c126412 m tmp)
  have n1200 : ¬ m.v 11 = m.v 159 := (fun tmp => c126385 m tmp)
  have n1063 : ¬ m.v 15 = m.v 159 := (fun tmp => c126404 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c126303 m tmp)
  have n2470 : ¬ m.v 11 = m.v 23 := (fun tmp => c126394 m tmp)
  have n67 : ¬ m.q 87 = 1 := (fun tmp => c126366 m tmp)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c120582 m tmp n1115)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126447 m tmp n1150)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c117492 m p1669 tmp)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c116970 m n1705 n2445 n1335 n1187 tmp)
  have n1088 : ¬ m.v 31 = m.v 87 := (fun tmp => c2767 m p1087 tmp)
  have n219 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c444 m p206 tmp)
  have n221 : ¬ m.v 13 ≤ m.v 15 := (fun tmp => c448 m p206 tmp)
  have n2878 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => neg_trans tmp p465 n219)
  have n2656 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => neg_trans tmp p75 n221)
  have n2484 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => neg_trans p2409 tmp n221)
  have n1744 : ¬ m.v 83 ≤ m.v 15 := (fun tmp => neg_trans p1669 tmp n221)
  have n1226 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => neg_trans p1669 tmp n2878)
  have n1374 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => neg_trans p1669 tmp n2656)
  have n2482 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2484)
  have n1742 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1744)
  have n1224 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1226)
  have n1372 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1374)
  exact c107477 m n1088 n1372 n67 n2470 n283 n1063 n1200 n1212 n1075 n1348 n1360 n590 n1718 n1730 n1224 n1742 n2458 n2482

theorem c126454 (m : Model) : ¬ m.v 37 ≤ m.v 157 → ¬ m.v 21 ≤ m.v 22 → m.v 28 ≤ m.v 22 → False := by
  intro n1635 n360 p3150
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p1969 : m.v 158 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126378 m tmp)
  have p1418 : m.v 103 ≤ m.v 47 := Classical.byContradiction (fun tmp => c126426 m tmp)
  have n346 : ¬ m.q 174 = 1 := (fun tmp => c749 m tmp n360)
  have p345 : m.q 174 < 1 := Classical.byContradiction (fun tmp => c116863 m tmp n346)
  have n350 : ¬ m.v 46 ≤ m.v 174 := (fun tmp => c728 m p345 tmp)
  have n2091 : ¬ m.v 19 ≤ m.v 174 := (fun tmp => c120174 m tmp n350)
  have n2097 : ¬ m.v 19 = m.v 174 := (fun tmp => neg_eq_left tmp n2091)
  have p349 : m.v 174 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total n350 tmp)
  have n3112 : ¬ m.v 21 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n360)
  have n3111 : ¬ m.v 21 = m.v 28 := (fun tmp => neg_eq_left tmp n3112)
  have p359 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n360 tmp)
  have p357 : m.v 46 ≤ m.v 21 := Classical.byContradiction (fun tmp => c120191 m tmp p359)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => c126449 m tmp p3150)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c120802 m n1078 tmp)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c120582 m tmp n1115)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126447 m tmp n1150)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c117492 m p1669 tmp)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c116970 m n1705 n2445 n1335 n1187 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1078)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2749 m p1087 tmp p1077)
  have n1081 : ¬ m.v 85 ≤ m.v 29 := (fun tmp => c2750 m p1087 p1079 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c121020 m n1081 tmp)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => c125958 m tmp n1160 n1123)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => c108093 m p1669 tmp)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c116969 m n1298 n1086 n1150 tmp)
  have n1679 : ¬ m.v 46 = m.v 158 := (fun tmp => c4203 m p1668 tmp)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => c4202 m p1668 tmp)
  have n2424 : ¬ m.v 84 ≤ m.v 230 := (fun tmp => c120945 m tmp n1078)
  have n2535 : ¬ m.v 83 ≤ m.v 230 := (fun tmp => c120845 m n2424 tmp)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => c118885 m tmp p1077)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => c126440 m tmp p3150)
  have n2103 : ¬ m.v 21 ≤ m.v 158 := (fun tmp => c118832 m tmp p3113)
  have n2109 : ¬ m.v 21 = m.v 158 := (fun tmp => neg_eq_left tmp n2103)
  have n3211 : ¬ m.v 21 ≤ m.v 30 := (fun tmp => c118830 m tmp p3113)
  have n3210 : ¬ m.v 21 = m.v 30 := (fun tmp => neg_eq_left tmp n3211)
  have n2005 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => c102692 m p3113 tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n2005)
  have n2116 : ¬ m.v 22 ≤ m.v 157 := (fun tmp => c118837 m tmp p3150)
  have n2122 : ¬ m.v 22 = m.v 157 := (fun tmp => neg_eq_left tmp n2116)
  have n3223 : ¬ m.v 22 ≤ m.v 29 := (fun tmp => c118836 m tmp p3150)
  have n3222 : ¬ m.v 22 = m.v 29 := (fun tmp => neg_eq_left tmp n3223)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c102693 m p3150 tmp)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have p2743 : m.v 28 ≤ m.v 13 := Classical.byContradiction (fun tmp => c118834 m tmp p3150)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c117467 m p3150 tmp)
  have p2043 : m.v 156 ≤ m.v 22 := Classical.byContradiction (fun tmp => c104246 m p3150 tmp)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1635)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n1635 tmp)
  have n1711 : ¬ m.v 46 ≤ m.v 157 := (fun tmp => c119661 m tmp n1635)
  have n1894 : ¬ m.v 30 ≤ m.v 157 := (fun tmp => c119622 m tmp n1635)
  have p838 : m.q 1253 = 1 := Classical.byContradiction (fun tmp => c116983 m tmp n1641 n1789 n2011 n3111 n1678)
  have n1716 : ¬ m.v 46 = m.v 157 := (fun tmp => neg_eq_left tmp n1711)
  have n1900 : ¬ m.v 30 = m.v 157 := (fun tmp => neg_eq_left tmp n1894)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p839 : m.v 229 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1790 m p838 tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p848 : m.v 156 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1805 m p838 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have p3155 : m.v 229 ≤ m.v 174 := Classical.byContradiction (fun tmp => c124880 m tmp p839)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c105152 m tmp p844)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => c105881 m tmp p844)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => c106526 m tmp p844)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119927 m tmp p844)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c120070 m tmp p844)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119311 m tmp p844)
  have n3537 : ¬ m.v 183 ≤ m.v 156 := (fun tmp => c114232 m tmp p848)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n853 : ¬ m.v 230 ≤ m.v 166 := (fun tmp => c1819 m p704 tmp)
  have n855 : ¬ m.v 230 ≤ m.v 158 := (fun tmp => c1823 m p704 tmp)
  have n859 : ¬ m.v 166 ≤ m.v 158 := (fun tmp => c1831 m p704 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1860 m tmp n871)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => neg_eq_right tmp n3537)
  have p469 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126223 m tmp p1969 p734 n2097 p349 p357 n346 n3210 n2109 n1679 n1716 n2122 n1900 n3222)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c126224 m tmp n3222 n2097 p349 p357 n1679 n3210 n2109 n346 n1716 n2122 n1900 p734)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total tmp n853)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => c104925 m tmp n853)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => c104922 m tmp n855)
  have n3549 : ¬ m.v 167 ≤ m.v 158 := (fun tmp => c113309 m tmp n859)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  have n454 : ¬ m.q 239 < 1 := (fun tmp => c980 m tmp p469)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c919 m n438 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c923 m n438 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => neg_eq_right tmp n3549)
  have p3148 : m.v 22 = m.v 28 := Classical.byContradiction (fun tmp => c116984 m n852 n1642 tmp n1715 n1826 n2048)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c953 m n454 tmp)
  have n739 : ¬ m.v 238 ≤ m.v 93 := (fun tmp => c1573 m p440 tmp)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => c7804 m p3148 tmp)
  have p3151 : m.outer 1254 := Classical.byContradiction (fun tmp => c7775 m p3148 tmp p3155)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have n752 : ¬ m.v 239 ≤ m.v 95 := (fun tmp => c1603 m p456 tmp)
  have n760 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c1619 m p456 tmp)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c105433 m tmp n739)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c125495 m tmp n458)
  have n2737 : ¬ m.v 239 ≤ m.v 103 := (fun tmp => neg_trans tmp p1418 n458)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => c7776 m p3148 p3151 tmp)
  have n2725 : ¬ m.v 303 ≤ m.v 95 := (fun tmp => c105686 m tmp n752)
  have p761 : m.v 93 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n760)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_right tmp n2737)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => c104637 m tmp n3156)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_right tmp n2725)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have p3413 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116043 m tmp n3197 n3160 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have n596 : ¬ m.v 83 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n2535)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1251 m tmp n596)
  have n206 : ¬ m.q 111 < 1 := (fun tmp => c126453 m tmp n590 p465 n1115)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c423 m n206 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c126222 m tmp p224 n2109 p1114 p704 n1716 n2122 p2043 n1900 p1673 n1746 n1679 p3150)
  have p436 : m.v 31 ≤ m.v 28 := Classical.byContradiction (fun tmp => c914 m p424 tmp)
  have p1294 : m.v 111 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126444 m p424 tmp n2728 n2740 n2813 n2801 p761 n748)
  have n2878 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => neg_trans tmp p436 n2742)
  have p2879 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p436 p2743 tmp)
  have n215 : ¬ m.v 13 ≤ m.v 111 := (fun tmp => neg_trans tmp p1294 n2878)
  have p214 : m.v 111 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p1294 p2879 tmp)
  have n207 : ¬ m.q 111 = 1 := (fun tmp => c437 m tmp n215)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c435 m tmp p214)
  exact c419 m n178 n206 n207

theorem c126455 (m : Model) : m.v 37 ≤ m.v 157 → m.v 28 ≤ m.v 22 → False := by
  intro p1635 p3150
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => c126449 m tmp p3150)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c120582 m tmp n1115)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126447 m tmp n1150)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c117492 m p1669 tmp)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c116970 m n1705 n2445 n1335 n1187 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1078)
  have p1079 : m.outer 83 := Classical.byContradiction (fun tmp => c2749 m p1087 tmp p1077)
  have n1081 : ¬ m.v 85 ≤ m.v 29 := (fun tmp => c2750 m p1087 p1079 tmp)
  have n1118 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => c121020 m n1081 tmp)
  have n1123 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n1118)
  have p1080 : m.v 29 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total tmp n1081)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => c108093 m p1669 tmp)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c116969 m n1298 n1086 n1150 tmp)
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_eq_right p1668 tmp)
  have n1780 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => c120540 m tmp p1670)
  have n1779 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1780)
  have n1155 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => c120802 m n1078 tmp)
  have n1160 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1155)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c117467 m p3150 tmp)
  have n2002 : ¬ m.v 13 ≤ m.v 92 := (fun tmp => c101875 m tmp n2742)
  have n2001 : ¬ m.v 13 = m.v 92 := (fun tmp => neg_eq_left tmp n2002)
  have n2741 : ¬ m.v 13 = m.v 28 := (fun tmp => neg_eq_left tmp n2742)
  have n2376 : ¬ m.v 157 ≤ m.v 101 := (fun tmp => c119713 m p1635 tmp)
  have n846 : ¬ m.v 157 ≤ m.v 165 := (fun tmp => c119714 m p1635 tmp)
  have p1419 : m.v 29 = m.v 92 := Classical.byContradiction (fun tmp => c126283 m p1635 n2741 tmp n2001)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c1801 m tmp n846)
  have p1414 : m.v 92 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_right p1419 tmp)
  have n1409 : ¬ m.v 21 = m.v 84 := (fun tmp => c3572 m tmp p1419)
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126213 m n838 tmp)
  have n1783 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => c121561 m tmp p1414)
  have n3115 : ¬ m.v 85 ≤ m.v 92 := (fun tmp => neg_trans tmp p1414 n1081)
  have p2519 : m.v 13 = m.v 20 := Classical.byContradiction (fun tmp => c116971 m tmp n1409 n1779 n1123 n1160)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c1808 m p837 tmp)
  have n2745 : ¬ m.v 85 ≤ m.v 156 := (fun tmp => neg_trans p1080 tmp n1783)
  have n3121 : ¬ m.v 85 = m.v 92 := (fun tmp => neg_eq_left tmp n3115)
  have n2529 : ¬ m.v 93 = m.v 156 := (fun tmp => c6272 m p2519 tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n850 tmp)
  have n2751 : ¬ m.v 85 = m.v 156 := (fun tmp => neg_eq_left tmp n2745)
  exact c126033 m n2376 n2529 n838 p849 n3121 n2751

theorem c126456 (m : Model) : ¬ 1 < m.q 743 → m.v 28 ≤ m.v 22 → False := by
  intro n425 p3150
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p293 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126341 m tmp)
  have p1362 : m.v 87 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126414 m tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c126303 m tmp)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => c126449 m tmp p3150)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c120582 m tmp n1115)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126447 m tmp n1150)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => c108093 m p1669 tmp)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c116969 m n1298 n1086 n1150 tmp)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => c126455 m tmp p3150)
  have p360 : m.v 21 ≤ m.v 22 := Classical.byContradiction (fun tmp => c126454 m n1635 tmp p3150)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c748 m tmp p360)
  have p346 : m.q 174 = 1 := Classical.byContradiction (fun tmp => c116863 m n345 tmp)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => c741 m p346 tmp)
  have p1675 : m.v 158 ≤ m.v 46 := Classical.byContradiction (fun tmp => c123599 m tmp p356)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => c106923 m p1668 p1675 tmp)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n1672 tmp)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c958 m p364 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have n3556 : ¬ m.v 31 ≤ m.v 38 := (fun tmp => c119418 m tmp n484)
  have n3555 : ¬ m.v 31 = m.v 38 := (fun tmp => neg_eq_left tmp n3556)
  have n2303 : ¬ m.v 31 ≤ m.v 230 := (fun tmp => c119491 m tmp n484)
  have n2308 : ¬ m.v 31 = m.v 230 := (fun tmp => neg_eq_left tmp n2303)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119621 m tmp n1672)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119636 m tmp n1672)
  have n1783 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => c119607 m tmp n1672)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have p459 : m.v 47 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total tmp n458)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => c126440 m tmp p3150)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have n373 : ¬ m.v 47 ≤ m.v 21 := (fun tmp => c777 m p208 tmp)
  have n3496 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p3113 n373)
  have n2242 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => neg_trans p459 tmp n3496)
  have n2246 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2242)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have p366 : m.v 47 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n365)
  have p2107 : m.v 47 ≤ m.v 247 := Classical.byContradiction (fun tmp => c110195 m p366 tmp)
  have n2279 : ¬ m.v 247 ≤ m.v 28 := (fun tmp => neg_trans p2107 tmp n3496)
  have n2283 : ¬ m.v 28 = m.v 247 := (fun tmp => neg_eq_right tmp n2279)
  have n2168 : ¬ m.v 311 ≤ m.v 28 := (fun tmp => c110231 m tmp n3496)
  have n2172 : ¬ m.v 28 = m.v 311 := (fun tmp => neg_eq_right tmp n2168)
  have n369 : ¬ m.v 175 ≤ m.v 21 := (fun tmp => c769 m p208 tmp)
  have n1835 : ¬ m.v 303 ≤ m.v 21 := (fun tmp => c114012 m tmp n369)
  have n2131 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => neg_trans tmp p3113 n1835)
  have n2135 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n2131)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n389 : ¬ m.v 55 ≤ m.v 22 := (fun tmp => c809 m p224 tmp)
  have n3533 : ¬ m.v 55 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n389)
  have n3531 : ¬ m.v 28 = m.v 55 := (fun tmp => neg_eq_right tmp n3533)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have n3519 : ¬ m.v 31 ≤ m.v 37 := (fun tmp => c119399 m tmp n468)
  have n3518 : ¬ m.v 31 = m.v 37 := (fun tmp => neg_eq_left tmp n3519)
  have n2266 : ¬ m.v 31 ≤ m.v 229 := (fun tmp => c115733 m tmp n468)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_left tmp n2266)
  have n460 : ¬ m.v 239 ≤ m.v 31 := (fun tmp => c963 m p364 tmp)
  have n1985 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => c105676 m tmp n460)
  have n1988 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1985)
  have n1997 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => c125471 m tmp n458)
  have n2000 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1997)
  have n2069 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => c125469 m tmp n458)
  have n2073 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n2069)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c916 m p348 tmp)
  have p447 : m.v 29 ≤ m.v 238 := Classical.byContradiction (fun tmp => c115996 m tmp n438)
  have p2019 : m.v 29 ≤ m.v 302 := Classical.byContradiction (fun tmp => c119096 m tmp p447)
  have n2025 : ¬ m.v 31 = m.v 311 := (fun tmp => c5037 m tmp p2019)
  have p2031 : m.v 37 ≤ m.v 238 := Classical.byContradiction (fun tmp => c119612 m tmp p447)
  have n2037 : ¬ m.v 39 = m.v 247 := (fun tmp => c5063 m tmp p2031)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c117492 m p1669 tmp)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c116970 m n1705 n2445 n1335 n1187 tmp)
  have p1082 : m.v 30 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1087 tmp)
  have p1119 : m.v 38 ≤ m.v 86 := Classical.byContradiction (fun tmp => c119868 m p1082 tmp)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c721 m n345 tmp)
  have n649 : ¬ m.v 174 ≤ m.v 86 := (fun tmp => c1375 m p347 tmp)
  have n2466 : ¬ m.v 247 ≤ m.v 86 := (fun tmp => c113753 m tmp n649)
  have n2071 : ¬ m.v 247 ≤ m.v 38 := (fun tmp => neg_trans tmp p1119 n2466)
  have n2074 : ¬ m.v 38 = m.v 247 := (fun tmp => neg_eq_right tmp n2071)
  have n375 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c781 m p208 tmp)
  have n3186 : ¬ m.v 23 ≤ m.v 28 := (fun tmp => neg_trans tmp p3113 n375)
  have n3185 : ¬ m.v 23 = m.v 28 := (fun tmp => neg_eq_left tmp n3186)
  have n3494 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3496)
  have n446 : ¬ m.v 238 ≤ m.v 29 := (fun tmp => c933 m p348 tmp)
  have n2057 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => c105424 m tmp n446)
  have n2061 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n2057)
  have n444 : ¬ m.v 238 ≤ m.v 30 := (fun tmp => c929 m p348 tmp)
  have n2059 : ¬ m.v 311 ≤ m.v 30 := (fun tmp => c105451 m tmp n444)
  have n2062 : ¬ m.v 30 = m.v 311 := (fun tmp => neg_eq_right tmp n2059)
  have n471 : ¬ m.q 247 = 1 := (fun tmp => c985 m p380 tmp)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c951 m p364 tmp)
  have n452 : ¬ m.v 30 ≤ m.v 29 := (fun tmp => c945 m p348 tmp)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1078)
  have n1084 : ¬ m.v 31 ≤ m.v 87 := (fun tmp => c116036 m p1087 tmp p1077)
  have p1085 : m.v 87 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n1084 tmp)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c888 m tmp n425)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1335 m tmp n425)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c886 m p423 tmp)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n429 : ¬ m.v 31 ≤ m.v 231 := (fun tmp => c896 m p423 tmp)
  have n431 : ¬ m.v 28 ≤ m.v 231 := (fun tmp => c900 m p423 tmp)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c689 m tmp n332)
  have n636 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c1344 m p631 tmp)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n427 tmp)
  have n2046 : ¬ m.v 55 ≤ m.v 231 := (fun tmp => c109840 m tmp n427)
  have n2009 : ¬ m.v 47 ≤ m.v 231 := (fun tmp => c120040 m tmp n427)
  have n1614 : ¬ m.v 23 ≤ m.v 231 := (fun tmp => neg_trans p291 tmp n429)
  have n1832 : ¬ m.v 19 ≤ m.v 231 := (fun tmp => neg_trans p293 tmp n429)
  have n1721 : ¬ m.v 20 ≤ m.v 231 := (fun tmp => c102688 m tmp n431)
  have p432 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n433 tmp)
  have n3162 : ¬ m.v 19 ≤ m.v 39 := (fun tmp => neg_trans p293 tmp n433)
  have p434 : m.v 39 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_total n435 tmp)
  have n342 : ¬ m.v 20 ≤ m.v 39 := (fun tmp => c102672 m tmp n435)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => neg_trans tmp p1640 n435)
  have n3174 : ¬ m.v 20 ≤ m.v 31 := (fun tmp => c102669 m tmp n437)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have n2054 : ¬ m.v 19 ≤ m.v 167 := (fun tmp => neg_trans p1362 tmp n636)
  have n1626 : ¬ m.v 31 ≤ m.v 167 := (fun tmp => neg_trans p1085 tmp n636)
  have n2050 : ¬ m.v 55 = m.v 231 := (fun tmp => neg_eq_left tmp n2046)
  have n2013 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_left tmp n2009)
  have n1618 : ¬ m.v 23 = m.v 231 := (fun tmp => neg_eq_left tmp n1614)
  have n1838 : ¬ m.v 19 = m.v 231 := (fun tmp => neg_eq_left tmp n1832)
  have n1727 : ¬ m.v 20 = m.v 231 := (fun tmp => neg_eq_left tmp n1721)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p432 p291 tmp)
  have n3161 : ¬ m.v 19 = m.v 39 := (fun tmp => neg_eq_left tmp n3162)
  have n1733 : ¬ m.v 28 ≤ m.v 167 := (fun tmp => neg_trans p434 tmp n334)
  have n2066 : ¬ m.v 20 ≤ m.v 159 := (fun tmp => neg_trans tmp p1640 n342)
  have n1850 : ¬ m.v 28 = m.v 159 := (fun tmp => neg_eq_left tmp n1844)
  have n3173 : ¬ m.v 20 = m.v 31 := (fun tmp => neg_eq_left tmp n3174)
  have n2060 : ¬ m.v 19 = m.v 167 := (fun tmp => neg_eq_left tmp n2054)
  have n1630 : ¬ m.v 31 = m.v 167 := (fun tmp => neg_eq_left tmp n1626)
  have n1739 : ¬ m.v 28 = m.v 167 := (fun tmp => neg_eq_left tmp n1733)
  have n2072 : ¬ m.v 20 = m.v 159 := (fun tmp => neg_eq_left tmp n2066)
  have n719 : ¬ 1 < m.q 1255 := (fun tmp => c115881 m tmp n1630 n1838 n1727 n1618 n2060 n1739 p432 p426 p339 n3173 n2072 n330 n3161 n3185 n1850 n283 n424)
  have p871 : m.v 231 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126281 m tmp n719)
  have n2253 : ¬ m.v 29 ≤ m.v 231 := (fun tmp => neg_trans tmp p871 n1783)
  have n2290 : ¬ m.v 30 ≤ m.v 231 := (fun tmp => neg_trans tmp p871 n1820)
  have n2179 : ¬ m.v 38 ≤ m.v 231 := (fun tmp => neg_trans tmp p871 n1709)
  have n2142 : ¬ m.v 37 ≤ m.v 231 := (fun tmp => neg_trans tmp p871 n1672)
  have n2258 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_left tmp n2253)
  have n2295 : ¬ m.v 30 = m.v 231 := (fun tmp => neg_eq_left tmp n2290)
  have n2184 : ¬ m.v 38 = m.v 231 := (fun tmp => neg_eq_left tmp n2179)
  have n2147 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_left tmp n2142)
  have p3506 : m.v 29 = m.v 39 := Classical.byContradiction (fun tmp => c116991 m tmp n3494 n424 n455 n2246 n2061 n1988 n2258 n2000 n2271 n3518 n2073 n2147 n2135 n2013)
  have p3543 : m.v 30 = m.v 39 := Classical.byContradiction (fun tmp => c116992 m tmp n2295 n2184 n471 n3531 n2050 n3555 n424 n2037 n2074 n2283 n2308 n2062 n2025 n2172)
  have p3508 : m.v 39 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_right p3506 tmp)
  have p3544 : m.v 30 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_eq_left p3543 tmp)
  exact neg_trans p3544 p3508 n452

theorem c126457 (m : Model) : m.v 28 ≤ m.v 22 → False := by
  intro p3150
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have p1418 : m.v 103 ≤ m.v 47 := Classical.byContradiction (fun tmp => c126426 m tmp)
  have p1072 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126387 m tmp)
  have p2043 : m.v 156 ≤ m.v 22 := Classical.byContradiction (fun tmp => c104246 m p3150 tmp)
  have n2779 : ¬ m.v 14 ≤ m.v 28 := (fun tmp => c117687 m tmp p3150)
  have n2742 : ¬ m.v 13 ≤ m.v 28 := (fun tmp => c117467 m p3150 tmp)
  have p2743 : m.v 28 ≤ m.v 13 := Classical.byContradiction (fun tmp => c118834 m tmp p3150)
  have p3113 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => c126440 m tmp p3150)
  have p2006 : m.v 156 ≤ m.v 21 := Classical.byContradiction (fun tmp => c104245 m p3113 tmp)
  have n1078 : ¬ m.v 84 ≤ m.v 28 := (fun tmp => c126449 m tmp p3150)
  have p1077 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1078)
  have n2424 : ¬ m.v 84 ≤ m.v 230 := (fun tmp => c120945 m tmp n1078)
  have n1115 : ¬ m.v 83 ≤ m.v 28 := (fun tmp => c120833 m tmp n1078)
  have p1114 : m.v 28 ≤ m.v 83 := Classical.byContradiction (fun tmp => c118885 m tmp p1077)
  have n2535 : ¬ m.v 83 ≤ m.v 230 := (fun tmp => c120845 m n2424 tmp)
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c120582 m tmp n1115)
  have n1189 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => c120593 m tmp n1115)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1152)
  have n1187 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1189)
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126447 m tmp n1150)
  have p2409 : m.v 13 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101867 m p1669 tmp)
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => c108093 m p1669 tmp)
  have n1337 : ¬ m.v 83 ≤ m.v 22 := (fun tmp => c117492 m p1669 tmp)
  have n1707 : ¬ m.v 83 ≤ m.v 14 := (fun tmp => c117491 m p1669 tmp)
  have n2447 : ¬ m.v 19 ≤ m.v 14 := (fun tmp => c117456 m tmp p2409)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => neg_eq_right tmp n1300)
  have n1335 : ¬ m.v 22 = m.v 83 := (fun tmp => neg_eq_right tmp n1337)
  have n1705 : ¬ m.v 14 = m.v 83 := (fun tmp => neg_eq_right tmp n1707)
  have n2445 : ¬ m.v 14 = m.v 19 := (fun tmp => neg_eq_right tmp n2447)
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c116969 m n1298 n1086 n1150 tmp)
  have p1087 : m.v 30 = m.v 86 := Classical.byContradiction (fun tmp => c116970 m n1705 n2445 n1335 n1187 tmp)
  have p1082 : m.v 30 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_eq_left p1087 tmp)
  have p1119 : m.v 38 ≤ m.v 86 := Classical.byContradiction (fun tmp => c119868 m p1082 tmp)
  have p2353 : m.v 230 ≤ m.v 86 := Classical.byContradiction (fun tmp => c124969 m p1082 tmp)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => c126455 m tmp p3150)
  have p360 : m.v 21 ≤ m.v 22 := Classical.byContradiction (fun tmp => c126454 m n1635 tmp p3150)
  have n345 : ¬ m.q 174 < 1 := (fun tmp => c748 m tmp p360)
  have p347 : 1 < m.q 686 := Classical.byContradiction (fun tmp => c721 m n345 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c723 m n345 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c725 m n345 tmp)
  have p346 : m.q 174 = 1 := Classical.byContradiction (fun tmp => c116863 m n345 tmp)
  have p440 : 1 < m.q 750 := Classical.byContradiction (fun tmp => c1368 m p347 tmp)
  have p363 : 1 < m.q 687 := Classical.byContradiction (fun tmp => c1370 m p347 tmp)
  have n649 : ¬ m.v 174 ≤ m.v 86 := (fun tmp => c1375 m p347 tmp)
  have n438 : ¬ m.q 238 < 1 := (fun tmp => c916 m p348 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n444 : ¬ m.v 238 ≤ m.v 30 := (fun tmp => c929 m p348 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have n367 : ¬ m.v 175 ≤ m.v 23 := (fun tmp => c765 m p208 tmp)
  have n369 : ¬ m.v 175 ≤ m.v 21 := (fun tmp => c769 m p208 tmp)
  have n373 : ¬ m.v 47 ≤ m.v 21 := (fun tmp => c777 m p208 tmp)
  have n375 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c781 m p208 tmp)
  have p356 : m.v 22 ≤ m.v 46 := Classical.byContradiction (fun tmp => c741 m p346 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1564 m p440 tmp)
  have n739 : ¬ m.v 238 ≤ m.v 93 := (fun tmp => c1573 m p440 tmp)
  have n661 : ¬ m.v 175 ≤ m.v 111 := (fun tmp => c1403 m p363 tmp)
  have n679 : ¬ m.v 183 ≤ m.v 86 := (fun tmp => c113728 m tmp n649)
  have n2466 : ¬ m.v 247 ≤ m.v 86 := (fun tmp => c113753 m tmp n649)
  have p447 : m.v 29 ≤ m.v 238 := Classical.byContradiction (fun tmp => c115996 m tmp n438)
  have p380 : 1 < m.q 247 := Classical.byContradiction (fun tmp => c958 m p364 tmp)
  have n458 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c959 m p364 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have n2059 : ¬ m.v 311 ≤ m.v 30 := (fun tmp => c105451 m tmp n444)
  have n385 : ¬ m.v 183 ≤ m.v 22 := (fun tmp => c801 m p224 tmp)
  have n389 : ¬ m.v 55 ≤ m.v 22 := (fun tmp => c809 m p224 tmp)
  have p366 : m.v 47 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n365)
  have n1763 : ¬ m.v 303 ≤ m.v 23 := (fun tmp => c114013 m tmp n367)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => neg_trans tmp p2006 n369)
  have n3496 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p3113 n373)
  have n3186 : ¬ m.v 23 ≤ m.v 28 := (fun tmp => neg_trans tmp p3113 n375)
  have p1675 : m.v 158 ≤ m.v 46 := Classical.byContradiction (fun tmp => c123599 m tmp p356)
  have n748 : ¬ m.q 751 = 1 := (fun tmp => c1591 m p456 tmp)
  have p472 : 1 < m.q 759 := Classical.byContradiction (fun tmp => c1598 m p456 tmp)
  have n760 : ¬ m.v 95 ≤ m.v 93 := (fun tmp => c1619 m p456 tmp)
  have n2797 : ¬ m.v 303 ≤ m.v 93 := (fun tmp => c105433 m tmp n739)
  have n2626 : ¬ m.v 183 ≤ m.v 111 := (fun tmp => c113962 m tmp n661)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => neg_trans tmp p2353 n679)
  have n2071 : ¬ m.v 247 ≤ m.v 38 := (fun tmp => neg_trans tmp p1119 n2466)
  have p2031 : m.v 37 ≤ m.v 238 := Classical.byContradiction (fun tmp => c119612 m tmp p447)
  have p2019 : m.v 29 ≤ m.v 302 := Classical.byContradiction (fun tmp => c119096 m tmp p447)
  have n471 : ¬ m.q 247 = 1 := (fun tmp => c985 m p380 tmp)
  have n484 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c1011 m p380 tmp)
  have n2809 : ¬ m.v 239 ≤ m.v 101 := (fun tmp => c125495 m tmp n458)
  have n2737 : ¬ m.v 239 ≤ m.v 103 := (fun tmp => neg_trans tmp p1418 n458)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have n2266 : ¬ m.v 31 ≤ m.v 229 := (fun tmp => c115733 m tmp n468)
  have n3519 : ¬ m.v 31 ≤ m.v 37 := (fun tmp => c119399 m tmp n468)
  have n2062 : ¬ m.v 30 = m.v 311 := (fun tmp => neg_eq_right tmp n2059)
  have n3537 : ¬ m.v 183 ≤ m.v 156 := (fun tmp => neg_trans tmp p2043 n385)
  have n3533 : ¬ m.v 55 ≤ m.v 28 := (fun tmp => neg_trans tmp p3150 n389)
  have p2107 : m.v 47 ≤ m.v 247 := Classical.byContradiction (fun tmp => c110195 m p366 tmp)
  have n2725 : ¬ m.v 303 ≤ m.v 95 := (fun tmp => neg_trans tmp p1072 n1763)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => c114002 m tmp n3500)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => c114039 m tmp n3500)
  have n2168 : ¬ m.v 311 ≤ m.v 28 := (fun tmp => c110231 m tmp n3496)
  have n2279 : ¬ m.v 247 ≤ m.v 28 := (fun tmp => neg_trans p2107 tmp n3496)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => c106923 m p1668 p1675 tmp)
  have n775 : ¬ m.v 95 ≤ m.v 94 := (fun tmp => c1651 m p472 tmp)
  have p761 : m.v 93 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n760)
  have n2801 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_right tmp n2797)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have n2074 : ¬ m.v 38 = m.v 247 := (fun tmp => neg_eq_right tmp n2071)
  have n2037 : ¬ m.v 39 = m.v 247 := (fun tmp => c5063 m tmp p2031)
  have n2025 : ¬ m.v 31 = m.v 311 := (fun tmp => c5037 m tmp p2019)
  have p485 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n484)
  have n2303 : ¬ m.v 31 ≤ m.v 230 := (fun tmp => c119491 m tmp n484)
  have n3556 : ¬ m.v 31 ≤ m.v 38 := (fun tmp => c119418 m tmp n484)
  have n2813 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_right tmp n2809)
  have n2740 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_right tmp n2737)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_left tmp n2266)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => neg_eq_right tmp n3537)
  have n3531 : ¬ m.v 28 = m.v 55 := (fun tmp => neg_eq_right tmp n3533)
  have n2728 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_right tmp n2725)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have n2172 : ¬ m.v 28 = m.v 311 := (fun tmp => neg_eq_right tmp n2168)
  have n2283 : ¬ m.v 28 = m.v 247 := (fun tmp => neg_eq_right tmp n2279)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n1672 tmp)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c119649 m tmp n1672)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119621 m tmp n1672)
  have p776 : m.v 94 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n775)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => neg_trans p485 tmp n1820)
  have n2308 : ¬ m.v 31 = m.v 230 := (fun tmp => neg_eq_left tmp n2303)
  have n3555 : ¬ m.v 31 = m.v 38 := (fun tmp => neg_eq_left tmp n3556)
  have p2709 : m.v 158 ≤ m.v 95 := Classical.byContradiction (fun tmp => c123699 m tmp p776)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c126456 m tmp p3150)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1528 m p425 tmp)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have n722 : ¬ m.v 231 ≤ m.v 95 := (fun tmp => c1535 m p425 tmp)
  have p703 : m.q 742 = 1 := Classical.byContradiction (fun tmp => c126277 m p425 n2779 tmp)
  have p2753 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c126099 m tmp p761 n748 n2740 p425 n2801 n2813 n2728)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => c125246 m tmp n720)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => neg_trans tmp p2709 n722)
  have n702 : ¬ m.q 742 < 1 := (fun tmp => c1492 m tmp p703)
  have p706 : m.v 102 ≤ m.v 230 := Classical.byContradiction (fun tmp => c1501 m p703 tmp)
  have p2750 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2753 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n3549 : ¬ m.v 167 ≤ m.v 158 := (fun tmp => c113504 m tmp n873)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1493 m n702 tmp)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => c124167 m tmp p706)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => neg_trans tmp p2750 n2626)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => neg_eq_right tmp n3549)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => neg_eq_left tmp n3156)
  have p3413 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c116043 m tmp n3197 n3160 n3541 n3553 n3282 n3393 n3405 n3294 p874 p854 n866 n852)
  have n596 : ¬ m.v 83 ≤ m.v 159 := (fun tmp => neg_trans tmp p3413 n2535)
  have n590 : ¬ m.q 671 = 1 := (fun tmp => c1251 m tmp n596)
  have n206 : ¬ m.q 111 < 1 := (fun tmp => c126453 m tmp n590 p465 n1115)
  have p424 : m.q 231 = 1 := Classical.byContradiction (fun tmp => c126228 m n2172 tmp p704 p1114 p364 n1863 n2271 n3186 n2025 n2074 n2037 n3531 n3519 n2062 n471 n2283 n1746 p485 p1673 n2308 n3555)
  have p436 : m.v 31 ≤ m.v 28 := Classical.byContradiction (fun tmp => c914 m p424 tmp)
  have p1294 : m.v 111 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126444 m p424 tmp n2728 n2740 n2813 n2801 p761 n748)
  have n2878 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => neg_trans tmp p436 n2742)
  have p2879 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p436 p2743 tmp)
  have n215 : ¬ m.v 13 ≤ m.v 111 := (fun tmp => neg_trans tmp p1294 n2878)
  have p214 : m.v 111 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p1294 p2879 tmp)
  have n207 : ¬ m.q 111 = 1 := (fun tmp => c437 m tmp n215)
  have n178 : ¬ 1 < m.q 111 := (fun tmp => c435 m tmp p214)
  exact c419 m n178 n206 n207

theorem c126458 (m : Model) : m.v 22 = m.v 28 → False := by
  intro p3148
  have n3150 : ¬ m.v 28 ≤ m.v 22 := (fun tmp => c126457 m tmp)
  exact neg_eq_right p3148 n3150

theorem c126463 (m : Model) : m.q 1253 = 1 → False := by
  intro p838
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => c126458 m tmp)
  have n837 : ¬ m.q 1253 < 1 := (fun tmp => c1784 m tmp p838)
  have p842 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1793 m p838 tmp)
  have p844 : m.v 156 ≤ m.v 229 := Classical.byContradiction (fun tmp => c1797 m p838 tmp)
  have p848 : m.v 156 ≤ m.v 165 := Classical.byContradiction (fun tmp => c1805 m p838 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1785 m n837 tmp)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123529 m tmp p842)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => c123337 m tmp p844)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119927 m tmp p844)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119311 m tmp p844)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c118600 m tmp p848)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have p1642 : m.v 38 = m.v 158 := Classical.byContradiction (fun tmp => c116984 m n852 tmp n3148 n1715 n1826 n2048)
  exact c107387 m p1642 p1640 p1636

theorem c126464 (m : Model) : m.v 21 = m.v 156 → False := by
  intro p2011
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126463 m tmp)
  exact c126095 m p2011 n838

theorem c126465 (m : Model) : ¬ m.q 1253 < 1 → False := by
  intro n837
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126463 m tmp)
  exact c126213 m n838 n837

theorem c126467 (m : Model) : m.v 165 ≤ m.v 229 → False := by
  intro p840
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126465 m tmp)
  exact c1788 m p837 p840

theorem c126469 (m : Model) : m.v 156 ≤ m.v 229 → False := by
  intro p844
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126465 m tmp)
  exact c1796 m p837 p844

theorem c126471 (m : Model) : m.v 156 ≤ m.v 165 → False := by
  intro p848
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126465 m tmp)
  exact c1804 m p837 p848

theorem c126472 (m : Model) : m.v 156 ≤ m.v 157 → False := by
  intro p850
  have p837 : m.q 1253 < 1 := Classical.byContradiction (fun tmp => c126465 m tmp)
  exact c1808 m p837 p850

theorem c126474 (m : Model) : m.v 175 ≤ m.v 229 → False := by
  intro p3191
  have n840 : ¬ m.v 165 ≤ m.v 229 := (fun tmp => c126467 m tmp)
  exact c113193 m p3191 n840

theorem c126475 (m : Model) : m.v 167 ≤ m.v 229 → False := by
  intro p3265
  have n840 : ¬ m.v 165 ≤ m.v 229 := (fun tmp => c126467 m tmp)
  exact c113162 m p3265 n840

theorem c126479 (m : Model) : ¬ m.v 229 ≤ m.v 156 → False := by
  intro n843
  have n844 : ¬ m.v 156 ≤ m.v 229 := (fun tmp => c126469 m tmp)
  exact neg_total n844 n843

theorem c126481 (m : Model) : ¬ m.v 165 ≤ m.v 156 → False := by
  intro n847
  have n848 : ¬ m.v 156 ≤ m.v 165 := (fun tmp => c126471 m tmp)
  exact neg_total n848 n847

theorem c126482 (m : Model) : ¬ m.v 157 ≤ m.v 156 → False := by
  intro n849
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c126472 m tmp)
  exact neg_total n850 n849

theorem c126487 (m : Model) : m.v 175 = m.v 229 → False := by
  intro p3196
  have n3191 : ¬ m.v 175 ≤ m.v 229 := (fun tmp => c126474 m tmp)
  exact neg_eq_left p3196 n3191

theorem c126488 (m : Model) : m.v 167 = m.v 229 → False := by
  intro p3270
  have n3265 : ¬ m.v 167 ≤ m.v 229 := (fun tmp => c126475 m tmp)
  exact neg_eq_left p3270 n3265

theorem c126491 (m : Model) : m.q 231 = 1 → ¬ m.v 29 = m.v 156 → False := by
  intro p424 n1789
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126482 m tmp)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126463 m tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => c126464 m tmp)
  have n423 : ¬ m.q 231 < 1 := (fun tmp => c886 m tmp p424)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => c894 m p424 tmp)
  have p429 : m.v 31 ≤ m.v 231 := Classical.byContradiction (fun tmp => c897 m p424 tmp)
  have p435 : m.v 28 ≤ m.v 39 := Classical.byContradiction (fun tmp => c909 m p424 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c887 m n423 tmp)
  have p2010 : m.v 231 ≤ m.v 47 := Classical.byContradiction (fun tmp => c125157 m tmp p426)
  have p870 : m.v 159 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p285 p429 tmp)
  have p3495 : m.v 28 ≤ m.v 47 := Classical.byContradiction (fun tmp => c118858 m tmp p435)
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c126102 m n838 tmp p425)
  have p1677 : m.v 159 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p870 p2010 tmp)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c752 m tmp p361)
  have n374 : ¬ m.v 21 ≤ m.v 47 := (fun tmp => c778 m p361 tmp)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => c126179 m n208 tmp p1677)
  have n3112 : ¬ m.v 21 ≤ m.v 28 := (fun tmp => neg_trans tmp p3495 n374)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1672)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n1672)
  have n3111 : ¬ m.v 21 = m.v 28 := (fun tmp => neg_eq_left tmp n3112)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1635)
  exact c116983 m n838 n1641 n1789 n2011 n3111 n1678

theorem c126492 (m : Model) : 1 < m.q 743 → m.q 175 < 1 → ¬ m.v 29 = m.v 156 → False := by
  intro p425 p361 n1789
  have p843 : m.v 229 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126479 m tmp)
  have p847 : m.v 165 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126481 m tmp)
  have n3270 : ¬ m.v 167 = m.v 229 := (fun tmp => c126488 m tmp)
  have n3196 : ¬ m.v 175 = m.v 229 := (fun tmp => c126487 m tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126482 m tmp)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126463 m tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => c126464 m tmp)
  have n366 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c762 m p361 tmp)
  have p365 : m.v 175 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n366 tmp)
  have p1788 : m.v 167 ≤ m.v 47 := Classical.byContradiction (fun tmp => c113521 m tmp p365)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c752 m tmp p361)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1528 m p425 tmp)
  have p456 : 1 < m.q 751 := Classical.byContradiction (fun tmp => c1530 m p425 tmp)
  have n720 : ¬ m.v 231 ≤ m.v 103 := (fun tmp => c1531 m p425 tmp)
  have n724 : ¬ m.v 231 ≤ m.v 92 := (fun tmp => c1539 m p425 tmp)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1845 m p719 tmp)
  have p749 : 1 < m.q 1263 := Classical.byContradiction (fun tmp => c1848 m p719 tmp)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have n869 : ¬ m.v 231 ≤ m.v 159 := (fun tmp => c1853 m p719 tmp)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c1857 m p719 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have n875 : ¬ m.v 167 ≤ m.v 156 := (fun tmp => c1865 m p719 tmp)
  have n877 : ¬ m.v 159 ≤ m.v 156 := (fun tmp => c1869 m p719 tmp)
  have n750 : ¬ m.v 239 ≤ m.v 111 := (fun tmp => c1599 m p456 tmp)
  have n3253 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => c125231 m tmp n720)
  have n2871 : ¬ m.v 303 ≤ m.v 92 := (fun tmp => c105254 m tmp n724)
  have n3364 : ¬ m.v 231 ≤ m.v 157 := (fun tmp => c125206 m tmp n724)
  have n894 : ¬ m.q 1263 = 1 := (fun tmp => c1907 m p749 tmp)
  have n3107 : ¬ m.v 239 ≤ m.v 167 := (fun tmp => c105198 m tmp n867)
  have n3095 : ¬ m.v 303 ≤ m.v 159 := (fun tmp => c105264 m tmp n869)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => c105193 m tmp n871)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => c105262 m tmp n871)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => c113533 m n875 tmp)
  have n3512 : ¬ m.v 167 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n875)
  have n3376 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => neg_trans tmp p843 n877)
  have n3524 : ¬ m.v 159 ≤ m.v 165 := (fun tmp => neg_trans tmp p847 n877)
  have n3179 : ¬ m.v 239 ≤ m.v 165 := (fun tmp => c125537 m tmp n750)
  have n3257 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3253)
  have n3167 : ¬ m.v 303 ≤ m.v 157 := (fun tmp => c125882 m tmp n2871)
  have n3368 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_right tmp n3364)
  have n3110 : ¬ m.v 167 = m.v 239 := (fun tmp => neg_eq_right tmp n3107)
  have n3098 : ¬ m.v 159 = m.v 303 := (fun tmp => neg_eq_right tmp n3095)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have p1677 : m.v 159 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p874 p1788 tmp)
  have n3504 : ¬ m.v 156 = m.v 175 := (fun tmp => neg_eq_right tmp n3500)
  have n3516 : ¬ m.v 157 = m.v 167 := (fun tmp => neg_eq_right tmp n3512)
  have n3381 : ¬ m.v 159 = m.v 229 := (fun tmp => neg_eq_left tmp n3376)
  have n3529 : ¬ m.v 159 = m.v 165 := (fun tmp => neg_eq_left tmp n3524)
  have n3183 : ¬ m.v 165 = m.v 239 := (fun tmp => neg_eq_right tmp n3179)
  have n3171 : ¬ m.v 157 = m.v 303 := (fun tmp => neg_eq_right tmp n3167)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => c126179 m n208 tmp p1677)
  have p3123 : m.v 175 = m.v 231 := Classical.byContradiction (fun tmp => c107507 m tmp n3529 n3270 n3245 n3381 n894 n3098 n3171 n3183 n3196 n3110 n838 n3257 n3356 n3368 n3504 n3516 n866)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1672)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n1672)
  have n3111 : ¬ m.v 21 = m.v 28 := (fun tmp => c7714 m tmp p3123)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1635)
  exact c116983 m n838 n1641 n1789 n2011 n3111 n1678


end RectangularCircumradii.Signed.GPEight
