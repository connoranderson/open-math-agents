import GPEightR22

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c126493 (m : Model) : ¬ m.v 37 ≤ m.v 156 → m.q 175 < 1 → ¬ m.v 29 = m.v 156 → False := by
  intro n1672 p361 n1789
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have p287 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126335 m tmp)
  have p295 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126343 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126482 m tmp)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => c126458 m tmp)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126463 m tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => c126464 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c126303 m tmp)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c126492 m tmp p361 n1789)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have n1844 : ¬ m.v 28 ≤ m.v 159 := (fun tmp => neg_trans tmp p285 n437)
  have n1850 : ¬ m.v 28 = m.v 159 := (fun tmp => neg_eq_left tmp n1844)
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c752 m tmp p361)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c691 m tmp n208)
  have n334 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c694 m p329 tmp)
  have p333 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n334 tmp)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n1733 : ¬ m.v 28 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n435)
  have n1739 : ¬ m.v 28 = m.v 167 := (fun tmp => neg_eq_left tmp n1733)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have n1626 : ¬ m.v 31 ≤ m.v 167 := (fun tmp => neg_trans tmp p333 n433)
  have n1630 : ¬ m.v 31 = m.v 167 := (fun tmp => neg_eq_left tmp n1626)
  have n372 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c774 m p361 tmp)
  have p371 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n372 tmp)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => c120026 m tmp p371)
  have p3163 : m.v 39 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p339 p295 tmp)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n1832 : ¬ m.v 19 ≤ m.v 231 := (fun tmp => neg_trans p3163 tmp n427)
  have n1838 : ¬ m.v 19 = m.v 231 := (fun tmp => neg_eq_left tmp n1832)
  have n342 : ¬ m.v 20 ≤ m.v 39 := (fun tmp => c710 m p329 tmp)
  have p341 : m.v 39 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n342 tmp)
  have n1721 : ¬ m.v 20 ≤ m.v 231 := (fun tmp => neg_trans p341 tmp n427)
  have n1727 : ¬ m.v 20 = m.v 231 := (fun tmp => neg_eq_left tmp n1721)
  have n1614 : ¬ m.v 23 ≤ m.v 231 := (fun tmp => neg_trans p339 tmp n427)
  have n1618 : ¬ m.v 23 = m.v 231 := (fun tmp => neg_eq_left tmp n1614)
  have p432 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n433 tmp)
  have p426 : m.v 231 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n427 tmp)
  have n376 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c782 m p361 tmp)
  have n344 : ¬ m.v 20 ≤ m.v 23 := (fun tmp => c118310 m tmp n376)
  have n2066 : ¬ m.v 20 ≤ m.v 159 := (fun tmp => neg_trans tmp p287 n344)
  have n2072 : ¬ m.v 20 = m.v 159 := (fun tmp => neg_eq_left tmp n2066)
  have n3174 : ¬ m.v 20 ≤ m.v 31 := (fun tmp => neg_trans tmp p291 n344)
  have n3173 : ¬ m.v 20 = m.v 31 := (fun tmp => neg_eq_left tmp n3174)
  have n340 : ¬ m.v 23 ≤ m.v 39 := (fun tmp => c118736 m tmp n372)
  have n3162 : ¬ m.v 19 ≤ m.v 39 := (fun tmp => neg_trans p295 tmp n340)
  have n3161 : ¬ m.v 19 = m.v 39 := (fun tmp => neg_eq_left tmp n3162)
  have n368 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c766 m p361 tmp)
  have n336 : ¬ m.v 23 ≤ m.v 167 := (fun tmp => c109069 m tmp n368)
  have n2054 : ¬ m.v 19 ≤ m.v 167 := (fun tmp => neg_trans p295 tmp n336)
  have n2060 : ¬ m.v 19 = m.v 167 := (fun tmp => neg_eq_left tmp n2054)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c686 m p329 tmp)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c126491 m tmp n1789)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1672)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n1672 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119636 m tmp n1672)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c119582 m tmp n1672)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119621 m tmp n1672)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n1672)
  have p1710 : m.v 156 ≤ m.v 38 := Classical.byContradiction (fun tmp => c123211 m tmp p1673)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1635)
  have n851 : ¬ m.q 1254 < 1 := (fun tmp => c126203 m tmp n3148 n2048 n1715 n1826 p1710)
  have p3111 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c116983 m n838 n1641 n1789 n2011 tmp n1678)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1817 m n851 tmp)
  have p3112 : m.v 21 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p3111 tmp)
  have p3185 : m.v 23 = m.v 28 := Classical.byContradiction (fun tmp => c115881 m p719 n1630 n1838 n1727 n1618 n2060 n1739 p432 p426 p339 n3173 n2072 n330 n3161 tmp n1850 n283 n424)
  have n3187 : ¬ m.v 28 ≤ m.v 23 := (fun tmp => neg_trans p3112 tmp n376)
  exact neg_eq_right p3185 n3187

theorem c126494 (m : Model) : m.q 175 < 1 → ¬ m.v 29 = m.v 156 → False := by
  intro p361 n1789
  have n208 : ¬ 1 < m.q 175 := (fun tmp => c752 m tmp p361)
  have p206 : m.q 111 < 1 := Classical.byContradiction (fun tmp => c423 m tmp n208)
  have n211 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c428 m p206 tmp)
  have p210 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n211 tmp)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c126492 m tmp p361 n1789)
  have n331 : ¬ 1 < m.q 679 := (fun tmp => c1336 m tmp n425)
  have p589 : m.q 671 < 1 := Classical.byContradiction (fun tmp => c1239 m tmp n331)
  have n592 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c1242 m p589 tmp)
  have p591 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have p1672 : m.v 37 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126493 m tmp p361 n1789)
  have n1677 : ¬ m.v 159 ≤ m.v 47 := (fun tmp => c126179 m n208 p1672 tmp)
  have p1676 : m.v 47 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n1677)
  have n1307 : ¬ m.v 95 ≤ m.v 47 := (fun tmp => neg_trans p591 tmp n1677)
  have p2416 : m.v 111 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p210 p1676 tmp)
  have n757 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => neg_trans tmp p210 n1307)
  have p748 : m.q 751 = 1 := Classical.byContradiction (fun tmp => c126244 m tmp p2416)
  exact c1613 m p748 n757

theorem c126495 (m : Model) : m.v 37 ≤ m.v 156 → m.v 159 ≤ m.v 47 → False := by
  intro p1672 p1677
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => c115907 m tmp p1677 p1672)
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => c115906 m tmp p1677 p1672)
  have n1668 : ¬ m.v 13 = m.v 83 := (fun tmp => c106945 m tmp p1672 p1677)
  exact c116969 m n1298 n1086 n1150 n1668

theorem c126496 (m : Model) : ¬ m.v 29 ≤ m.v 156 → False := by
  intro n1783
  have p293 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126341 m tmp)
  have p1362 : m.v 87 ≤ m.v 19 := Classical.byContradiction (fun tmp => c126414 m tmp)
  have p291 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c126340 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  have p849 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126482 m tmp)
  have n2011 : ¬ m.v 21 = m.v 156 := (fun tmp => c126464 m tmp)
  have n3148 : ¬ m.v 22 = m.v 28 := (fun tmp => c126458 m tmp)
  have n840 : ¬ m.v 165 ≤ m.v 229 := (fun tmp => c126467 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c126303 m tmp)
  have n850 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c126472 m tmp)
  have n838 : ¬ m.q 1253 = 1 := (fun tmp => c126463 m tmp)
  have n1789 : ¬ m.v 29 = m.v 156 := (fun tmp => neg_eq_left tmp n1783)
  have p1784 : m.v 156 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n1783 tmp)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c126491 m tmp n1789)
  have n361 : ¬ m.q 175 < 1 := (fun tmp => c126494 m tmp n1789)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c757 m n361 tmp)
  have n425 : ¬ 1 < m.q 743 := (fun tmp => c126102 m n838 n361 tmp)
  have n462 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c967 m p364 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have p423 : m.q 231 < 1 := Classical.byContradiction (fun tmp => c887 m tmp n425)
  have n332 : ¬ 1 < m.q 231 := (fun tmp => c888 m tmp n425)
  have p631 : m.q 679 < 1 := Classical.byContradiction (fun tmp => c1335 m tmp n425)
  have n2057 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => c105675 m tmp n462)
  have n3352 : ¬ m.v 239 ≤ m.v 156 := (fun tmp => neg_trans tmp p1784 n462)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have n427 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c892 m p423 tmp)
  have n429 : ¬ m.v 31 ≤ m.v 231 := (fun tmp => c896 m p423 tmp)
  have n431 : ¬ m.v 28 ≤ m.v 231 := (fun tmp => c900 m p423 tmp)
  have n433 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c904 m p423 tmp)
  have n435 : ¬ m.v 28 ≤ m.v 39 := (fun tmp => c908 m p423 tmp)
  have n437 : ¬ m.v 28 ≤ m.v 31 := (fun tmp => c912 m p423 tmp)
  have p329 : m.q 167 < 1 := Classical.byContradiction (fun tmp => c689 m tmp n332)
  have n636 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c1344 m p631 tmp)
  have n3241 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => neg_trans tmp p1784 n2057)
  have n3356 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_right tmp n3352)
  have p1677 : m.v 159 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p285 p465 tmp)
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
  have n3245 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3241)
  have n1618 : ¬ m.v 23 = m.v 231 := (fun tmp => neg_eq_left tmp n1614)
  have n1838 : ¬ m.v 19 = m.v 231 := (fun tmp => neg_eq_left tmp n1832)
  have n1727 : ¬ m.v 20 = m.v 231 := (fun tmp => neg_eq_left tmp n1721)
  have p339 : m.v 39 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p432 p291 tmp)
  have n1626 : ¬ m.v 31 ≤ m.v 167 := (fun tmp => neg_trans p432 tmp n334)
  have n3161 : ¬ m.v 19 = m.v 39 := (fun tmp => neg_eq_left tmp n3162)
  have n1733 : ¬ m.v 28 ≤ m.v 167 := (fun tmp => neg_trans p434 tmp n334)
  have n3173 : ¬ m.v 20 = m.v 31 := (fun tmp => neg_eq_left tmp n3174)
  have n2066 : ¬ m.v 20 ≤ m.v 159 := (fun tmp => neg_trans tmp p285 n3174)
  have n1850 : ¬ m.v 28 = m.v 159 := (fun tmp => neg_eq_left tmp n1844)
  have n2060 : ¬ m.v 19 = m.v 167 := (fun tmp => neg_eq_left tmp n2054)
  have n1630 : ¬ m.v 31 = m.v 167 := (fun tmp => neg_eq_left tmp n1626)
  have n1739 : ¬ m.v 28 = m.v 167 := (fun tmp => neg_eq_left tmp n1733)
  have n2072 : ¬ m.v 20 = m.v 159 := (fun tmp => neg_eq_left tmp n2066)
  have n1672 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => c126495 m tmp p1677)
  have n1678 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1672)
  have p1673 : m.v 156 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n1672 tmp)
  have n1709 : ¬ m.v 38 ≤ m.v 156 := (fun tmp => c119636 m tmp n1672)
  have n2042 : ¬ m.v 22 ≤ m.v 156 := (fun tmp => c119582 m tmp n1672)
  have n1820 : ¬ m.v 30 ≤ m.v 156 := (fun tmp => c119621 m tmp n1672)
  have n1635 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans tmp p849 n1672)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => c115854 m tmp p1673 p285)
  have p1636 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p849 p1673 tmp)
  have n1715 : ¬ m.v 38 = m.v 156 := (fun tmp => neg_eq_left tmp n1709)
  have n2048 : ¬ m.v 22 = m.v 156 := (fun tmp => neg_eq_left tmp n2042)
  have n1826 : ¬ m.v 30 = m.v 156 := (fun tmp => neg_eq_left tmp n1820)
  have n1641 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1635)
  have n1642 : ¬ m.v 38 = m.v 158 := (fun tmp => c107387 m tmp p1640 p1636)
  have p3111 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c116983 m n838 n1641 n1789 n2011 tmp n1678)
  have p852 : m.q 1254 = 1 := Classical.byContradiction (fun tmp => c116984 m tmp n1642 n3148 n1715 n1826 n2048)
  have n3123 : ¬ m.v 175 = m.v 231 := (fun tmp => c7714 m p3111 tmp)
  have p862 : m.v 156 ≤ m.v 166 := Classical.byContradiction (fun tmp => c1837 m p852 tmp)
  have p3504 : m.v 156 = m.v 175 := Classical.byContradiction (fun tmp => c115958 m p852 n850 n840 n838 n2072 n1850 n330 n1630 n1618 n1739 n2060 p339 n3173 n283 n3161 n1727 n1838 n3123 p432 p426 n424 n3356 n3245 tmp)
  have n3500 : ¬ m.v 175 ≤ m.v 156 := (fun tmp => c113921 m tmp p862)
  exact neg_eq_right p3504 n3500

theorem c126501 (m : Model) : ¬ m.v 37 ≤ m.v 156 → False := by
  intro n1672
  have p1783 : m.v 29 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126496 m tmp)
  exact c119607 m p1783 n1672

theorem c126505 (m : Model) : m.v 83 ≤ m.v 29 → False := by
  intro p1152
  have p1783 : m.v 29 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126496 m tmp)
  exact c120586 m p1152 p1783

theorem c126514 (m : Model) : m.v 159 ≤ m.v 47 → False := by
  intro p1677
  have p1672 : m.v 37 ≤ m.v 156 := Classical.byContradiction (fun tmp => c126501 m tmp)
  exact c126495 m p1672 p1677

theorem c126517 (m : Model) : m.v 29 = m.v 83 → False := by
  intro p1150
  have n1152 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => c126505 m tmp)
  exact neg_eq_right p1150 n1152

theorem c126521 (m : Model) : ¬ m.v 47 ≤ m.v 159 → False := by
  intro n1676
  have n1677 : ¬ m.v 159 ≤ m.v 47 := (fun tmp => c126514 m tmp)
  exact neg_total n1676 n1677

theorem c126535 (m : Model) : ¬ m.v 13 ≤ m.v 83 → False := by
  intro n1669
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => c126517 m tmp)
  exact c126447 m n1669 n1150

theorem c126541 (m : Model) : ¬ m.v 47 ≤ m.v 31 → False := by
  intro n464
  have p1676 : m.v 47 ≤ m.v 159 := Classical.byContradiction (fun tmp => c126521 m tmp)
  have p285 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126333 m tmp)
  exact neg_trans p1676 p285 n464

theorem c126589 (m : Model) : m.v 83 ≤ m.v 21 → False := by
  intro p1300
  have p1669 : m.v 13 ≤ m.v 83 := Classical.byContradiction (fun tmp => c126535 m tmp)
  exact c108093 m p1669 p1300

theorem c126616 (m : Model) : 1 < m.q 239 → False := by
  intro p364
  have p464 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => c126541 m tmp)
  exact c971 m p364 p464

theorem c126665 (m : Model) : m.v 21 = m.v 83 → False := by
  intro p1298
  have n1300 : ¬ m.v 83 ≤ m.v 21 := (fun tmp => c126589 m tmp)
  exact neg_eq_right p1298 n1300

theorem c126678 (m : Model) : ¬ m.q 175 < 1 → False := by
  intro n361
  have n364 : ¬ 1 < m.q 239 := (fun tmp => c126616 m tmp)
  exact c757 m n361 n364

theorem c126693 (m : Model) : ¬ m.v 13 = m.v 83 → False := by
  intro n1668
  have n1298 : ¬ m.v 21 = m.v 83 := (fun tmp => c126665 m tmp)
  have n1086 : ¬ m.v 29 = m.v 85 := (fun tmp => c126441 m tmp)
  have n1150 : ¬ m.v 29 = m.v 83 := (fun tmp => c126517 m tmp)
  exact c116969 m n1298 n1086 n1150 n1668

theorem c126700 (m : Model) : ¬ m.v 29 = m.v 156 → False := by
  intro n1789
  have p361 : m.q 175 < 1 := Classical.byContradiction (fun tmp => c126678 m tmp)
  exact c126494 m p361 n1789

theorem c126751 (m : Model) : ¬ m.v 83 ≤ m.v 13 → False := by
  intro n1670
  have p1668 : m.v 13 = m.v 83 := Classical.byContradiction (fun tmp => c126693 m tmp)
  exact neg_eq_right p1668 n1670

theorem c126779 (m : Model) : ¬ m.outer 165 → False := by
  intro n1782
  have p1789 : m.v 29 = m.v 156 := Classical.byContradiction (fun tmp => c126700 m tmp)
  exact c116889 m n1782 p1789

theorem c126934 (m : Model) : ¬ m.v 84 ≤ m.v 13 → False := by
  intro n1781
  have p1670 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126751 m tmp)
  exact c120827 m n1781 p1670

theorem c126987 (m : Model) : False := by
  have p1782 : m.outer 165 := Classical.byContradiction (fun tmp => c126779 m tmp)
  have p1781 : m.v 84 ≤ m.v 13 := Classical.byContradiction (fun tmp => c126934 m tmp)
  have p1789 : m.v 29 = m.v 156 := Classical.byContradiction (fun tmp => c126700 m tmp)
  exact c4450 m p1789 p1782 p1781


end RectangularCircumradii.Signed.GPEight
