import NineG0
import NineG1
import NineG2
import NineG3
import NineG4
import NineG5
import NineG6
import NineG7
import NineG8
import NineG9
import NineG10
import NineG11
import NineG12
import NineG13
import NineG14
import NineG15
import NineG16
import NineG17
import NineG18
import NineG19

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c277086 (m : Model) : ¬ 1 < m.q 2563 → False := by
  intro n1544
  have n1677 : ¬ m.q 2562 < 1 := (fun tmp => c4099 m tmp)
  exact c3633 m n1677 n1544

theorem c277088 (m : Model) : m.q 2563 = 1 → False := by
  intro p1692
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3661 m p1544 p1692

theorem c277089 (m : Model) : ¬ 1 < m.q 2572 → False := by
  intro n1574
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3664 m p1544 n1574

theorem c277090 (m : Model) : ¬ 1 < m.q 2564 → False := by
  intro n1559
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3666 m p1544 n1559

theorem c277091 (m : Model) : m.v 376 ≤ m.v 295 → False := by
  intro p1693
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3667 m p1544 p1693

theorem c277092 (m : Model) : m.v 376 ≤ m.v 286 → False := by
  intro p1695
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3671 m p1544 p1695

theorem c277093 (m : Model) : m.v 376 ≤ m.v 284 → False := by
  intro p1697
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3675 m p1544 p1697

theorem c277094 (m : Model) : m.v 295 ≤ m.v 286 → False := by
  intro p1699
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3679 m p1544 p1699

theorem c277095 (m : Model) : m.v 295 ≤ m.v 284 → False := by
  intro p1701
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3683 m p1544 p1701

theorem c277096 (m : Model) : m.v 286 ≤ m.v 284 → False := by
  intro p1703
  have p1544 : 1 < m.q 2563 := Classical.byContradiction (fun tmp => c277086 m tmp)
  exact c3687 m p1544 p1703

theorem c277098 (m : Model) : m.q 2572 = 1 → False := by
  intro p1720
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3723 m p1574 p1720

theorem c277099 (m : Model) : ¬ 1 < m.q 2653 → False := by
  intro n1619
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3726 m p1574 n1619

theorem c277100 (m : Model) : ¬ 1 < m.q 2573 → False := by
  intro n1589
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3728 m p1574 n1589

theorem c277101 (m : Model) : m.v 385 ≤ m.v 304 → False := by
  intro p1721
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3729 m p1574 p1721

theorem c277102 (m : Model) : m.v 385 ≤ m.v 286 → False := by
  intro p1723
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3733 m p1574 p1723

theorem c277104 (m : Model) : m.v 304 ≤ m.v 286 → False := by
  intro p1727
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3741 m p1574 p1727

theorem c277106 (m : Model) : m.v 286 ≤ m.v 285 → False := by
  intro p1731
  have p1574 : 1 < m.q 2572 := Classical.byContradiction (fun tmp => c277089 m tmp)
  exact c3749 m p1574 p1731

theorem c277108 (m : Model) : m.q 2564 = 1 → False := by
  intro p1706
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3693 m p1559 p1706

theorem c277109 (m : Model) : m.v 377 ≤ m.v 296 → False := by
  intro p1707
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3697 m p1559 p1707

theorem c277110 (m : Model) : m.v 377 ≤ m.v 287 → False := by
  intro p1709
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3701 m p1559 p1709

theorem c277111 (m : Model) : m.v 377 ≤ m.v 284 → False := by
  intro p1711
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3705 m p1559 p1711

theorem c277112 (m : Model) : m.v 296 ≤ m.v 287 → False := by
  intro p1713
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3709 m p1559 p1713

theorem c277113 (m : Model) : m.v 296 ≤ m.v 284 → False := by
  intro p1715
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3713 m p1559 p1715

theorem c277114 (m : Model) : m.v 287 ≤ m.v 284 → False := by
  intro p1717
  have p1559 : 1 < m.q 2564 := Classical.byContradiction (fun tmp => c277090 m tmp)
  exact c3717 m p1559 p1717

theorem c277116 (m : Model) : m.q 2653 = 1 → False := by
  intro p1762
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3817 m p1619 p1762

theorem c277117 (m : Model) : ¬ 1 < m.q 3382 → False := by
  intro n1763
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3820 m p1619 n1763

theorem c277118 (m : Model) : ¬ 1 < m.q 2654 → False := by
  intro n1634
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3822 m p1619 n1634

theorem c277120 (m : Model) : m.v 466 ≤ m.v 295 → False := by
  intro p1766
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3827 m p1619 p1766

theorem c277121 (m : Model) : m.v 466 ≤ m.v 294 → False := by
  intro p1768
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3831 m p1619 p1768

theorem c277122 (m : Model) : m.v 304 ≤ m.v 295 → False := by
  intro p1770
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3835 m p1619 p1770

theorem c277123 (m : Model) : m.v 304 ≤ m.v 294 → False := by
  intro p1772
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3839 m p1619 p1772

theorem c277124 (m : Model) : m.v 295 ≤ m.v 294 → False := by
  intro p1774
  have p1619 : 1 < m.q 2653 := Classical.byContradiction (fun tmp => c277099 m tmp)
  exact c3843 m p1619 p1774

theorem c277126 (m : Model) : m.q 2573 = 1 → False := by
  intro p1734
  have p1589 : 1 < m.q 2573 := Classical.byContradiction (fun tmp => c277100 m tmp)
  exact c3755 m p1589 p1734

theorem c277127 (m : Model) : ¬ 1 < m.q 2582 → False := by
  intro n1604
  have p1589 : 1 < m.q 2573 := Classical.byContradiction (fun tmp => c277100 m tmp)
  exact c3760 m p1589 n1604

theorem c277128 (m : Model) : m.v 386 ≤ m.v 305 → False := by
  intro p1735
  have p1589 : 1 < m.q 2573 := Classical.byContradiction (fun tmp => c277100 m tmp)
  exact c3761 m p1589 p1735

theorem c277129 (m : Model) : m.v 386 ≤ m.v 287 → False := by
  intro p1737
  have p1589 : 1 < m.q 2573 := Classical.byContradiction (fun tmp => c277100 m tmp)
  exact c3765 m p1589 p1737

theorem c277131 (m : Model) : m.v 305 ≤ m.v 287 → False := by
  intro p1741
  have p1589 : 1 < m.q 2573 := Classical.byContradiction (fun tmp => c277100 m tmp)
  exact c3773 m p1589 p1741

theorem c277133 (m : Model) : m.v 287 ≤ m.v 285 → False := by
  intro p1745
  have p1589 : 1 < m.q 2573 := Classical.byContradiction (fun tmp => c277100 m tmp)
  exact c3781 m p1589 p1745

theorem c277135 (m : Model) : m.q 3382 = 1 → False := by
  intro p1822
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3943 m p1763 p1822

theorem c277136 (m : Model) : ¬ 1 < m.q 3383 → False := by
  intro n1778
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3946 m p1763 n1778

theorem c277137 (m : Model) : m.v 466 ≤ m.v 385 → False := by
  intro p1823
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3947 m p1763 p1823

theorem c277138 (m : Model) : m.v 466 ≤ m.v 376 → False := by
  intro p1825
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3951 m p1763 p1825

theorem c277139 (m : Model) : m.v 466 ≤ m.v 375 → False := by
  intro p1827
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3955 m p1763 p1827

theorem c277140 (m : Model) : m.v 385 ≤ m.v 376 → False := by
  intro p1829
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3959 m p1763 p1829

theorem c277141 (m : Model) : m.v 385 ≤ m.v 375 → False := by
  intro p1831
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3963 m p1763 p1831

theorem c277142 (m : Model) : m.v 376 ≤ m.v 375 → False := by
  intro p1833
  have p1763 : 1 < m.q 3382 := Classical.byContradiction (fun tmp => c277117 m tmp)
  exact c3967 m p1763 p1833

theorem c277144 (m : Model) : m.q 2654 = 1 → False := by
  intro p1777
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3849 m p1634 p1777

theorem c277145 (m : Model) : ¬ 1 < m.q 2663 → False := by
  intro n1649
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3854 m p1634 n1649

theorem c277146 (m : Model) : m.v 467 ≤ m.v 305 → False := by
  intro p1779
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3855 m p1634 p1779

theorem c277147 (m : Model) : m.v 467 ≤ m.v 296 → False := by
  intro p1781
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3859 m p1634 p1781

theorem c277148 (m : Model) : m.v 467 ≤ m.v 294 → False := by
  intro p1783
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3863 m p1634 p1783

theorem c277149 (m : Model) : m.v 305 ≤ m.v 296 → False := by
  intro p1785
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3867 m p1634 p1785

theorem c277150 (m : Model) : m.v 305 ≤ m.v 294 → False := by
  intro p1787
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3871 m p1634 p1787

theorem c277151 (m : Model) : m.v 296 ≤ m.v 294 → False := by
  intro p1789
  have p1634 : 1 < m.q 2654 := Classical.byContradiction (fun tmp => c277118 m tmp)
  exact c3875 m p1634 p1789

theorem c277153 (m : Model) : m.q 2582 = 1 → False := by
  intro p1748
  have p1604 : 1 < m.q 2582 := Classical.byContradiction (fun tmp => c277127 m tmp)
  exact c3787 m p1604 p1748

theorem c277154 (m : Model) : m.v 395 ≤ m.v 314 → False := by
  intro p1749
  have p1604 : 1 < m.q 2582 := Classical.byContradiction (fun tmp => c277127 m tmp)
  exact c3791 m p1604 p1749

theorem c277156 (m : Model) : m.v 395 ≤ m.v 286 → False := by
  intro p1753
  have p1604 : 1 < m.q 2582 := Classical.byContradiction (fun tmp => c277127 m tmp)
  exact c3799 m p1604 p1753

theorem c277158 (m : Model) : m.v 314 ≤ m.v 286 → False := by
  intro p1757
  have p1604 : 1 < m.q 2582 := Classical.byContradiction (fun tmp => c277127 m tmp)
  exact c3807 m p1604 p1757

theorem c277159 (m : Model) : m.v 287 ≤ m.v 286 → False := by
  intro p1759
  have p1604 : 1 < m.q 2582 := Classical.byContradiction (fun tmp => c277127 m tmp)
  exact c3811 m p1604 p1759

theorem c277161 (m : Model) : m.q 3383 = 1 → False := by
  intro p1836
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3973 m p1778 p1836

theorem c277162 (m : Model) : ¬ 1 < m.q 3392 → False := by
  intro n1793
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3976 m p1778 n1793

theorem c277163 (m : Model) : m.v 467 ≤ m.v 386 → False := by
  intro p1837
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3977 m p1778 p1837

theorem c277164 (m : Model) : m.v 467 ≤ m.v 377 → False := by
  intro p1839
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3981 m p1778 p1839

theorem c277165 (m : Model) : m.v 467 ≤ m.v 375 → False := by
  intro p1841
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3985 m p1778 p1841

theorem c277166 (m : Model) : m.v 386 ≤ m.v 377 → False := by
  intro p1843
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3989 m p1778 p1843

theorem c277167 (m : Model) : m.v 386 ≤ m.v 375 → False := by
  intro p1845
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3993 m p1778 p1845

theorem c277168 (m : Model) : m.v 377 ≤ m.v 375 → False := by
  intro p1847
  have p1778 : 1 < m.q 3383 := Classical.byContradiction (fun tmp => c277136 m tmp)
  exact c3997 m p1778 p1847

theorem c277170 (m : Model) : m.q 2663 = 1 → False := by
  intro p1792
  have p1649 : 1 < m.q 2663 := Classical.byContradiction (fun tmp => c277145 m tmp)
  exact c3881 m p1649 p1792

theorem c277171 (m : Model) : ¬ 1 < m.q 2744 → False := by
  intro n1664
  have p1649 : 1 < m.q 2663 := Classical.byContradiction (fun tmp => c277145 m tmp)
  exact c3886 m p1649 n1664

theorem c277174 (m : Model) : m.v 476 ≤ m.v 295 → False := by
  intro p1798
  have p1649 : 1 < m.q 2663 := Classical.byContradiction (fun tmp => c277145 m tmp)
  exact c3895 m p1649 p1798

theorem c277175 (m : Model) : m.v 314 ≤ m.v 296 → False := by
  intro p1800
  have p1649 : 1 < m.q 2663 := Classical.byContradiction (fun tmp => c277145 m tmp)
  exact c3899 m p1649 p1800

theorem c277176 (m : Model) : m.v 314 ≤ m.v 295 → False := by
  intro p1802
  have p1649 : 1 < m.q 2663 := Classical.byContradiction (fun tmp => c277145 m tmp)
  exact c3903 m p1649 p1802

theorem c277177 (m : Model) : m.v 296 ≤ m.v 295 → False := by
  intro p1804
  have p1649 : 1 < m.q 2663 := Classical.byContradiction (fun tmp => c277145 m tmp)
  exact c3907 m p1649 p1804

theorem c277179 (m : Model) : m.q 3392 = 1 → False := by
  intro p1850
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4003 m p1793 p1850

theorem c277180 (m : Model) : ¬ 1 < m.q 3473 → False := by
  intro n1808
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4006 m p1793 n1808

theorem c277181 (m : Model) : m.v 476 ≤ m.v 395 → False := by
  intro p1851
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4007 m p1793 p1851

theorem c277183 (m : Model) : m.v 476 ≤ m.v 376 → False := by
  intro p1855
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4015 m p1793 p1855

theorem c277184 (m : Model) : m.v 395 ≤ m.v 377 → False := by
  intro p1857
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4019 m p1793 p1857

theorem c277185 (m : Model) : m.v 395 ≤ m.v 376 → False := by
  intro p1859
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4023 m p1793 p1859

theorem c277186 (m : Model) : m.v 377 ≤ m.v 376 → False := by
  intro p1861
  have p1793 : 1 < m.q 3392 := Classical.byContradiction (fun tmp => c277162 m tmp)
  exact c4027 m p1793 p1861

theorem c277188 (m : Model) : m.q 2744 = 1 → False := by
  intro p1807
  have p1664 : 1 < m.q 2744 := Classical.byContradiction (fun tmp => c277171 m tmp)
  exact c3913 m p1664 p1807

theorem c277192 (m : Model) : m.v 314 ≤ m.v 305 → False := by
  intro p1815
  have p1664 : 1 < m.q 2744 := Classical.byContradiction (fun tmp => c277171 m tmp)
  exact c3929 m p1664 p1815

theorem c277194 (m : Model) : m.v 305 ≤ m.v 304 → False := by
  intro p1819
  have p1664 : 1 < m.q 2744 := Classical.byContradiction (fun tmp => c277171 m tmp)
  exact c3937 m p1664 p1819

theorem c277196 (m : Model) : m.q 3473 = 1 → False := by
  intro p1864
  have p1808 : 1 < m.q 3473 := Classical.byContradiction (fun tmp => c277180 m tmp)
  exact c4033 m p1808 p1864

theorem c277197 (m : Model) : ¬ 1 < m.q 4202 → False := by
  intro n1865
  have p1808 : 1 < m.q 3473 := Classical.byContradiction (fun tmp => c277180 m tmp)
  exact c4036 m p1808 n1865

theorem c277198 (m : Model) : m.v 557 ≤ m.v 395 → False := by
  intro p1866
  have p1808 : 1 < m.q 3473 := Classical.byContradiction (fun tmp => c277180 m tmp)
  exact c4037 m p1808 p1866

theorem c277199 (m : Model) : m.v 557 ≤ m.v 386 → False := by
  intro p1868
  have p1808 : 1 < m.q 3473 := Classical.byContradiction (fun tmp => c277180 m tmp)
  exact c4041 m p1808 p1868

theorem c277201 (m : Model) : m.v 395 ≤ m.v 386 → False := by
  intro p1872
  have p1808 : 1 < m.q 3473 := Classical.byContradiction (fun tmp => c277180 m tmp)
  exact c4049 m p1808 p1872

theorem c277203 (m : Model) : m.v 386 ≤ m.v 385 → False := by
  intro p1876
  have p1808 : 1 < m.q 3473 := Classical.byContradiction (fun tmp => c277180 m tmp)
  exact c4057 m p1808 p1876

theorem c277205 (m : Model) : m.q 4202 = 1 → False := by
  intro p1879
  have p1865 : 1 < m.q 4202 := Classical.byContradiction (fun tmp => c277197 m tmp)
  exact c4063 m p1865 p1879

theorem c277207 (m : Model) : m.v 557 ≤ m.v 467 → False := by
  intro p1882
  have p1865 : 1 < m.q 4202 := Classical.byContradiction (fun tmp => c277197 m tmp)
  exact c4069 m p1865 p1882

theorem c277209 (m : Model) : m.v 476 ≤ m.v 467 → False := by
  intro p1886
  have p1865 : 1 < m.q 4202 := Classical.byContradiction (fun tmp => c277197 m tmp)
  exact c4077 m p1865 p1886

theorem c277211 (m : Model) : m.v 467 ≤ m.v 466 → False := by
  intro p1890
  have p1865 : 1 < m.q 4202 := Classical.byContradiction (fun tmp => c277197 m tmp)
  exact c4085 m p1865 p1890

theorem c277212 (m : Model) : ¬ m.q 102 < 1 → False := by
  intro n3
  have n5 : ¬ 1 < m.q 103 := (fun tmp => c4118 m tmp)
  exact c5 m n3 n5

theorem c277213 (m : Model) : m.q 102 = 1 → False := by
  intro p4
  have p3 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c277212 m tmp)
  exact c4 m p3 p4

theorem c277214 (m : Model) : m.v 21 ≤ m.v 102 → False := by
  intro p7
  have p3 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c277212 m tmp)
  exact c8 m p3 p7

theorem c277217 (m : Model) : m.v 12 ≤ m.v 21 → False := by
  intro p13
  have p3 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c277212 m tmp)
  exact c20 m p3 p13

theorem c277218 (m : Model) : m.v 11 ≤ m.v 21 → False := by
  intro p15
  have p3 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c277212 m tmp)
  exact c24 m p3 p15

theorem c277219 (m : Model) : m.v 11 ≤ m.v 12 → False := by
  intro p17
  have p3 : m.q 102 < 1 := Classical.byContradiction (fun tmp => c277212 m tmp)
  exact c28 m p3 p17

theorem c277220 (m : Model) : ¬ m.q 103 < 1 → False := by
  intro n18
  have n21 : ¬ 1 < m.q 104 := (fun tmp => c4126 m tmp)
  exact c37 m n18 n21

theorem c277221 (m : Model) : m.q 103 = 1 → False := by
  intro p19
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c34 m p18 p19

theorem c277222 (m : Model) : m.v 22 ≤ m.v 103 → False := by
  intro p23
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c40 m p18 p23

theorem c277223 (m : Model) : m.v 13 ≤ m.v 103 → False := by
  intro p25
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c44 m p18 p25

theorem c277224 (m : Model) : m.v 11 ≤ m.v 103 → False := by
  intro p27
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c48 m p18 p27

theorem c277225 (m : Model) : m.v 13 ≤ m.v 22 → False := by
  intro p29
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c52 m p18 p29

theorem c277226 (m : Model) : m.v 11 ≤ m.v 22 → False := by
  intro p31
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c56 m p18 p31

theorem c277227 (m : Model) : m.v 11 ≤ m.v 13 → False := by
  intro p33
  have p18 : m.q 103 < 1 := Classical.byContradiction (fun tmp => c277220 m tmp)
  exact c60 m p18 p33

theorem c277228 (m : Model) : ¬ m.q 104 < 1 → False := by
  intro n34
  have n36 : ¬ 1 < m.q 113 := (fun tmp => c4136 m tmp)
  exact c67 m n34 n36

theorem c277229 (m : Model) : ¬ m.q 112 < 1 → False := by
  intro n97
  have n36 : ¬ 1 < m.q 113 := (fun tmp => c4136 m tmp)
  exact c195 m n97 n36

theorem c277230 (m : Model) : m.q 104 = 1 → False := by
  intro p35
  have p34 : m.q 104 < 1 := Classical.byContradiction (fun tmp => c277228 m tmp)
  exact c66 m p34 p35

theorem c277231 (m : Model) : m.v 23 ≤ m.v 104 → False := by
  intro p39
  have p34 : m.q 104 < 1 := Classical.byContradiction (fun tmp => c277228 m tmp)
  exact c72 m p34 p39

theorem c277232 (m : Model) : m.v 14 ≤ m.v 104 → False := by
  intro p41
  have p34 : m.q 104 < 1 := Classical.byContradiction (fun tmp => c277228 m tmp)
  exact c76 m p34 p41

theorem c277233 (m : Model) : m.v 11 ≤ m.v 104 → False := by
  intro p43
  have p34 : m.q 104 < 1 := Classical.byContradiction (fun tmp => c277228 m tmp)
  exact c80 m p34 p43

theorem c277234 (m : Model) : m.v 14 ≤ m.v 23 → False := by
  intro p45
  have p34 : m.q 104 < 1 := Classical.byContradiction (fun tmp => c277228 m tmp)
  exact c84 m p34 p45

theorem c277235 (m : Model) : m.v 11 ≤ m.v 23 → False := by
  intro p47
  have p34 : m.q 104 < 1 := Classical.byContradiction (fun tmp => c277228 m tmp)
  exact c88 m p34 p47

theorem c277237 (m : Model) : m.q 112 = 1 → False := by
  intro p98
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c192 m p97 p98

theorem c277238 (m : Model) : m.v 31 ≤ m.v 112 → False := by
  intro p101
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c198 m p97 p101

theorem c277239 (m : Model) : m.v 13 ≤ m.v 112 → False := by
  intro p103
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c202 m p97 p103

theorem c277240 (m : Model) : m.v 12 ≤ m.v 112 → False := by
  intro p105
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c206 m p97 p105

theorem c277241 (m : Model) : m.v 13 ≤ m.v 31 → False := by
  intro p107
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c210 m p97 p107

theorem c277242 (m : Model) : m.v 12 ≤ m.v 31 → False := by
  intro p109
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c214 m p97 p109

theorem c277243 (m : Model) : m.v 12 ≤ m.v 13 → False := by
  intro p111
  have p97 : m.q 112 < 1 := Classical.byContradiction (fun tmp => c277229 m tmp)
  exact c218 m p97 p111

theorem c277244 (m : Model) : ¬ m.q 113 < 1 → False := by
  intro n112
  have n115 : ¬ 1 < m.q 122 := (fun tmp => c4138 m tmp)
  exact c227 m n112 n115

theorem c277245 (m : Model) : m.q 113 = 1 → False := by
  intro p113
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c224 m p112 p113

theorem c277246 (m : Model) : m.v 32 ≤ m.v 113 → False := by
  intro p117
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c232 m p112 p117

theorem c277247 (m : Model) : m.v 14 ≤ m.v 113 → False := by
  intro p119
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c236 m p112 p119

theorem c277248 (m : Model) : m.v 12 ≤ m.v 113 → False := by
  intro p121
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c240 m p112 p121

theorem c277249 (m : Model) : m.v 14 ≤ m.v 32 → False := by
  intro p123
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c244 m p112 p123

theorem c277250 (m : Model) : m.v 12 ≤ m.v 32 → False := by
  intro p125
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c248 m p112 p125

theorem c277251 (m : Model) : m.v 12 ≤ m.v 14 → False := by
  intro p127
  have p112 : m.q 113 < 1 := Classical.byContradiction (fun tmp => c277244 m tmp)
  exact c252 m p112 p127

theorem c277252 (m : Model) : ¬ m.q 193 < 1 → False := by
  intro n332
  have n114 : ¬ 1 < m.q 194 := (fun tmp => c4148 m tmp)
  exact c685 m n332 n114

theorem c277253 (m : Model) : m.q 193 = 1 → False := by
  intro p333
  have p332 : m.q 193 < 1 := Classical.byContradiction (fun tmp => c277252 m tmp)
  exact c682 m p332 p333

theorem c277255 (m : Model) : m.v 22 ≤ m.v 193 → False := by
  intro p338
  have p332 : m.q 193 < 1 := Classical.byContradiction (fun tmp => c277252 m tmp)
  exact c692 m p332 p338

theorem c277256 (m : Model) : m.v 21 ≤ m.v 193 → False := by
  intro p340
  have p332 : m.q 193 < 1 := Classical.byContradiction (fun tmp => c277252 m tmp)
  exact c696 m p332 p340

theorem c277257 (m : Model) : m.v 22 ≤ m.v 31 → False := by
  intro p342
  have p332 : m.q 193 < 1 := Classical.byContradiction (fun tmp => c277252 m tmp)
  exact c700 m p332 p342

theorem c277258 (m : Model) : m.v 21 ≤ m.v 31 → False := by
  intro p344
  have p332 : m.q 193 < 1 := Classical.byContradiction (fun tmp => c277252 m tmp)
  exact c704 m p332 p344

theorem c277259 (m : Model) : m.v 21 ≤ m.v 22 → False := by
  intro p346
  have p332 : m.q 193 < 1 := Classical.byContradiction (fun tmp => c277252 m tmp)
  exact c708 m p332 p346

theorem c277260 (m : Model) : ¬ m.q 122 < 1 → False := by
  intro n176
  have n178 : ¬ 1 < m.q 203 := (fun tmp => c4150 m tmp)
  exact c359 m n176 n178

theorem c277261 (m : Model) : ¬ m.q 194 < 1 → False := by
  intro n347
  have n178 : ¬ 1 < m.q 203 := (fun tmp => c4150 m tmp)
  exact c717 m n347 n178

theorem c277262 (m : Model) : m.q 122 = 1 → False := by
  intro p177
  have p176 : m.q 122 < 1 := Classical.byContradiction (fun tmp => c277260 m tmp)
  exact c358 m p176 p177

theorem c277263 (m : Model) : m.v 41 ≤ m.v 122 → False := by
  intro p180
  have p176 : m.q 122 < 1 := Classical.byContradiction (fun tmp => c277260 m tmp)
  exact c364 m p176 p180

theorem c277265 (m : Model) : m.v 13 ≤ m.v 122 → False := by
  intro p184
  have p176 : m.q 122 < 1 := Classical.byContradiction (fun tmp => c277260 m tmp)
  exact c372 m p176 p184

theorem c277267 (m : Model) : m.v 13 ≤ m.v 41 → False := by
  intro p188
  have p176 : m.q 122 < 1 := Classical.byContradiction (fun tmp => c277260 m tmp)
  exact c380 m p176 p188

theorem c277268 (m : Model) : m.v 13 ≤ m.v 14 → False := by
  intro p190
  have p176 : m.q 122 < 1 := Classical.byContradiction (fun tmp => c277260 m tmp)
  exact c384 m p176 p190

theorem c277269 (m : Model) : m.q 194 = 1 → False := by
  intro p348
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c714 m p347 p348

theorem c277270 (m : Model) : m.v 32 ≤ m.v 194 → False := by
  intro p351
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c722 m p347 p351

theorem c277271 (m : Model) : m.v 23 ≤ m.v 194 → False := by
  intro p353
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c726 m p347 p353

theorem c277272 (m : Model) : m.v 21 ≤ m.v 194 → False := by
  intro p355
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c730 m p347 p355

theorem c277273 (m : Model) : m.v 23 ≤ m.v 32 → False := by
  intro p357
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c734 m p347 p357

theorem c277274 (m : Model) : m.v 21 ≤ m.v 32 → False := by
  intro p359
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c738 m p347 p359

theorem c277275 (m : Model) : m.v 21 ≤ m.v 23 → False := by
  intro p361
  have p347 : m.q 194 < 1 := Classical.byContradiction (fun tmp => c277261 m tmp)
  exact c742 m p347 p361

theorem c277276 (m : Model) : ¬ m.q 203 < 1 → False := by
  intro n407
  have n410 : ¬ 1 < m.q 284 := (fun tmp => c4152 m tmp)
  exact c851 m n407 n410

theorem c277277 (m : Model) : m.q 203 = 1 → False := by
  intro p408
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c848 m p407 p408

theorem c277278 (m : Model) : m.v 41 ≤ m.v 203 → False := by
  intro p412
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c856 m p407 p412

theorem c277279 (m : Model) : m.v 23 ≤ m.v 203 → False := by
  intro p414
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c860 m p407 p414

theorem c277280 (m : Model) : m.v 22 ≤ m.v 203 → False := by
  intro p416
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c864 m p407 p416

theorem c277281 (m : Model) : m.v 23 ≤ m.v 41 → False := by
  intro p418
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c868 m p407 p418

theorem c277282 (m : Model) : m.v 22 ≤ m.v 41 → False := by
  intro p420
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c872 m p407 p420

theorem c277283 (m : Model) : m.v 22 ≤ m.v 23 → False := by
  intro p422
  have p407 : m.q 203 < 1 := Classical.byContradiction (fun tmp => c277276 m tmp)
  exact c876 m p407 p422

theorem c277284 (m : Model) : ¬ m.q 922 < 1 → False := by
  intro n877
  have n349 : ¬ 1 < m.q 923 := (fun tmp => c4162 m tmp)
  exact c1853 m n877 n349

theorem c277285 (m : Model) : m.q 922 = 1 → False := by
  intro p878
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1852 m p877 p878

theorem c277286 (m : Model) : m.v 112 ≤ m.v 193 → False := by
  intro p880
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1856 m p877 p880

theorem c277287 (m : Model) : m.v 103 ≤ m.v 193 → False := by
  intro p882
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1860 m p877 p882

theorem c277288 (m : Model) : m.v 102 ≤ m.v 193 → False := by
  intro p884
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1864 m p877 p884

theorem c277289 (m : Model) : m.v 103 ≤ m.v 112 → False := by
  intro p886
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1868 m p877 p886

theorem c277290 (m : Model) : m.v 102 ≤ m.v 112 → False := by
  intro p888
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1872 m p877 p888

theorem c277291 (m : Model) : m.v 102 ≤ m.v 103 → False := by
  intro p890
  have p877 : m.q 922 < 1 := Classical.byContradiction (fun tmp => c277284 m tmp)
  exact c1876 m p877 p890

theorem c277292 (m : Model) : ¬ m.q 923 < 1 → False := by
  intro n891
  have n409 : ¬ 1 < m.q 932 := (fun tmp => c4164 m tmp)
  exact c1883 m n891 n409

theorem c277293 (m : Model) : m.q 923 = 1 → False := by
  intro p892
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1882 m p891 p892

theorem c277294 (m : Model) : m.v 113 ≤ m.v 194 → False := by
  intro p894
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1888 m p891 p894

theorem c277295 (m : Model) : m.v 104 ≤ m.v 194 → False := by
  intro p896
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1892 m p891 p896

theorem c277296 (m : Model) : m.v 102 ≤ m.v 194 → False := by
  intro p898
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1896 m p891 p898

theorem c277297 (m : Model) : m.v 104 ≤ m.v 113 → False := by
  intro p900
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1900 m p891 p900

theorem c277298 (m : Model) : m.v 102 ≤ m.v 113 → False := by
  intro p902
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1904 m p891 p902

theorem c277299 (m : Model) : m.v 102 ≤ m.v 104 → False := by
  intro p904
  have p891 : m.q 923 < 1 := Classical.byContradiction (fun tmp => c277292 m tmp)
  exact c1908 m p891 p904

theorem c277300 (m : Model) : ¬ m.q 284 < 1 → False := by
  intro n567
  have n569 : ¬ 1 < m.q 1013 := (fun tmp => c4166 m tmp)
  exact c1193 m n567 n569

theorem c277301 (m : Model) : ¬ m.q 932 < 1 → False := by
  intro n947
  have n569 : ¬ 1 < m.q 1013 := (fun tmp => c4166 m tmp)
  exact c2009 m n947 n569

theorem c277302 (m : Model) : m.q 284 = 1 → False := by
  intro p568
  have p567 : m.q 284 < 1 := Classical.byContradiction (fun tmp => c277300 m tmp)
  exact c1192 m p567 p568

theorem c277304 (m : Model) : m.v 32 ≤ m.v 284 → False := by
  intro p573
  have p567 : m.q 284 < 1 := Classical.byContradiction (fun tmp => c277300 m tmp)
  exact c1202 m p567 p573

theorem c277305 (m : Model) : m.v 31 ≤ m.v 284 → False := by
  intro p575
  have p567 : m.q 284 < 1 := Classical.byContradiction (fun tmp => c277300 m tmp)
  exact c1206 m p567 p575

theorem c277306 (m : Model) : m.v 32 ≤ m.v 41 → False := by
  intro p577
  have p567 : m.q 284 < 1 := Classical.byContradiction (fun tmp => c277300 m tmp)
  exact c1210 m p567 p577

theorem c277307 (m : Model) : m.v 31 ≤ m.v 41 → False := by
  intro p579
  have p567 : m.q 284 < 1 := Classical.byContradiction (fun tmp => c277300 m tmp)
  exact c1214 m p567 p579

theorem c277308 (m : Model) : m.v 31 ≤ m.v 32 → False := by
  intro p581
  have p567 : m.q 284 < 1 := Classical.byContradiction (fun tmp => c277300 m tmp)
  exact c1218 m p567 p581

theorem c277309 (m : Model) : m.q 932 = 1 → False := by
  intro p948
  have p947 : m.q 932 < 1 := Classical.byContradiction (fun tmp => c277301 m tmp)
  exact c2008 m p947 p948

theorem c277310 (m : Model) : m.v 122 ≤ m.v 203 → False := by
  intro p950
  have p947 : m.q 932 < 1 := Classical.byContradiction (fun tmp => c277301 m tmp)
  exact c2014 m p947 p950

theorem c277312 (m : Model) : m.v 103 ≤ m.v 203 → False := by
  intro p954
  have p947 : m.q 932 < 1 := Classical.byContradiction (fun tmp => c277301 m tmp)
  exact c2022 m p947 p954

theorem c277314 (m : Model) : m.v 103 ≤ m.v 122 → False := by
  intro p958
  have p947 : m.q 932 < 1 := Classical.byContradiction (fun tmp => c277301 m tmp)
  exact c2030 m p947 p958

theorem c277315 (m : Model) : m.v 103 ≤ m.v 104 → False := by
  intro p960
  have p947 : m.q 932 < 1 := Classical.byContradiction (fun tmp => c277301 m tmp)
  exact c2034 m p947 p960

theorem c277316 (m : Model) : ¬ m.q 1013 < 1 → False := by
  intro n1087
  have n1089 : ¬ 1 < m.q 1742 := (fun tmp => c4168 m tmp)
  exact c2333 m n1087 n1089

theorem c277317 (m : Model) : m.q 1013 = 1 → False := by
  intro p1088
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2332 m p1087 p1088

theorem c277318 (m : Model) : m.v 122 ≤ m.v 284 → False := by
  intro p1091
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2338 m p1087 p1091

theorem c277319 (m : Model) : m.v 113 ≤ m.v 284 → False := by
  intro p1093
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2342 m p1087 p1093

theorem c277320 (m : Model) : m.v 112 ≤ m.v 284 → False := by
  intro p1095
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2346 m p1087 p1095

theorem c277321 (m : Model) : m.v 113 ≤ m.v 122 → False := by
  intro p1097
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2350 m p1087 p1097

theorem c277322 (m : Model) : m.v 112 ≤ m.v 122 → False := by
  intro p1099
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2354 m p1087 p1099

theorem c277323 (m : Model) : m.v 112 ≤ m.v 113 → False := by
  intro p1101
  have p1087 : m.q 1013 < 1 := Classical.byContradiction (fun tmp => c277316 m tmp)
  exact c2358 m p1087 p1101

theorem c277324 (m : Model) : ¬ m.v 13 = m.v 193 → ¬ m.v 22 = m.v 112 → ¬ m.v 31 = m.v 103 → ¬ m.v 12 = m.v 193 → ¬ m.v 21 = m.v 112 → ¬ m.v 31 = m.v 102 → ¬ m.v 11 = m.v 193 → ¬ m.v 21 = m.v 103 → ¬ m.v 22 = m.v 102 → ¬ m.v 11 = m.v 112 → ¬ m.v 12 = m.v 103 → ¬ m.v 13 = m.v 102 → ¬ m.v 11 = m.v 31 → ¬ m.v 12 = m.v 22 → ¬ m.v 13 = m.v 21 → False := by
  intro n1892 n1907 n1922 n1938 n1953 n1968 n2168 n2183 n2198 n2858 n2873 n2888 n4468 n4483 n4498
  have n4 : ¬ m.q 102 = 1 := (fun tmp => c277213 m tmp)
  have n19 : ¬ m.q 103 = 1 := (fun tmp => c277221 m tmp)
  have n98 : ¬ m.q 112 = 1 := (fun tmp => c277237 m tmp)
  have n333 : ¬ m.q 193 = 1 := (fun tmp => c277253 m tmp)
  have n878 : ¬ m.q 922 = 1 := (fun tmp => c277285 m tmp)
  exact c21810 m n4 n19 n98 n333 n878 n1892 n1907 n1922 n1938 n1953 n1968 n2168 n2183 n2198 n2858 n2873 n2888 n4468 n4483 n4498

theorem c277325 (m : Model) : ¬ m.v 14 = m.v 194 → ¬ m.v 23 = m.v 113 → ¬ m.v 32 = m.v 104 → ¬ m.v 12 = m.v 194 → ¬ m.v 21 = m.v 113 → ¬ m.v 32 = m.v 102 → ¬ m.v 11 = m.v 194 → ¬ m.v 21 = m.v 104 → ¬ m.v 23 = m.v 102 → ¬ m.v 11 = m.v 113 → ¬ m.v 12 = m.v 104 → ¬ m.v 14 = m.v 102 → ¬ m.v 11 = m.v 32 → ¬ m.v 12 = m.v 23 → ¬ m.v 14 = m.v 21 → False := by
  intro n1903 n1918 n1934 n1984 n1999 n2014 n2214 n2229 n2244 n2904 n2919 n2934 n4514 n4529 n4544
  have n4 : ¬ m.q 102 = 1 := (fun tmp => c277213 m tmp)
  have n35 : ¬ m.q 104 = 1 := (fun tmp => c277230 m tmp)
  have n113 : ¬ m.q 113 = 1 := (fun tmp => c277245 m tmp)
  have n348 : ¬ m.q 194 = 1 := (fun tmp => c277269 m tmp)
  have n892 : ¬ m.q 923 = 1 := (fun tmp => c277293 m tmp)
  exact c21811 m n4 n35 n113 n348 n892 n1903 n1918 n1934 n1984 n1999 n2014 n2214 n2229 n2244 n2904 n2919 n2934 n4514 n4529 n4544

theorem c277326 (m : Model) : ¬ m.q 105 = 1 → ¬ m.q 114 = 1 → ¬ m.q 195 = 1 → ¬ m.q 924 = 1 → ¬ m.v 15 = m.v 195 → ¬ m.v 24 = m.v 114 → ¬ m.v 33 = m.v 105 → ¬ m.v 12 = m.v 195 → ¬ m.v 21 = m.v 114 → ¬ m.v 33 = m.v 102 → ¬ m.v 11 = m.v 195 → ¬ m.v 21 = m.v 105 → ¬ m.v 24 = m.v 102 → ¬ m.v 11 = m.v 114 → ¬ m.v 12 = m.v 105 → ¬ m.v 15 = m.v 102 → ¬ m.v 11 = m.v 33 → ¬ m.v 12 = m.v 24 → ¬ m.v 15 = m.v 21 → False := by
  intro n51 n129 n363 n906 n1904 n1919 n1935 n2030 n2045 n2060 n2260 n2275 n2290 n2950 n2965 n2980 n4560 n4575 n4590
  have n4 : ¬ m.q 102 = 1 := (fun tmp => c277213 m tmp)
  exact c21812 m n4 n51 n129 n363 n906 n1904 n1919 n1935 n2030 n2045 n2060 n2260 n2275 n2290 n2950 n2965 n2980 n4560 n4575 n4590

theorem c277327 (m : Model) : ¬ m.q 106 = 1 → ¬ m.q 115 = 1 → ¬ m.q 196 = 1 → ¬ m.q 925 = 1 → ¬ m.v 16 = m.v 196 → ¬ m.v 25 = m.v 115 → ¬ m.v 34 = m.v 106 → ¬ m.v 12 = m.v 196 → ¬ m.v 21 = m.v 115 → ¬ m.v 34 = m.v 102 → ¬ m.v 11 = m.v 196 → ¬ m.v 21 = m.v 106 → ¬ m.v 25 = m.v 102 → ¬ m.v 11 = m.v 115 → ¬ m.v 12 = m.v 106 → ¬ m.v 16 = m.v 102 → ¬ m.v 11 = m.v 34 → ¬ m.v 12 = m.v 25 → ¬ m.v 16 = m.v 21 → False := by
  intro n67 n145 n378 n920 n1905 n1920 n1936 n2076 n2091 n2106 n2306 n2321 n2336 n2996 n3011 n3026 n4606 n4621 n4636
  have n4 : ¬ m.q 102 = 1 := (fun tmp => c277213 m tmp)
  exact c21813 m n4 n67 n145 n378 n920 n1905 n1920 n1936 n2076 n2091 n2106 n2306 n2321 n2336 n2996 n3011 n3026 n4606 n4621 n4636

theorem c277328 (m : Model) : ¬ m.q 107 = 1 → ¬ m.q 116 = 1 → ¬ m.q 197 = 1 → ¬ m.q 926 = 1 → ¬ m.v 17 = m.v 197 → ¬ m.v 26 = m.v 116 → ¬ m.v 35 = m.v 107 → ¬ m.v 12 = m.v 197 → ¬ m.v 21 = m.v 116 → ¬ m.v 35 = m.v 102 → ¬ m.v 11 = m.v 197 → ¬ m.v 21 = m.v 107 → ¬ m.v 26 = m.v 102 → ¬ m.v 11 = m.v 116 → ¬ m.v 12 = m.v 107 → ¬ m.v 17 = m.v 102 → ¬ m.v 11 = m.v 35 → ¬ m.v 12 = m.v 26 → ¬ m.v 17 = m.v 21 → False := by
  intro n83 n161 n393 n934 n1906 n1921 n1937 n2122 n2137 n2152 n2352 n2367 n2382 n3042 n3057 n3072 n4652 n4667 n4682
  have n4 : ¬ m.q 102 = 1 := (fun tmp => c277213 m tmp)
  exact c21814 m n4 n83 n161 n393 n934 n1906 n1921 n1937 n2122 n2137 n2152 n2352 n2367 n2382 n3042 n3057 n3072 n4652 n4667 n4682

theorem c277329 (m : Model) : ¬ m.v 14 = m.v 203 → ¬ m.v 23 = m.v 122 → ¬ m.v 41 = m.v 104 → ¬ m.v 13 = m.v 203 → ¬ m.v 22 = m.v 122 → ¬ m.v 41 = m.v 103 → ¬ m.v 11 = m.v 203 → ¬ m.v 22 = m.v 104 → ¬ m.v 23 = m.v 103 → ¬ m.v 11 = m.v 122 → ¬ m.v 13 = m.v 104 → ¬ m.v 14 = m.v 103 → ¬ m.v 11 = m.v 41 → ¬ m.v 13 = m.v 23 → ¬ m.v 14 = m.v 22 → False := by
  intro n1949 n1964 n1980 n1995 n2010 n2026 n2398 n2413 n2428 n3088 n3103 n3118 n4698 n4713 n4728
  have n19 : ¬ m.q 103 = 1 := (fun tmp => c277221 m tmp)
  have n35 : ¬ m.q 104 = 1 := (fun tmp => c277230 m tmp)
  have n177 : ¬ m.q 122 = 1 := (fun tmp => c277262 m tmp)
  have n408 : ¬ m.q 203 = 1 := (fun tmp => c277277 m tmp)
  have n948 : ¬ m.q 932 = 1 := (fun tmp => c277309 m tmp)
  exact c21815 m n19 n35 n177 n408 n948 n1949 n1964 n1980 n1995 n2010 n2026 n2398 n2413 n2428 n3088 n3103 n3118 n4698 n4713 n4728

theorem c277330 (m : Model) : ¬ m.q 105 = 1 → ¬ m.q 123 = 1 → ¬ m.q 204 = 1 → ¬ m.q 933 = 1 → ¬ m.v 15 = m.v 204 → ¬ m.v 24 = m.v 123 → ¬ m.v 42 = m.v 105 → ¬ m.v 13 = m.v 204 → ¬ m.v 22 = m.v 123 → ¬ m.v 42 = m.v 103 → ¬ m.v 11 = m.v 204 → ¬ m.v 22 = m.v 105 → ¬ m.v 24 = m.v 103 → ¬ m.v 11 = m.v 123 → ¬ m.v 13 = m.v 105 → ¬ m.v 15 = m.v 103 → ¬ m.v 11 = m.v 42 → ¬ m.v 13 = m.v 24 → ¬ m.v 15 = m.v 22 → False := by
  intro n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 n3164 n4744 n4759 n4774
  have n19 : ¬ m.q 103 = 1 := (fun tmp => c277221 m tmp)
  exact c21816 m n19 n51 n192 n424 n962 n1950 n1965 n1981 n2041 n2056 n2072 n2444 n2459 n2474 n3134 n3149 n3164 n4744 n4759 n4774

theorem c277333 (m : Model) : ¬ m.q 105 = 1 → ¬ m.q 132 = 1 → ¬ m.q 213 = 1 → ¬ m.q 942 = 1 → ¬ m.v 15 = m.v 213 → ¬ m.v 24 = m.v 132 → ¬ m.v 51 = m.v 105 → ¬ m.v 14 = m.v 213 → ¬ m.v 23 = m.v 132 → ¬ m.v 51 = m.v 104 → ¬ m.v 11 = m.v 213 → ¬ m.v 23 = m.v 105 → ¬ m.v 24 = m.v 104 → ¬ m.v 11 = m.v 132 → ¬ m.v 14 = m.v 105 → ¬ m.v 15 = m.v 104 → ¬ m.v 11 = m.v 51 → ¬ m.v 14 = m.v 24 → ¬ m.v 15 = m.v 23 → False := by
  intro n51 n240 n472 n1004 n1996 n2011 n2027 n2042 n2057 n2073 n2582 n2597 n2612 n3272 n3287 n3302 n4882 n4897 n4912
  have n35 : ¬ m.q 104 = 1 := (fun tmp => c277230 m tmp)
  exact c21819 m n35 n51 n240 n472 n1004 n1996 n2011 n2027 n2042 n2057 n2073 n2582 n2597 n2612 n3272 n3287 n3302 n4882 n4897 n4912

theorem c277336 (m : Model) : ¬ m.v 14 = m.v 284 → ¬ m.v 32 = m.v 122 → ¬ m.v 41 = m.v 113 → ¬ m.v 13 = m.v 284 → ¬ m.v 31 = m.v 122 → ¬ m.v 41 = m.v 112 → ¬ m.v 12 = m.v 284 → ¬ m.v 31 = m.v 113 → ¬ m.v 32 = m.v 112 → ¬ m.v 12 = m.v 122 → ¬ m.v 13 = m.v 113 → ¬ m.v 14 = m.v 112 → ¬ m.v 12 = m.v 41 → ¬ m.v 13 = m.v 32 → ¬ m.v 14 = m.v 31 → False := by
  intro n2179 n2194 n2210 n2225 n2240 n2256 n2409 n2424 n2440 n3548 n3563 n3578 n5158 n5173 n5188
  have n98 : ¬ m.q 112 = 1 := (fun tmp => c277237 m tmp)
  have n113 : ¬ m.q 113 = 1 := (fun tmp => c277245 m tmp)
  have n177 : ¬ m.q 122 = 1 := (fun tmp => c277262 m tmp)
  have n568 : ¬ m.q 284 = 1 := (fun tmp => c277302 m tmp)
  have n1088 : ¬ m.q 1013 = 1 := (fun tmp => c277317 m tmp)
  exact c21825 m n98 n113 n177 n568 n1088 n2179 n2194 n2210 n2225 n2240 n2256 n2409 n2424 n2440 n3548 n3563 n3578 n5158 n5173 n5188

theorem c277337 (m : Model) : ¬ m.q 114 = 1 → ¬ m.q 123 = 1 → ¬ m.q 285 = 1 → ¬ m.q 1014 = 1 → ¬ m.v 15 = m.v 285 → ¬ m.v 33 = m.v 123 → ¬ m.v 42 = m.v 114 → ¬ m.v 13 = m.v 285 → ¬ m.v 31 = m.v 123 → ¬ m.v 42 = m.v 112 → ¬ m.v 12 = m.v 285 → ¬ m.v 31 = m.v 114 → ¬ m.v 33 = m.v 112 → ¬ m.v 12 = m.v 123 → ¬ m.v 13 = m.v 114 → ¬ m.v 15 = m.v 112 → ¬ m.v 12 = m.v 42 → ¬ m.v 13 = m.v 33 → ¬ m.v 15 = m.v 31 → False := by
  intro n129 n192 n583 n1103 n2180 n2195 n2211 n2271 n2286 n2302 n2455 n2470 n2486 n3594 n3609 n3624 n5204 n5219 n5234
  have n98 : ¬ m.q 112 = 1 := (fun tmp => c277237 m tmp)
  exact c21826 m n98 n129 n192 n583 n1103 n2180 n2195 n2211 n2271 n2286 n2302 n2455 n2470 n2486 n3594 n3609 n3624 n5204 n5219 n5234

theorem c277340 (m : Model) : ¬ m.q 114 = 1 → ¬ m.q 132 = 1 → ¬ m.q 294 = 1 → ¬ m.q 1023 = 1 → ¬ m.v 15 = m.v 294 → ¬ m.v 33 = m.v 132 → ¬ m.v 51 = m.v 114 → ¬ m.v 14 = m.v 294 → ¬ m.v 32 = m.v 132 → ¬ m.v 51 = m.v 113 → ¬ m.v 12 = m.v 294 → ¬ m.v 32 = m.v 114 → ¬ m.v 33 = m.v 113 → ¬ m.v 12 = m.v 132 → ¬ m.v 14 = m.v 114 → ¬ m.v 15 = m.v 113 → ¬ m.v 12 = m.v 51 → ¬ m.v 14 = m.v 33 → ¬ m.v 15 = m.v 32 → False := by
  intro n129 n240 n628 n1148 n2226 n2241 n2257 n2272 n2287 n2303 n2593 n2608 n2624 n3732 n3747 n3762 n5342 n5357 n5372
  have n113 : ¬ m.q 113 = 1 := (fun tmp => c277245 m tmp)
  exact c21829 m n113 n129 n240 n628 n1148 n2226 n2241 n2257 n2272 n2287 n2303 n2593 n2608 n2624 n3732 n3747 n3762 n5342 n5357 n5372

theorem c277342 (m : Model) : ¬ m.q 116 = 1 → ¬ m.q 134 = 1 → ¬ m.q 296 = 1 → ¬ m.q 1025 = 1 → ¬ m.v 17 = m.v 296 → ¬ m.v 35 = m.v 134 → ¬ m.v 53 = m.v 116 → ¬ m.v 14 = m.v 296 → ¬ m.v 32 = m.v 134 → ¬ m.v 53 = m.v 113 → ¬ m.v 12 = m.v 296 → ¬ m.v 32 = m.v 116 → ¬ m.v 35 = m.v 113 → ¬ m.v 12 = m.v 134 → ¬ m.v 14 = m.v 116 → ¬ m.v 17 = m.v 113 → ¬ m.v 12 = m.v 53 → ¬ m.v 14 = m.v 35 → ¬ m.v 17 = m.v 32 → False := by
  intro n161 n271 n660 n1178 n2228 n2243 n2259 n2364 n2379 n2395 n2685 n2700 n2716 n3824 n3839 n3854 n5434 n5449 n5464
  have n113 : ¬ m.q 113 = 1 := (fun tmp => c277245 m tmp)
  exact c21831 m n113 n161 n271 n660 n1178 n2228 n2243 n2259 n2364 n2379 n2395 n2685 n2700 n2716 n3824 n3839 n3854 n5434 n5449 n5464

theorem c277346 (m : Model) : ¬ m.q 1742 = 1 → ¬ m.v 23 = m.v 284 → ¬ m.v 32 = m.v 203 → ¬ m.v 41 = m.v 194 → ¬ m.v 22 = m.v 284 → ¬ m.v 31 = m.v 203 → ¬ m.v 41 = m.v 193 → ¬ m.v 21 = m.v 284 → ¬ m.v 31 = m.v 194 → ¬ m.v 32 = m.v 193 → ¬ m.v 21 = m.v 203 → ¬ m.v 22 = m.v 194 → ¬ m.v 23 = m.v 193 → ¬ m.v 21 = m.v 41 → ¬ m.v 22 = m.v 32 → ¬ m.v 23 = m.v 31 → False := by
  intro n1388 n2869 n2884 n2900 n2915 n2930 n2946 n3099 n3114 n3130 n3559 n3574 n3590 n6078 n6093 n6108
  have n333 : ¬ m.q 193 = 1 := (fun tmp => c277253 m tmp)
  have n348 : ¬ m.q 194 = 1 := (fun tmp => c277269 m tmp)
  have n408 : ¬ m.q 203 = 1 := (fun tmp => c277277 m tmp)
  have n568 : ¬ m.q 284 = 1 := (fun tmp => c277302 m tmp)
  exact c21845 m n333 n348 n408 n568 n1388 n2869 n2884 n2900 n2915 n2930 n2946 n3099 n3114 n3130 n3559 n3574 n3590 n6078 n6093 n6108

theorem c277347 (m : Model) : ¬ m.q 195 = 1 → ¬ m.q 204 = 1 → ¬ m.q 285 = 1 → ¬ m.q 1743 = 1 → ¬ m.v 24 = m.v 285 → ¬ m.v 33 = m.v 204 → ¬ m.v 42 = m.v 195 → ¬ m.v 22 = m.v 285 → ¬ m.v 31 = m.v 204 → ¬ m.v 42 = m.v 193 → ¬ m.v 21 = m.v 285 → ¬ m.v 31 = m.v 195 → ¬ m.v 33 = m.v 193 → ¬ m.v 21 = m.v 204 → ¬ m.v 22 = m.v 195 → ¬ m.v 24 = m.v 193 → ¬ m.v 21 = m.v 42 → ¬ m.v 22 = m.v 33 → ¬ m.v 24 = m.v 31 → False := by
  intro n363 n424 n583 n1402 n2870 n2885 n2901 n2961 n2976 n2992 n3145 n3160 n3176 n3605 n3620 n3636 n6124 n6139 n6154
  have n333 : ¬ m.q 193 = 1 := (fun tmp => c277253 m tmp)
  exact c21846 m n333 n363 n424 n583 n1402 n2870 n2885 n2901 n2961 n2976 n2992 n3145 n3160 n3176 n3605 n3620 n3636 n6124 n6139 n6154

theorem c277348 (m : Model) : ¬ m.q 196 = 1 → ¬ m.q 205 = 1 → ¬ m.q 286 = 1 → ¬ m.q 1744 = 1 → ¬ m.v 25 = m.v 286 → ¬ m.v 34 = m.v 205 → ¬ m.v 43 = m.v 196 → ¬ m.v 22 = m.v 286 → ¬ m.v 31 = m.v 205 → ¬ m.v 43 = m.v 193 → ¬ m.v 21 = m.v 286 → ¬ m.v 31 = m.v 196 → ¬ m.v 34 = m.v 193 → ¬ m.v 21 = m.v 205 → ¬ m.v 22 = m.v 196 → ¬ m.v 25 = m.v 193 → ¬ m.v 21 = m.v 43 → ¬ m.v 22 = m.v 34 → ¬ m.v 25 = m.v 31 → False := by
  intro n378 n440 n598 n1416 n2871 n2886 n2902 n3007 n3022 n3038 n3191 n3206 n3222 n3651 n3666 n3682 n6170 n6185 n6200
  have n333 : ¬ m.q 193 = 1 := (fun tmp => c277253 m tmp)
  exact c21847 m n333 n378 n440 n598 n1416 n2871 n2886 n2902 n3007 n3022 n3038 n3191 n3206 n3222 n3651 n3666 n3682 n6170 n6185 n6200

theorem c277349 (m : Model) : ¬ m.q 197 = 1 → ¬ m.q 206 = 1 → ¬ m.q 287 = 1 → ¬ m.q 1745 = 1 → ¬ m.v 26 = m.v 287 → ¬ m.v 35 = m.v 206 → ¬ m.v 44 = m.v 197 → ¬ m.v 22 = m.v 287 → ¬ m.v 31 = m.v 206 → ¬ m.v 44 = m.v 193 → ¬ m.v 21 = m.v 287 → ¬ m.v 31 = m.v 197 → ¬ m.v 35 = m.v 193 → ¬ m.v 21 = m.v 206 → ¬ m.v 22 = m.v 197 → ¬ m.v 26 = m.v 193 → ¬ m.v 21 = m.v 44 → ¬ m.v 22 = m.v 35 → ¬ m.v 26 = m.v 31 → False := by
  intro n393 n456 n613 n1430 n2872 n2887 n2903 n3053 n3068 n3084 n3237 n3252 n3268 n3697 n3712 n3728 n6216 n6231 n6246
  have n333 : ¬ m.q 193 = 1 := (fun tmp => c277253 m tmp)
  exact c21848 m n333 n393 n456 n613 n1430 n2872 n2887 n2903 n3053 n3068 n3084 n3237 n3252 n3268 n3697 n3712 n3728 n6216 n6231 n6246

theorem c277350 (m : Model) : ¬ m.q 195 = 1 → ¬ m.q 213 = 1 → ¬ m.q 294 = 1 → ¬ m.q 1752 = 1 → ¬ m.v 24 = m.v 294 → ¬ m.v 33 = m.v 213 → ¬ m.v 51 = m.v 195 → ¬ m.v 23 = m.v 294 → ¬ m.v 32 = m.v 213 → ¬ m.v 51 = m.v 194 → ¬ m.v 21 = m.v 294 → ¬ m.v 32 = m.v 195 → ¬ m.v 33 = m.v 194 → ¬ m.v 21 = m.v 213 → ¬ m.v 23 = m.v 195 → ¬ m.v 24 = m.v 194 → ¬ m.v 21 = m.v 51 → ¬ m.v 23 = m.v 33 → ¬ m.v 24 = m.v 32 → False := by
  intro n363 n472 n628 n1444 n2916 n2931 n2947 n2962 n2977 n2993 n3283 n3298 n3314 n3743 n3758 n3774 n6262 n6277 n6292
  have n348 : ¬ m.q 194 = 1 := (fun tmp => c277269 m tmp)
  exact c21849 m n348 n363 n472 n628 n1444 n2916 n2931 n2947 n2962 n2977 n2993 n3283 n3298 n3314 n3743 n3758 n3774 n6262 n6277 n6292

theorem c277351 (m : Model) : ¬ m.q 196 = 1 → ¬ m.q 214 = 1 → ¬ m.q 295 = 1 → ¬ m.q 1753 = 1 → ¬ m.v 25 = m.v 295 → ¬ m.v 34 = m.v 214 → ¬ m.v 52 = m.v 196 → ¬ m.v 23 = m.v 295 → ¬ m.v 32 = m.v 214 → ¬ m.v 52 = m.v 194 → ¬ m.v 21 = m.v 295 → ¬ m.v 32 = m.v 196 → ¬ m.v 34 = m.v 194 → ¬ m.v 21 = m.v 214 → ¬ m.v 23 = m.v 196 → ¬ m.v 25 = m.v 194 → ¬ m.v 21 = m.v 52 → ¬ m.v 23 = m.v 34 → ¬ m.v 25 = m.v 32 → False := by
  intro n378 n488 n644 n1458 n2917 n2932 n2948 n3008 n3023 n3039 n3329 n3344 n3360 n3789 n3804 n3820 n6308 n6323 n6338
  have n348 : ¬ m.q 194 = 1 := (fun tmp => c277269 m tmp)
  exact c21850 m n348 n378 n488 n644 n1458 n2917 n2932 n2948 n3008 n3023 n3039 n3329 n3344 n3360 n3789 n3804 n3820 n6308 n6323 n6338

theorem c277352 (m : Model) : ¬ m.q 197 = 1 → ¬ m.q 215 = 1 → ¬ m.q 296 = 1 → ¬ m.q 1754 = 1 → ¬ m.v 26 = m.v 296 → ¬ m.v 35 = m.v 215 → ¬ m.v 53 = m.v 197 → ¬ m.v 23 = m.v 296 → ¬ m.v 32 = m.v 215 → ¬ m.v 53 = m.v 194 → ¬ m.v 21 = m.v 296 → ¬ m.v 32 = m.v 197 → ¬ m.v 35 = m.v 194 → ¬ m.v 21 = m.v 215 → ¬ m.v 23 = m.v 197 → ¬ m.v 26 = m.v 194 → ¬ m.v 21 = m.v 53 → ¬ m.v 23 = m.v 35 → ¬ m.v 26 = m.v 32 → False := by
  intro n393 n504 n660 n1472 n2918 n2933 n2949 n3054 n3069 n3085 n3375 n3390 n3406 n3835 n3850 n3866 n6354 n6369 n6384
  have n348 : ¬ m.q 194 = 1 := (fun tmp => c277269 m tmp)
  exact c21851 m n348 n393 n504 n660 n1472 n2918 n2933 n2949 n3054 n3069 n3085 n3375 n3390 n3406 n3835 n3850 n3866 n6354 n6369 n6384

theorem c277353 (m : Model) : ¬ m.q 204 = 1 → ¬ m.q 213 = 1 → ¬ m.q 375 = 1 → ¬ m.q 1833 = 1 → ¬ m.v 24 = m.v 375 → ¬ m.v 42 = m.v 213 → ¬ m.v 51 = m.v 204 → ¬ m.v 23 = m.v 375 → ¬ m.v 41 = m.v 213 → ¬ m.v 51 = m.v 203 → ¬ m.v 22 = m.v 375 → ¬ m.v 41 = m.v 204 → ¬ m.v 42 = m.v 203 → ¬ m.v 22 = m.v 213 → ¬ m.v 23 = m.v 204 → ¬ m.v 24 = m.v 203 → ¬ m.v 22 = m.v 51 → ¬ m.v 23 = m.v 42 → ¬ m.v 24 = m.v 41 → False := by
  intro n424 n472 n724 n1528 n3100 n3115 n3131 n3146 n3161 n3177 n3284 n3299 n3315 n4019 n4034 n4050 n6538 n6553 n6568
  have n408 : ¬ m.q 203 = 1 := (fun tmp => c277277 m tmp)
  exact c21855 m n408 n424 n472 n724 n1528 n3100 n3115 n3131 n3146 n3161 n3177 n3284 n3299 n3315 n4019 n4034 n4050 n6538 n6553 n6568

theorem c277356 (m : Model) : ¬ m.q 285 = 1 → ¬ m.q 294 = 1 → ¬ m.q 375 = 1 → ¬ m.q 2562 = 1 → ¬ m.v 33 = m.v 375 → ¬ m.v 42 = m.v 294 → ¬ m.v 51 = m.v 285 → ¬ m.v 32 = m.v 375 → ¬ m.v 41 = m.v 294 → ¬ m.v 51 = m.v 284 → ¬ m.v 31 = m.v 375 → ¬ m.v 41 = m.v 285 → ¬ m.v 42 = m.v 284 → ¬ m.v 31 = m.v 294 → ¬ m.v 32 = m.v 285 → ¬ m.v 33 = m.v 284 → ¬ m.v 31 = m.v 51 → ¬ m.v 32 = m.v 42 → ¬ m.v 33 = m.v 41 → False := by
  intro n583 n628 n724 n1678 n3560 n3575 n3591 n3606 n3621 n3637 n3744 n3759 n3775 n4020 n4035 n4051 n6998 n7013 n7028
  have n568 : ¬ m.q 284 = 1 := (fun tmp => c277302 m tmp)
  exact c21865 m n568 n583 n628 n724 n1678 n3560 n3575 n3591 n3606 n3621 n3637 n3744 n3759 n3775 n4020 n4035 n4051 n6998 n7013 n7028

theorem c277357 (m : Model) : ¬ m.q 286 = 1 → ¬ m.q 295 = 1 → ¬ m.q 376 = 1 → ¬ m.v 34 = m.v 376 → ¬ m.v 43 = m.v 295 → ¬ m.v 52 = m.v 286 → ¬ m.v 32 = m.v 376 → ¬ m.v 41 = m.v 295 → ¬ m.v 52 = m.v 284 → ¬ m.v 31 = m.v 376 → ¬ m.v 41 = m.v 286 → ¬ m.v 43 = m.v 284 → ¬ m.v 31 = m.v 295 → ¬ m.v 32 = m.v 286 → ¬ m.v 34 = m.v 284 → ¬ m.v 31 = m.v 52 → ¬ m.v 32 = m.v 43 → ¬ m.v 34 = m.v 41 → False := by
  intro n598 n644 n739 n3561 n3576 n3592 n3652 n3667 n3683 n3790 n3805 n3821 n4066 n4081 n4097 n7044 n7059 n7074
  have n568 : ¬ m.q 284 = 1 := (fun tmp => c277302 m tmp)
  have n1692 : ¬ m.q 2563 = 1 := (fun tmp => c277088 m tmp)
  exact c21866 m n568 n598 n644 n739 n1692 n3561 n3576 n3592 n3652 n3667 n3683 n3790 n3805 n3821 n4066 n4081 n4097 n7044 n7059 n7074

theorem c277358 (m : Model) : ¬ m.q 287 = 1 → ¬ m.q 296 = 1 → ¬ m.q 377 = 1 → ¬ m.v 35 = m.v 377 → ¬ m.v 44 = m.v 296 → ¬ m.v 53 = m.v 287 → ¬ m.v 32 = m.v 377 → ¬ m.v 41 = m.v 296 → ¬ m.v 53 = m.v 284 → ¬ m.v 31 = m.v 377 → ¬ m.v 41 = m.v 287 → ¬ m.v 44 = m.v 284 → ¬ m.v 31 = m.v 296 → ¬ m.v 32 = m.v 287 → ¬ m.v 35 = m.v 284 → ¬ m.v 31 = m.v 53 → ¬ m.v 32 = m.v 44 → ¬ m.v 35 = m.v 41 → False := by
  intro n613 n660 n754 n3562 n3577 n3593 n3698 n3713 n3729 n3836 n3851 n3867 n4112 n4127 n4143 n7090 n7105 n7120
  have n568 : ¬ m.q 284 = 1 := (fun tmp => c277302 m tmp)
  have n1706 : ¬ m.q 2564 = 1 := (fun tmp => c277108 m tmp)
  exact c21867 m n568 n613 n660 n754 n1706 n3562 n3577 n3593 n3698 n3713 n3729 n3836 n3851 n3867 n4112 n4127 n4143 n7090 n7105 n7120

theorem c277371 (m : Model) : ¬ m.q 1742 = 1 → ¬ m.v 104 = m.v 284 → ¬ m.v 113 = m.v 203 → ¬ m.v 122 = m.v 194 → ¬ m.v 103 = m.v 284 → ¬ m.v 112 = m.v 203 → ¬ m.v 122 = m.v 193 → ¬ m.v 102 = m.v 284 → ¬ m.v 112 = m.v 194 → ¬ m.v 113 = m.v 193 → ¬ m.v 102 = m.v 203 → ¬ m.v 103 = m.v 194 → ¬ m.v 104 = m.v 193 → ¬ m.v 102 = m.v 122 → ¬ m.v 103 = m.v 113 → ¬ m.v 104 = m.v 112 → False := by
  intro n1388 n4479 n4494 n4510 n4525 n4540 n4556 n4709 n4724 n4740 n5169 n5184 n5200 n6089 n6104 n6120
  have n878 : ¬ m.q 922 = 1 := (fun tmp => c277285 m tmp)
  have n892 : ¬ m.q 923 = 1 := (fun tmp => c277293 m tmp)
  have n948 : ¬ m.q 932 = 1 := (fun tmp => c277309 m tmp)
  have n1088 : ¬ m.q 1013 = 1 := (fun tmp => c277317 m tmp)
  exact c21880 m n878 n892 n948 n1088 n1388 n4479 n4494 n4510 n4525 n4540 n4556 n4709 n4724 n4740 n5169 n5184 n5200 n6089 n6104 n6120

theorem c277372 (m : Model) : ¬ m.q 924 = 1 → ¬ m.q 933 = 1 → ¬ m.q 1014 = 1 → ¬ m.q 1743 = 1 → ¬ m.v 105 = m.v 285 → ¬ m.v 114 = m.v 204 → ¬ m.v 123 = m.v 195 → ¬ m.v 103 = m.v 285 → ¬ m.v 112 = m.v 204 → ¬ m.v 123 = m.v 193 → ¬ m.v 102 = m.v 285 → ¬ m.v 112 = m.v 195 → ¬ m.v 114 = m.v 193 → ¬ m.v 102 = m.v 204 → ¬ m.v 103 = m.v 195 → ¬ m.v 105 = m.v 193 → ¬ m.v 102 = m.v 123 → ¬ m.v 103 = m.v 114 → ¬ m.v 105 = m.v 112 → False := by
  intro n906 n962 n1103 n1402 n4480 n4495 n4511 n4571 n4586 n4602 n4755 n4770 n4786 n5215 n5230 n5246 n6135 n6150 n6166
  have n878 : ¬ m.q 922 = 1 := (fun tmp => c277285 m tmp)
  exact c21881 m n878 n906 n962 n1103 n1402 n4480 n4495 n4511 n4571 n4586 n4602 n4755 n4770 n4786 n5215 n5230 n5246 n6135 n6150 n6166

theorem c277374 (m : Model) : ¬ m.q 926 = 1 → ¬ m.q 935 = 1 → ¬ m.q 1016 = 1 → ¬ m.q 1745 = 1 → ¬ m.v 107 = m.v 287 → ¬ m.v 116 = m.v 206 → ¬ m.v 125 = m.v 197 → ¬ m.v 103 = m.v 287 → ¬ m.v 112 = m.v 206 → ¬ m.v 125 = m.v 193 → ¬ m.v 102 = m.v 287 → ¬ m.v 112 = m.v 197 → ¬ m.v 116 = m.v 193 → ¬ m.v 102 = m.v 206 → ¬ m.v 103 = m.v 197 → ¬ m.v 107 = m.v 193 → ¬ m.v 102 = m.v 125 → ¬ m.v 103 = m.v 116 → ¬ m.v 107 = m.v 112 → False := by
  intro n934 n990 n1133 n1430 n4482 n4497 n4513 n4663 n4678 n4694 n4847 n4862 n4878 n5307 n5322 n5338 n6227 n6242 n6258
  have n878 : ¬ m.q 922 = 1 := (fun tmp => c277285 m tmp)
  exact c21883 m n878 n934 n990 n1133 n1430 n4482 n4497 n4513 n4663 n4678 n4694 n4847 n4862 n4878 n5307 n5322 n5338 n6227 n6242 n6258

theorem c277375 (m : Model) : ¬ m.q 924 = 1 → ¬ m.q 942 = 1 → ¬ m.q 1023 = 1 → ¬ m.q 1752 = 1 → ¬ m.v 105 = m.v 294 → ¬ m.v 114 = m.v 213 → ¬ m.v 132 = m.v 195 → ¬ m.v 104 = m.v 294 → ¬ m.v 113 = m.v 213 → ¬ m.v 132 = m.v 194 → ¬ m.v 102 = m.v 294 → ¬ m.v 113 = m.v 195 → ¬ m.v 114 = m.v 194 → ¬ m.v 102 = m.v 213 → ¬ m.v 104 = m.v 195 → ¬ m.v 105 = m.v 194 → ¬ m.v 102 = m.v 132 → ¬ m.v 104 = m.v 114 → ¬ m.v 105 = m.v 113 → False := by
  intro n906 n1004 n1148 n1444 n4526 n4541 n4557 n4572 n4587 n4603 n4893 n4908 n4924 n5353 n5368 n5384 n6273 n6288 n6304
  have n892 : ¬ m.q 923 = 1 := (fun tmp => c277293 m tmp)
  exact c21884 m n892 n906 n1004 n1148 n1444 n4526 n4541 n4557 n4572 n4587 n4603 n4893 n4908 n4924 n5353 n5368 n5384 n6273 n6288 n6304

theorem c277376 (m : Model) : ¬ m.q 925 = 1 → ¬ m.q 943 = 1 → ¬ m.q 1024 = 1 → ¬ m.q 1753 = 1 → ¬ m.v 106 = m.v 295 → ¬ m.v 115 = m.v 214 → ¬ m.v 133 = m.v 196 → ¬ m.v 104 = m.v 295 → ¬ m.v 113 = m.v 214 → ¬ m.v 133 = m.v 194 → ¬ m.v 102 = m.v 295 → ¬ m.v 113 = m.v 196 → ¬ m.v 115 = m.v 194 → ¬ m.v 102 = m.v 214 → ¬ m.v 104 = m.v 196 → ¬ m.v 106 = m.v 194 → ¬ m.v 102 = m.v 133 → ¬ m.v 104 = m.v 115 → ¬ m.v 106 = m.v 113 → False := by
  intro n920 n1018 n1163 n1458 n4527 n4542 n4558 n4618 n4633 n4649 n4939 n4954 n4970 n5399 n5414 n5430 n6319 n6334 n6350
  have n892 : ¬ m.q 923 = 1 := (fun tmp => c277293 m tmp)
  exact c21885 m n892 n920 n1018 n1163 n1458 n4527 n4542 n4558 n4618 n4633 n4649 n4939 n4954 n4970 n5399 n5414 n5430 n6319 n6334 n6350

theorem c277381 (m : Model) : ¬ m.q 1014 = 1 → ¬ m.q 1023 = 1 → ¬ m.q 1104 = 1 → ¬ m.q 2562 = 1 → ¬ m.v 114 = m.v 375 → ¬ m.v 123 = m.v 294 → ¬ m.v 132 = m.v 285 → ¬ m.v 113 = m.v 375 → ¬ m.v 122 = m.v 294 → ¬ m.v 132 = m.v 284 → ¬ m.v 112 = m.v 375 → ¬ m.v 122 = m.v 285 → ¬ m.v 123 = m.v 284 → ¬ m.v 112 = m.v 294 → ¬ m.v 113 = m.v 285 → ¬ m.v 114 = m.v 284 → ¬ m.v 112 = m.v 132 → ¬ m.v 113 = m.v 123 → ¬ m.v 114 = m.v 122 → False := by
  intro n1103 n1148 n1238 n1678 n5170 n5185 n5201 n5216 n5231 n5247 n5354 n5369 n5385 n5630 n5645 n5661 n7009 n7024 n7040
  have n1088 : ¬ m.q 1013 = 1 := (fun tmp => c277317 m tmp)
  exact c21900 m n1088 n1103 n1148 n1238 n1678 n5170 n5185 n5201 n5216 n5231 n5247 n5354 n5369 n5385 n5630 n5645 n5661 n7009 n7024 n7040

theorem c277382 (m : Model) : ¬ m.q 1015 = 1 → ¬ m.q 1024 = 1 → ¬ m.q 1105 = 1 → ¬ m.v 115 = m.v 376 → ¬ m.v 124 = m.v 295 → ¬ m.v 133 = m.v 286 → ¬ m.v 113 = m.v 376 → ¬ m.v 122 = m.v 295 → ¬ m.v 133 = m.v 284 → ¬ m.v 112 = m.v 376 → ¬ m.v 122 = m.v 286 → ¬ m.v 124 = m.v 284 → ¬ m.v 112 = m.v 295 → ¬ m.v 113 = m.v 286 → ¬ m.v 115 = m.v 284 → ¬ m.v 112 = m.v 133 → ¬ m.v 113 = m.v 124 → ¬ m.v 115 = m.v 122 → False := by
  intro n1118 n1163 n1253 n5171 n5186 n5202 n5262 n5277 n5293 n5400 n5415 n5431 n5676 n5691 n5707 n7055 n7070 n7086
  have n1088 : ¬ m.q 1013 = 1 := (fun tmp => c277317 m tmp)
  have n1692 : ¬ m.q 2563 = 1 := (fun tmp => c277088 m tmp)
  exact c21901 m n1088 n1118 n1163 n1253 n1692 n5171 n5186 n5202 n5262 n5277 n5293 n5400 n5415 n5431 n5676 n5691 n5707 n7055 n7070 n7086

theorem c277383 (m : Model) : ¬ m.q 1016 = 1 → ¬ m.q 1025 = 1 → ¬ m.q 1106 = 1 → ¬ m.v 116 = m.v 377 → ¬ m.v 125 = m.v 296 → ¬ m.v 134 = m.v 287 → ¬ m.v 113 = m.v 377 → ¬ m.v 122 = m.v 296 → ¬ m.v 134 = m.v 284 → ¬ m.v 112 = m.v 377 → ¬ m.v 122 = m.v 287 → ¬ m.v 125 = m.v 284 → ¬ m.v 112 = m.v 296 → ¬ m.v 113 = m.v 287 → ¬ m.v 116 = m.v 284 → ¬ m.v 112 = m.v 134 → ¬ m.v 113 = m.v 125 → ¬ m.v 116 = m.v 122 → False := by
  intro n1133 n1178 n1268 n5172 n5187 n5203 n5308 n5323 n5339 n5446 n5461 n5477 n5722 n5737 n5753 n7101 n7116 n7132
  have n1088 : ¬ m.q 1013 = 1 := (fun tmp => c277317 m tmp)
  have n1706 : ¬ m.q 2564 = 1 := (fun tmp => c277108 m tmp)
  exact c21902 m n1088 n1133 n1178 n1268 n1706 n5172 n5187 n5203 n5308 n5323 n5339 n5446 n5461 n5477 n5722 n5737 n5753 n7101 n7116 n7132

theorem c277385 (m : Model) : ¬ m.q 1014 = 1 → ¬ m.q 1016 = 1 → ¬ m.q 1034 = 1 → ¬ m.q 1115 = 1 → ¬ m.v 116 = m.v 386 → ¬ m.v 125 = m.v 305 → ¬ m.v 143 = m.v 287 → ¬ m.v 114 = m.v 386 → ¬ m.v 123 = m.v 305 → ¬ m.v 143 = m.v 285 → ¬ m.v 112 = m.v 386 → ¬ m.v 123 = m.v 287 → ¬ m.v 125 = m.v 285 → ¬ m.v 112 = m.v 305 → ¬ m.v 114 = m.v 287 → ¬ m.v 116 = m.v 285 → ¬ m.v 112 = m.v 143 → ¬ m.v 114 = m.v 125 → ¬ m.v 116 = m.v 123 → False := by
  intro n1103 n1133 n1208 n1298 n5218 n5233 n5249 n5309 n5324 n5340 n5538 n5553 n5569 n5814 n5829 n5845 n7193 n7208 n7224
  have n1734 : ¬ m.q 2573 = 1 := (fun tmp => c277126 m tmp)
  exact c21904 m n1103 n1133 n1208 n1298 n1734 n5218 n5233 n5249 n5309 n5324 n5340 n5538 n5553 n5569 n5814 n5829 n5845 n7193 n7208 n7224

theorem c277388 (m : Model) : ¬ m.q 1023 = 1 → ¬ m.q 1025 = 1 → ¬ m.q 1034 = 1 → ¬ m.q 1196 = 1 → ¬ m.v 116 = m.v 467 → ¬ m.v 134 = m.v 305 → ¬ m.v 143 = m.v 296 → ¬ m.v 114 = m.v 467 → ¬ m.v 132 = m.v 305 → ¬ m.v 143 = m.v 294 → ¬ m.v 113 = m.v 467 → ¬ m.v 132 = m.v 296 → ¬ m.v 134 = m.v 294 → ¬ m.v 113 = m.v 305 → ¬ m.v 114 = m.v 296 → ¬ m.v 116 = m.v 294 → ¬ m.v 113 = m.v 143 → ¬ m.v 114 = m.v 134 → ¬ m.v 116 = m.v 132 → False := by
  intro n1148 n1178 n1208 n1343 n5356 n5371 n5387 n5447 n5462 n5478 n5539 n5554 n5570 n5952 n5967 n5983 n7331 n7346 n7362
  have n1777 : ¬ m.q 2654 = 1 := (fun tmp => c277144 m tmp)
  exact c21907 m n1148 n1178 n1208 n1343 n1777 n5356 n5371 n5387 n5447 n5462 n5478 n5539 n5554 n5570 n5952 n5967 n5983 n7331 n7346 n7362

theorem c277389 (m : Model) : ¬ m.q 1024 = 1 → ¬ m.q 1025 = 1 → ¬ m.q 1043 = 1 → ¬ m.q 1205 = 1 → ¬ m.v 116 = m.v 476 → ¬ m.v 134 = m.v 314 → ¬ m.v 152 = m.v 296 → ¬ m.v 115 = m.v 476 → ¬ m.v 133 = m.v 314 → ¬ m.v 152 = m.v 295 → ¬ m.v 113 = m.v 476 → ¬ m.v 133 = m.v 296 → ¬ m.v 134 = m.v 295 → ¬ m.v 113 = m.v 314 → ¬ m.v 115 = m.v 296 → ¬ m.v 116 = m.v 295 → ¬ m.v 113 = m.v 152 → ¬ m.v 115 = m.v 134 → ¬ m.v 116 = m.v 133 → False := by
  intro n1163 n1178 n1223 n1358 n5402 n5417 n5433 n5448 n5463 n5479 n5585 n5600 n5616 n5998 n6013 n6029 n7377 n7392 n7408
  have n1792 : ¬ m.q 2663 = 1 := (fun tmp => c277170 m tmp)
  exact c21908 m n1163 n1178 n1223 n1358 n1792 n5402 n5417 n5433 n5448 n5463 n5479 n5585 n5600 n5616 n5998 n6013 n6029 n7377 n7392 n7408

theorem c277392 (m : Model) : ¬ m.q 1104 = 1 → ¬ m.q 1106 = 1 → ¬ m.q 1115 = 1 → ¬ m.q 1196 = 1 → ¬ m.v 125 = m.v 467 → ¬ m.v 134 = m.v 386 → ¬ m.v 143 = m.v 377 → ¬ m.v 123 = m.v 467 → ¬ m.v 132 = m.v 386 → ¬ m.v 143 = m.v 375 → ¬ m.v 122 = m.v 467 → ¬ m.v 132 = m.v 377 → ¬ m.v 134 = m.v 375 → ¬ m.v 122 = m.v 386 → ¬ m.v 123 = m.v 377 → ¬ m.v 125 = m.v 375 → ¬ m.v 122 = m.v 143 → ¬ m.v 123 = m.v 134 → ¬ m.v 125 = m.v 132 → False := by
  intro n1238 n1268 n1298 n1343 n5632 n5647 n5663 n5723 n5738 n5754 n5815 n5830 n5846 n5953 n5968 n5984 n7515 n7530 n7546
  have n1836 : ¬ m.q 3383 = 1 := (fun tmp => c277161 m tmp)
  exact c21911 m n1238 n1268 n1298 n1343 n1836 n5632 n5647 n5663 n5723 n5738 n5754 n5815 n5830 n5846 n5953 n5968 n5984 n7515 n7530 n7546

theorem c277393 (m : Model) : ¬ m.q 1105 = 1 → ¬ m.q 1106 = 1 → ¬ m.q 1124 = 1 → ¬ m.q 1205 = 1 → ¬ m.v 125 = m.v 476 → ¬ m.v 134 = m.v 395 → ¬ m.v 152 = m.v 377 → ¬ m.v 124 = m.v 476 → ¬ m.v 133 = m.v 395 → ¬ m.v 152 = m.v 376 → ¬ m.v 122 = m.v 476 → ¬ m.v 133 = m.v 377 → ¬ m.v 134 = m.v 376 → ¬ m.v 122 = m.v 395 → ¬ m.v 124 = m.v 377 → ¬ m.v 125 = m.v 376 → ¬ m.v 122 = m.v 152 → ¬ m.v 124 = m.v 134 → ¬ m.v 125 = m.v 133 → False := by
  intro n1253 n1268 n1313 n1358 n5678 n5693 n5709 n5724 n5739 n5755 n5861 n5876 n5892 n5999 n6014 n6030 n7561 n7576 n7592
  have n1850 : ¬ m.q 3392 = 1 := (fun tmp => c277179 m tmp)
  exact c21912 m n1253 n1268 n1313 n1358 n1850 n5678 n5693 n5709 n5724 n5739 n5755 n5861 n5876 n5892 n5999 n6014 n6030 n7561 n7576 n7592

theorem c277394 (m : Model) : ¬ m.q 1114 = 1 → ¬ m.q 1115 = 1 → ¬ m.q 1124 = 1 → ¬ m.q 1286 = 1 → ¬ m.v 125 = m.v 557 → ¬ m.v 143 = m.v 395 → ¬ m.v 152 = m.v 386 → ¬ m.v 124 = m.v 557 → ¬ m.v 142 = m.v 395 → ¬ m.v 152 = m.v 385 → ¬ m.v 123 = m.v 557 → ¬ m.v 142 = m.v 386 → ¬ m.v 143 = m.v 385 → ¬ m.v 123 = m.v 395 → ¬ m.v 124 = m.v 386 → ¬ m.v 125 = m.v 385 → ¬ m.v 123 = m.v 152 → ¬ m.v 124 = m.v 143 → ¬ m.v 125 = m.v 142 → False := by
  intro n1283 n1298 n1313 n1373 n5770 n5785 n5801 n5816 n5831 n5847 n5862 n5877 n5893 n6045 n6060 n6076 n7607 n7622 n7638
  have n1864 : ¬ m.q 3473 = 1 := (fun tmp => c277196 m tmp)
  exact c21913 m n1283 n1298 n1313 n1373 n1864 n5770 n5785 n5801 n5816 n5831 n5847 n5862 n5877 n5893 n6045 n6060 n6076 n7607 n7622 n7638

theorem c277395 (m : Model) : ¬ m.q 1195 = 1 → ¬ m.q 1196 = 1 → ¬ m.q 1205 = 1 → ¬ m.q 1286 = 1 → ¬ m.v 134 = m.v 557 → ¬ m.v 143 = m.v 476 → ¬ m.v 152 = m.v 467 → ¬ m.v 133 = m.v 557 → ¬ m.v 142 = m.v 476 → ¬ m.v 152 = m.v 466 → ¬ m.v 132 = m.v 557 → ¬ m.v 142 = m.v 467 → ¬ m.v 143 = m.v 466 → ¬ m.v 132 = m.v 476 → ¬ m.v 133 = m.v 467 → ¬ m.v 134 = m.v 466 → ¬ m.v 132 = m.v 152 → ¬ m.v 133 = m.v 143 → ¬ m.v 134 = m.v 142 → False := by
  intro n1328 n1343 n1358 n1373 n5908 n5923 n5939 n5954 n5969 n5985 n6000 n6015 n6031 n6046 n6061 n6077 n7653 n7668 n7684
  have n1879 : ¬ m.q 4202 = 1 := (fun tmp => c277205 m tmp)
  exact c21914 m n1328 n1343 n1358 n1373 n1879 n5908 n5923 n5939 n5954 n5969 n5985 n6000 n6015 n6031 n6046 n6061 n6077 n7653 n7668 n7684

theorem c277396 (m : Model) : ¬ m.q 1742 = 1 → ¬ m.q 1744 = 1 → ¬ m.q 1753 = 1 → ¬ m.q 1834 = 1 → ¬ m.v 196 = m.v 376 → ¬ m.v 205 = m.v 295 → ¬ m.v 214 = m.v 286 → ¬ m.v 194 = m.v 376 → ¬ m.v 203 = m.v 295 → ¬ m.v 214 = m.v 284 → ¬ m.v 193 = m.v 376 → ¬ m.v 203 = m.v 286 → ¬ m.v 205 = m.v 284 → ¬ m.v 193 = m.v 295 → ¬ m.v 194 = m.v 286 → ¬ m.v 196 = m.v 284 → ¬ m.v 193 = m.v 214 → ¬ m.v 194 = m.v 205 → ¬ m.v 196 = m.v 203 → False := by
  intro n1388 n1416 n1458 n1543 n6091 n6106 n6122 n6182 n6197 n6213 n6320 n6335 n6351 n6596 n6611 n6627 n7056 n7071 n7087
  have n1692 : ¬ m.q 2563 = 1 := (fun tmp => c277088 m tmp)
  exact c21916 m n1388 n1416 n1458 n1543 n1692 n6091 n6106 n6122 n6182 n6197 n6213 n6320 n6335 n6351 n6596 n6611 n6627 n7056 n7071 n7087

theorem c277397 (m : Model) : ¬ m.q 1742 = 1 → ¬ m.q 1745 = 1 → ¬ m.q 1754 = 1 → ¬ m.q 1835 = 1 → ¬ m.v 197 = m.v 377 → ¬ m.v 206 = m.v 296 → ¬ m.v 215 = m.v 287 → ¬ m.v 194 = m.v 377 → ¬ m.v 203 = m.v 296 → ¬ m.v 215 = m.v 284 → ¬ m.v 193 = m.v 377 → ¬ m.v 203 = m.v 287 → ¬ m.v 206 = m.v 284 → ¬ m.v 193 = m.v 296 → ¬ m.v 194 = m.v 287 → ¬ m.v 197 = m.v 284 → ¬ m.v 193 = m.v 215 → ¬ m.v 194 = m.v 206 → ¬ m.v 197 = m.v 203 → False := by
  intro n1388 n1430 n1472 n1558 n6092 n6107 n6123 n6228 n6243 n6259 n6366 n6381 n6397 n6642 n6657 n6673 n7102 n7117 n7133
  have n1706 : ¬ m.q 2564 = 1 := (fun tmp => c277108 m tmp)
  exact c21917 m n1388 n1430 n1472 n1558 n1706 n6092 n6107 n6123 n6228 n6243 n6259 n6366 n6381 n6397 n6642 n6657 n6673 n7102 n7117 n7133

theorem c277399 (m : Model) : ¬ m.q 1743 = 1 → ¬ m.q 1745 = 1 → ¬ m.q 1763 = 1 → ¬ m.q 1844 = 1 → ¬ m.v 197 = m.v 386 → ¬ m.v 206 = m.v 305 → ¬ m.v 224 = m.v 287 → ¬ m.v 195 = m.v 386 → ¬ m.v 204 = m.v 305 → ¬ m.v 224 = m.v 285 → ¬ m.v 193 = m.v 386 → ¬ m.v 204 = m.v 287 → ¬ m.v 206 = m.v 285 → ¬ m.v 193 = m.v 305 → ¬ m.v 195 = m.v 287 → ¬ m.v 197 = m.v 285 → ¬ m.v 193 = m.v 224 → ¬ m.v 195 = m.v 206 → ¬ m.v 197 = m.v 204 → False := by
  intro n1402 n1430 n1500 n1588 n6138 n6153 n6169 n6229 n6244 n6260 n6458 n6473 n6489 n6734 n6749 n6765 n7194 n7209 n7225
  have n1734 : ¬ m.q 2573 = 1 := (fun tmp => c277126 m tmp)
  exact c21919 m n1402 n1430 n1500 n1588 n1734 n6138 n6153 n6169 n6229 n6244 n6260 n6458 n6473 n6489 n6734 n6749 n6765 n7194 n7209 n7225

theorem c277402 (m : Model) : ¬ m.q 1752 = 1 → ¬ m.q 1754 = 1 → ¬ m.q 1763 = 1 → ¬ m.q 1925 = 1 → ¬ m.v 197 = m.v 467 → ¬ m.v 215 = m.v 305 → ¬ m.v 224 = m.v 296 → ¬ m.v 195 = m.v 467 → ¬ m.v 213 = m.v 305 → ¬ m.v 224 = m.v 294 → ¬ m.v 194 = m.v 467 → ¬ m.v 213 = m.v 296 → ¬ m.v 215 = m.v 294 → ¬ m.v 194 = m.v 305 → ¬ m.v 195 = m.v 296 → ¬ m.v 197 = m.v 294 → ¬ m.v 194 = m.v 224 → ¬ m.v 195 = m.v 215 → ¬ m.v 197 = m.v 213 → False := by
  intro n1444 n1472 n1500 n1633 n6276 n6291 n6307 n6367 n6382 n6398 n6459 n6474 n6490 n6872 n6887 n6903 n7332 n7347 n7363
  have n1777 : ¬ m.q 2654 = 1 := (fun tmp => c277144 m tmp)
  exact c21922 m n1444 n1472 n1500 n1633 n1777 n6276 n6291 n6307 n6367 n6382 n6398 n6459 n6474 n6490 n6872 n6887 n6903 n7332 n7347 n7363

theorem c277405 (m : Model) : ¬ m.q 1833 = 1 → ¬ m.q 1834 = 1 → ¬ m.q 1843 = 1 → ¬ m.q 1924 = 1 → ¬ m.v 205 = m.v 466 → ¬ m.v 214 = m.v 385 → ¬ m.v 223 = m.v 376 → ¬ m.v 204 = m.v 466 → ¬ m.v 213 = m.v 385 → ¬ m.v 223 = m.v 375 → ¬ m.v 203 = m.v 466 → ¬ m.v 213 = m.v 376 → ¬ m.v 214 = m.v 375 → ¬ m.v 203 = m.v 385 → ¬ m.v 204 = m.v 376 → ¬ m.v 205 = m.v 375 → ¬ m.v 203 = m.v 223 → ¬ m.v 204 = m.v 214 → ¬ m.v 205 = m.v 213 → False := by
  intro n1528 n1543 n1573 n1618 n6551 n6566 n6582 n6597 n6612 n6628 n6689 n6704 n6720 n6827 n6842 n6858 n7470 n7485 n7501
  have n1822 : ¬ m.q 3382 = 1 := (fun tmp => c277135 m tmp)
  exact c21925 m n1528 n1543 n1573 n1618 n1822 n6551 n6566 n6582 n6597 n6612 n6628 n6689 n6704 n6720 n6827 n6842 n6858 n7470 n7485 n7501

theorem c277406 (m : Model) : ¬ m.q 1833 = 1 → ¬ m.q 1835 = 1 → ¬ m.q 1844 = 1 → ¬ m.q 1925 = 1 → ¬ m.v 206 = m.v 467 → ¬ m.v 215 = m.v 386 → ¬ m.v 224 = m.v 377 → ¬ m.v 204 = m.v 467 → ¬ m.v 213 = m.v 386 → ¬ m.v 224 = m.v 375 → ¬ m.v 203 = m.v 467 → ¬ m.v 213 = m.v 377 → ¬ m.v 215 = m.v 375 → ¬ m.v 203 = m.v 386 → ¬ m.v 204 = m.v 377 → ¬ m.v 206 = m.v 375 → ¬ m.v 203 = m.v 224 → ¬ m.v 204 = m.v 215 → ¬ m.v 206 = m.v 213 → False := by
  intro n1528 n1558 n1588 n1633 n6552 n6567 n6583 n6643 n6658 n6674 n6735 n6750 n6766 n6873 n6888 n6904 n7516 n7531 n7547
  have n1836 : ¬ m.q 3383 = 1 := (fun tmp => c277161 m tmp)
  exact c21926 m n1528 n1558 n1588 n1633 n1836 n6552 n6567 n6583 n6643 n6658 n6674 n6735 n6750 n6766 n6873 n6888 n6904 n7516 n7531 n7547

theorem c277411 (m : Model) : ¬ m.q 2562 = 1 → ¬ m.v 287 = m.v 467 → ¬ m.v 296 = m.v 386 → ¬ m.v 305 = m.v 377 → ¬ m.v 285 = m.v 467 → ¬ m.v 294 = m.v 386 → ¬ m.v 305 = m.v 375 → ¬ m.v 284 = m.v 467 → ¬ m.v 294 = m.v 377 → ¬ m.v 296 = m.v 375 → ¬ m.v 284 = m.v 386 → ¬ m.v 285 = m.v 377 → ¬ m.v 287 = m.v 375 → ¬ m.v 284 = m.v 305 → ¬ m.v 285 = m.v 296 → ¬ m.v 287 = m.v 294 → False := by
  intro n1678 n7012 n7027 n7043 n7103 n7118 n7134 n7195 n7210 n7226 n7333 n7348 n7364 n7517 n7532 n7548
  have n1706 : ¬ m.q 2564 = 1 := (fun tmp => c277108 m tmp)
  have n1734 : ¬ m.q 2573 = 1 := (fun tmp => c277126 m tmp)
  have n1777 : ¬ m.q 2654 = 1 := (fun tmp => c277144 m tmp)
  have n1836 : ¬ m.q 3383 = 1 := (fun tmp => c277161 m tmp)
  exact c21931 m n1678 n1706 n1734 n1777 n1836 n7012 n7027 n7043 n7103 n7118 n7134 n7195 n7210 n7226 n7333 n7348 n7364 n7517 n7532 n7548

theorem c277412 (m : Model) : ¬ m.v 287 = m.v 476 → ¬ m.v 296 = m.v 395 → ¬ m.v 314 = m.v 377 → ¬ m.v 286 = m.v 476 → ¬ m.v 295 = m.v 395 → ¬ m.v 314 = m.v 376 → ¬ m.v 284 = m.v 476 → ¬ m.v 295 = m.v 377 → ¬ m.v 296 = m.v 376 → ¬ m.v 284 = m.v 395 → ¬ m.v 286 = m.v 377 → ¬ m.v 287 = m.v 376 → ¬ m.v 284 = m.v 314 → ¬ m.v 286 = m.v 296 → ¬ m.v 287 = m.v 295 → False := by
  intro n7058 n7073 n7089 n7104 n7119 n7135 n7241 n7256 n7272 n7379 n7394 n7410 n7563 n7578 n7594
  have n1692 : ¬ m.q 2563 = 1 := (fun tmp => c277088 m tmp)
  have n1706 : ¬ m.q 2564 = 1 := (fun tmp => c277108 m tmp)
  have n1748 : ¬ m.q 2582 = 1 := (fun tmp => c277153 m tmp)
  have n1792 : ¬ m.q 2663 = 1 := (fun tmp => c277170 m tmp)
  have n1850 : ¬ m.q 3392 = 1 := (fun tmp => c277179 m tmp)
  exact c21932 m n1692 n1706 n1748 n1792 n1850 n7058 n7073 n7089 n7104 n7119 n7135 n7241 n7256 n7272 n7379 n7394 n7410 n7563 n7578 n7594

theorem c277413 (m : Model) : ¬ m.v 287 = m.v 557 → ¬ m.v 305 = m.v 395 → ¬ m.v 314 = m.v 386 → ¬ m.v 286 = m.v 557 → ¬ m.v 304 = m.v 395 → ¬ m.v 314 = m.v 385 → ¬ m.v 285 = m.v 557 → ¬ m.v 304 = m.v 386 → ¬ m.v 305 = m.v 385 → ¬ m.v 285 = m.v 395 → ¬ m.v 286 = m.v 386 → ¬ m.v 287 = m.v 385 → ¬ m.v 285 = m.v 314 → ¬ m.v 286 = m.v 305 → ¬ m.v 287 = m.v 304 → False := by
  intro n7150 n7165 n7181 n7196 n7211 n7227 n7242 n7257 n7273 n7425 n7440 n7456 n7609 n7624 n7640
  have n1720 : ¬ m.q 2572 = 1 := (fun tmp => c277098 m tmp)
  have n1734 : ¬ m.q 2573 = 1 := (fun tmp => c277126 m tmp)
  have n1748 : ¬ m.q 2582 = 1 := (fun tmp => c277153 m tmp)
  have n1807 : ¬ m.q 2744 = 1 := (fun tmp => c277188 m tmp)
  have n1864 : ¬ m.q 3473 = 1 := (fun tmp => c277196 m tmp)
  exact c21933 m n1720 n1734 n1748 n1807 n1864 n7150 n7165 n7181 n7196 n7211 n7227 n7242 n7257 n7273 n7425 n7440 n7456 n7609 n7624 n7640

theorem c277414 (m : Model) : ¬ m.v 296 = m.v 557 → ¬ m.v 305 = m.v 476 → ¬ m.v 314 = m.v 467 → ¬ m.v 295 = m.v 557 → ¬ m.v 304 = m.v 476 → ¬ m.v 314 = m.v 466 → ¬ m.v 294 = m.v 557 → ¬ m.v 304 = m.v 467 → ¬ m.v 305 = m.v 466 → ¬ m.v 294 = m.v 476 → ¬ m.v 295 = m.v 467 → ¬ m.v 296 = m.v 466 → ¬ m.v 294 = m.v 314 → ¬ m.v 295 = m.v 305 → ¬ m.v 296 = m.v 304 → False := by
  intro n7288 n7303 n7319 n7334 n7349 n7365 n7380 n7395 n7411 n7426 n7441 n7457 n7655 n7670 n7686
  have n1762 : ¬ m.q 2653 = 1 := (fun tmp => c277116 m tmp)
  have n1777 : ¬ m.q 2654 = 1 := (fun tmp => c277144 m tmp)
  have n1792 : ¬ m.q 2663 = 1 := (fun tmp => c277170 m tmp)
  have n1807 : ¬ m.q 2744 = 1 := (fun tmp => c277188 m tmp)
  have n1879 : ¬ m.q 4202 = 1 := (fun tmp => c277205 m tmp)
  exact c21934 m n1762 n1777 n1792 n1807 n1879 n7288 n7303 n7319 n7334 n7349 n7365 n7380 n7395 n7411 n7426 n7441 n7457 n7655 n7670 n7686

theorem c277415 (m : Model) : ¬ m.v 377 = m.v 557 → ¬ m.v 386 = m.v 476 → ¬ m.v 395 = m.v 467 → ¬ m.v 376 = m.v 557 → ¬ m.v 385 = m.v 476 → ¬ m.v 395 = m.v 466 → ¬ m.v 375 = m.v 557 → ¬ m.v 385 = m.v 467 → ¬ m.v 386 = m.v 466 → ¬ m.v 375 = m.v 476 → ¬ m.v 376 = m.v 467 → ¬ m.v 377 = m.v 466 → ¬ m.v 375 = m.v 395 → ¬ m.v 376 = m.v 386 → ¬ m.v 377 = m.v 385 → False := by
  intro n7472 n7487 n7503 n7518 n7533 n7549 n7564 n7579 n7595 n7610 n7625 n7641 n7656 n7671 n7687
  have n1822 : ¬ m.q 3382 = 1 := (fun tmp => c277135 m tmp)
  have n1836 : ¬ m.q 3383 = 1 := (fun tmp => c277161 m tmp)
  have n1850 : ¬ m.q 3392 = 1 := (fun tmp => c277179 m tmp)
  have n1864 : ¬ m.q 3473 = 1 := (fun tmp => c277196 m tmp)
  have n1879 : ¬ m.q 4202 = 1 := (fun tmp => c277205 m tmp)
  exact c21935 m n1822 n1836 n1850 n1864 n1879 n7472 n7487 n7503 n7518 n7533 n7549 n7564 n7579 n7595 n7610 n7625 n7641 n7656 n7671 n7687

theorem c277416 (m : Model) : ¬ m.v 12 ≤ m.v 11 → False := by
  intro n16
  have n17 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c277219 m tmp)
  exact neg_total n17 n16

theorem c277419 (m : Model) : ¬ m.v 21 ≤ m.v 11 → False := by
  intro n14
  have n15 : ¬ m.v 11 ≤ m.v 21 := (fun tmp => c277218 m tmp)
  exact neg_total n15 n14

theorem c277421 (m : Model) : ¬ m.v 23 ≤ m.v 11 → False := by
  intro n46
  have n47 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => c277235 m tmp)
  exact neg_total n47 n46

theorem c277423 (m : Model) : ¬ m.v 103 ≤ m.v 11 → False := by
  intro n26
  have n27 : ¬ m.v 11 ≤ m.v 103 := (fun tmp => c277224 m tmp)
  exact neg_total n27 n26

theorem c277424 (m : Model) : ¬ m.v 104 ≤ m.v 11 → False := by
  intro n42
  have n43 : ¬ m.v 11 ≤ m.v 104 := (fun tmp => c277233 m tmp)
  exact neg_total n43 n42

theorem c277427 (m : Model) : ¬ m.v 21 ≤ m.v 12 → False := by
  intro n12
  have n13 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c277217 m tmp)
  exact neg_total n13 n12

theorem c277428 (m : Model) : ¬ m.v 31 ≤ m.v 12 → False := by
  intro n108
  have n109 : ¬ m.v 12 ≤ m.v 31 := (fun tmp => c277242 m tmp)
  exact neg_total n109 n108

theorem c277429 (m : Model) : ¬ m.v 32 ≤ m.v 12 → False := by
  intro n124
  have n125 : ¬ m.v 12 ≤ m.v 32 := (fun tmp => c277250 m tmp)
  exact neg_total n125 n124

theorem c277431 (m : Model) : ¬ m.v 112 ≤ m.v 12 → False := by
  intro n104
  have n105 : ¬ m.v 12 ≤ m.v 112 := (fun tmp => c277240 m tmp)
  exact neg_total n105 n104

theorem c277432 (m : Model) : ¬ m.v 113 ≤ m.v 12 → False := by
  intro n120
  have n121 : ¬ m.v 12 ≤ m.v 113 := (fun tmp => c277248 m tmp)
  exact neg_total n121 n120

theorem c277433 (m : Model) : ¬ m.v 14 ≤ m.v 13 → False := by
  intro n189
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_total n190 n189

theorem c277434 (m : Model) : ¬ m.v 22 ≤ m.v 13 → False := by
  intro n28
  have n29 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c277225 m tmp)
  exact neg_total n29 n28

theorem c277435 (m : Model) : ¬ m.v 31 ≤ m.v 13 → False := by
  intro n106
  have n107 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c277241 m tmp)
  exact neg_total n107 n106

theorem c277436 (m : Model) : ¬ m.v 41 ≤ m.v 13 → False := by
  intro n187
  have n188 : ¬ m.v 13 ≤ m.v 41 := (fun tmp => c277267 m tmp)
  exact neg_total n188 n187

theorem c277437 (m : Model) : ¬ m.v 103 ≤ m.v 13 → False := by
  intro n24
  have n25 : ¬ m.v 13 ≤ m.v 103 := (fun tmp => c277223 m tmp)
  exact neg_total n25 n24

theorem c277438 (m : Model) : ¬ m.v 112 ≤ m.v 13 → False := by
  intro n102
  have n103 : ¬ m.v 13 ≤ m.v 112 := (fun tmp => c277239 m tmp)
  exact neg_total n103 n102

theorem c277439 (m : Model) : ¬ m.v 122 ≤ m.v 13 → False := by
  intro n183
  have n184 : ¬ m.v 13 ≤ m.v 122 := (fun tmp => c277265 m tmp)
  exact neg_total n184 n183

theorem c277440 (m : Model) : ¬ m.v 23 ≤ m.v 14 → False := by
  intro n44
  have n45 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c277234 m tmp)
  exact neg_total n45 n44

theorem c277441 (m : Model) : ¬ m.v 32 ≤ m.v 14 → False := by
  intro n122
  have n123 : ¬ m.v 14 ≤ m.v 32 := (fun tmp => c277249 m tmp)
  exact neg_total n123 n122

theorem c277443 (m : Model) : ¬ m.v 104 ≤ m.v 14 → False := by
  intro n40
  have n41 : ¬ m.v 14 ≤ m.v 104 := (fun tmp => c277232 m tmp)
  exact neg_total n41 n40

theorem c277444 (m : Model) : ¬ m.v 113 ≤ m.v 14 → False := by
  intro n118
  have n119 : ¬ m.v 14 ≤ m.v 113 := (fun tmp => c277247 m tmp)
  exact neg_total n119 n118

theorem c277446 (m : Model) : ¬ m.v 22 ≤ m.v 21 → False := by
  intro n345
  have n346 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c277259 m tmp)
  exact neg_total n346 n345

theorem c277448 (m : Model) : ¬ m.v 31 ≤ m.v 21 → False := by
  intro n343
  have n344 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => c277258 m tmp)
  exact neg_total n344 n343

theorem c277449 (m : Model) : ¬ m.v 32 ≤ m.v 21 → False := by
  intro n358
  have n359 : ¬ m.v 21 ≤ m.v 32 := (fun tmp => c277274 m tmp)
  exact neg_total n359 n358

theorem c277450 (m : Model) : ¬ m.v 102 ≤ m.v 21 → False := by
  intro n6
  have n7 : ¬ m.v 21 ≤ m.v 102 := (fun tmp => c277214 m tmp)
  exact neg_total n7 n6

theorem c277451 (m : Model) : ¬ m.v 193 ≤ m.v 21 → False := by
  intro n339
  have n340 : ¬ m.v 21 ≤ m.v 193 := (fun tmp => c277256 m tmp)
  exact neg_total n340 n339

theorem c277452 (m : Model) : ¬ m.v 194 ≤ m.v 21 → False := by
  intro n354
  have n355 : ¬ m.v 21 ≤ m.v 194 := (fun tmp => c277272 m tmp)
  exact neg_total n355 n354

theorem c277453 (m : Model) : ¬ m.v 23 ≤ m.v 22 → False := by
  intro n421
  have n422 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c277283 m tmp)
  exact neg_total n422 n421

theorem c277454 (m : Model) : ¬ m.v 31 ≤ m.v 22 → False := by
  intro n341
  have n342 : ¬ m.v 22 ≤ m.v 31 := (fun tmp => c277257 m tmp)
  exact neg_total n342 n341

theorem c277455 (m : Model) : ¬ m.v 41 ≤ m.v 22 → False := by
  intro n419
  have n420 : ¬ m.v 22 ≤ m.v 41 := (fun tmp => c277282 m tmp)
  exact neg_total n420 n419

theorem c277456 (m : Model) : ¬ m.v 103 ≤ m.v 22 → False := by
  intro n22
  have n23 : ¬ m.v 22 ≤ m.v 103 := (fun tmp => c277222 m tmp)
  exact neg_total n23 n22

theorem c277457 (m : Model) : ¬ m.v 193 ≤ m.v 22 → False := by
  intro n337
  have n338 : ¬ m.v 22 ≤ m.v 193 := (fun tmp => c277255 m tmp)
  exact neg_total n338 n337

theorem c277458 (m : Model) : ¬ m.v 203 ≤ m.v 22 → False := by
  intro n415
  have n416 : ¬ m.v 22 ≤ m.v 203 := (fun tmp => c277280 m tmp)
  exact neg_total n416 n415

theorem c277459 (m : Model) : ¬ m.v 32 ≤ m.v 23 → False := by
  intro n356
  have n357 : ¬ m.v 23 ≤ m.v 32 := (fun tmp => c277273 m tmp)
  exact neg_total n357 n356

theorem c277460 (m : Model) : ¬ m.v 41 ≤ m.v 23 → False := by
  intro n417
  have n418 : ¬ m.v 23 ≤ m.v 41 := (fun tmp => c277281 m tmp)
  exact neg_total n418 n417

theorem c277461 (m : Model) : ¬ m.v 104 ≤ m.v 23 → False := by
  intro n38
  have n39 : ¬ m.v 23 ≤ m.v 104 := (fun tmp => c277231 m tmp)
  exact neg_total n39 n38

theorem c277462 (m : Model) : ¬ m.v 194 ≤ m.v 23 → False := by
  intro n352
  have n353 : ¬ m.v 23 ≤ m.v 194 := (fun tmp => c277271 m tmp)
  exact neg_total n353 n352

theorem c277463 (m : Model) : ¬ m.v 203 ≤ m.v 23 → False := by
  intro n413
  have n414 : ¬ m.v 23 ≤ m.v 203 := (fun tmp => c277279 m tmp)
  exact neg_total n414 n413

theorem c277464 (m : Model) : ¬ m.v 32 ≤ m.v 31 → False := by
  intro n580
  have n581 : ¬ m.v 31 ≤ m.v 32 := (fun tmp => c277308 m tmp)
  exact neg_total n581 n580

theorem c277465 (m : Model) : ¬ m.v 41 ≤ m.v 31 → False := by
  intro n578
  have n579 : ¬ m.v 31 ≤ m.v 41 := (fun tmp => c277307 m tmp)
  exact neg_total n579 n578

theorem c277466 (m : Model) : ¬ m.v 112 ≤ m.v 31 → False := by
  intro n100
  have n101 : ¬ m.v 31 ≤ m.v 112 := (fun tmp => c277238 m tmp)
  exact neg_total n101 n100

theorem c277468 (m : Model) : ¬ m.v 284 ≤ m.v 31 → False := by
  intro n574
  have n575 : ¬ m.v 31 ≤ m.v 284 := (fun tmp => c277305 m tmp)
  exact neg_total n575 n574

theorem c277469 (m : Model) : ¬ m.v 41 ≤ m.v 32 → False := by
  intro n576
  have n577 : ¬ m.v 32 ≤ m.v 41 := (fun tmp => c277306 m tmp)
  exact neg_total n577 n576

theorem c277470 (m : Model) : ¬ m.v 113 ≤ m.v 32 → False := by
  intro n116
  have n117 : ¬ m.v 32 ≤ m.v 113 := (fun tmp => c277246 m tmp)
  exact neg_total n117 n116

theorem c277471 (m : Model) : ¬ m.v 194 ≤ m.v 32 → False := by
  intro n350
  have n351 : ¬ m.v 32 ≤ m.v 194 := (fun tmp => c277270 m tmp)
  exact neg_total n351 n350

theorem c277472 (m : Model) : ¬ m.v 284 ≤ m.v 32 → False := by
  intro n572
  have n573 : ¬ m.v 32 ≤ m.v 284 := (fun tmp => c277304 m tmp)
  exact neg_total n573 n572

theorem c277473 (m : Model) : ¬ m.v 122 ≤ m.v 41 → False := by
  intro n179
  have n180 : ¬ m.v 41 ≤ m.v 122 := (fun tmp => c277263 m tmp)
  exact neg_total n180 n179

theorem c277474 (m : Model) : ¬ m.v 203 ≤ m.v 41 → False := by
  intro n411
  have n412 : ¬ m.v 41 ≤ m.v 203 := (fun tmp => c277278 m tmp)
  exact neg_total n412 n411

theorem c277476 (m : Model) : ¬ m.v 103 ≤ m.v 102 → False := by
  intro n889
  have n890 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c277291 m tmp)
  exact neg_total n890 n889

theorem c277477 (m : Model) : ¬ m.v 104 ≤ m.v 102 → False := by
  intro n903
  have n904 : ¬ m.v 102 ≤ m.v 104 := (fun tmp => c277299 m tmp)
  exact neg_total n904 n903

theorem c277478 (m : Model) : ¬ m.v 112 ≤ m.v 102 → False := by
  intro n887
  have n888 : ¬ m.v 102 ≤ m.v 112 := (fun tmp => c277290 m tmp)
  exact neg_total n888 n887

theorem c277479 (m : Model) : ¬ m.v 113 ≤ m.v 102 → False := by
  intro n901
  have n902 : ¬ m.v 102 ≤ m.v 113 := (fun tmp => c277298 m tmp)
  exact neg_total n902 n901

theorem c277480 (m : Model) : ¬ m.v 193 ≤ m.v 102 → False := by
  intro n883
  have n884 : ¬ m.v 102 ≤ m.v 193 := (fun tmp => c277288 m tmp)
  exact neg_total n884 n883

theorem c277481 (m : Model) : ¬ m.v 194 ≤ m.v 102 → False := by
  intro n897
  have n898 : ¬ m.v 102 ≤ m.v 194 := (fun tmp => c277296 m tmp)
  exact neg_total n898 n897

theorem c277483 (m : Model) : ¬ m.v 112 ≤ m.v 103 → False := by
  intro n885
  have n886 : ¬ m.v 103 ≤ m.v 112 := (fun tmp => c277289 m tmp)
  exact neg_total n886 n885

theorem c277484 (m : Model) : ¬ m.v 122 ≤ m.v 103 → False := by
  intro n957
  have n958 : ¬ m.v 103 ≤ m.v 122 := (fun tmp => c277314 m tmp)
  exact neg_total n958 n957

theorem c277485 (m : Model) : ¬ m.v 193 ≤ m.v 103 → False := by
  intro n881
  have n882 : ¬ m.v 103 ≤ m.v 193 := (fun tmp => c277287 m tmp)
  exact neg_total n882 n881

theorem c277486 (m : Model) : ¬ m.v 203 ≤ m.v 103 → False := by
  intro n953
  have n954 : ¬ m.v 103 ≤ m.v 203 := (fun tmp => c277312 m tmp)
  exact neg_total n954 n953

theorem c277487 (m : Model) : ¬ m.v 113 ≤ m.v 104 → False := by
  intro n899
  have n900 : ¬ m.v 104 ≤ m.v 113 := (fun tmp => c277297 m tmp)
  exact neg_total n900 n899

theorem c277489 (m : Model) : ¬ m.v 194 ≤ m.v 104 → False := by
  intro n895
  have n896 : ¬ m.v 104 ≤ m.v 194 := (fun tmp => c277295 m tmp)
  exact neg_total n896 n895

theorem c277491 (m : Model) : ¬ m.v 113 ≤ m.v 112 → False := by
  intro n1100
  have n1101 : ¬ m.v 112 ≤ m.v 113 := (fun tmp => c277323 m tmp)
  exact neg_total n1101 n1100

theorem c277492 (m : Model) : ¬ m.v 122 ≤ m.v 112 → False := by
  intro n1098
  have n1099 : ¬ m.v 112 ≤ m.v 122 := (fun tmp => c277322 m tmp)
  exact neg_total n1099 n1098

theorem c277493 (m : Model) : ¬ m.v 193 ≤ m.v 112 → False := by
  intro n879
  have n880 : ¬ m.v 112 ≤ m.v 193 := (fun tmp => c277286 m tmp)
  exact neg_total n880 n879

theorem c277494 (m : Model) : ¬ m.v 284 ≤ m.v 112 → False := by
  intro n1094
  have n1095 : ¬ m.v 112 ≤ m.v 284 := (fun tmp => c277320 m tmp)
  exact neg_total n1095 n1094

theorem c277495 (m : Model) : ¬ m.v 122 ≤ m.v 113 → False := by
  intro n1096
  have n1097 : ¬ m.v 113 ≤ m.v 122 := (fun tmp => c277321 m tmp)
  exact neg_total n1097 n1096

theorem c277496 (m : Model) : ¬ m.v 194 ≤ m.v 113 → False := by
  intro n893
  have n894 : ¬ m.v 113 ≤ m.v 194 := (fun tmp => c277294 m tmp)
  exact neg_total n894 n893

theorem c277497 (m : Model) : ¬ m.v 284 ≤ m.v 113 → False := by
  intro n1092
  have n1093 : ¬ m.v 113 ≤ m.v 284 := (fun tmp => c277319 m tmp)
  exact neg_total n1093 n1092

theorem c277498 (m : Model) : ¬ m.v 203 ≤ m.v 122 → False := by
  intro n949
  have n950 : ¬ m.v 122 ≤ m.v 203 := (fun tmp => c277310 m tmp)
  exact neg_total n950 n949

theorem c277499 (m : Model) : ¬ m.v 284 ≤ m.v 122 → False := by
  intro n1090
  have n1091 : ¬ m.v 122 ≤ m.v 284 := (fun tmp => c277318 m tmp)
  exact neg_total n1091 n1090

theorem c277500 (m : Model) : ¬ m.v 284 ≤ m.v 286 → False := by
  intro n1704
  have n1703 : ¬ m.v 286 ≤ m.v 284 := (fun tmp => c277096 m tmp)
  exact neg_total n1704 n1703

theorem c277501 (m : Model) : ¬ m.v 284 ≤ m.v 287 → False := by
  intro n1718
  have n1717 : ¬ m.v 287 ≤ m.v 284 := (fun tmp => c277114 m tmp)
  exact neg_total n1718 n1717

theorem c277502 (m : Model) : ¬ m.v 284 ≤ m.v 295 → False := by
  intro n1702
  have n1701 : ¬ m.v 295 ≤ m.v 284 := (fun tmp => c277095 m tmp)
  exact neg_total n1702 n1701

theorem c277503 (m : Model) : ¬ m.v 284 ≤ m.v 296 → False := by
  intro n1716
  have n1715 : ¬ m.v 296 ≤ m.v 284 := (fun tmp => c277113 m tmp)
  exact neg_total n1716 n1715

theorem c277504 (m : Model) : ¬ m.v 284 ≤ m.v 376 → False := by
  intro n1698
  have n1697 : ¬ m.v 376 ≤ m.v 284 := (fun tmp => c277093 m tmp)
  exact neg_total n1698 n1697

theorem c277505 (m : Model) : ¬ m.v 284 ≤ m.v 377 → False := by
  intro n1712
  have n1711 : ¬ m.v 377 ≤ m.v 284 := (fun tmp => c277111 m tmp)
  exact neg_total n1712 n1711

theorem c277506 (m : Model) : ¬ m.v 285 ≤ m.v 286 → False := by
  intro n1732
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_total n1732 n1731

theorem c277507 (m : Model) : ¬ m.v 285 ≤ m.v 287 → False := by
  intro n1746
  have n1745 : ¬ m.v 287 ≤ m.v 285 := (fun tmp => c277133 m tmp)
  exact neg_total n1746 n1745

theorem c277512 (m : Model) : ¬ m.v 286 ≤ m.v 287 → False := by
  intro n1760
  have n1759 : ¬ m.v 287 ≤ m.v 286 := (fun tmp => c277159 m tmp)
  exact neg_total n1760 n1759

theorem c277513 (m : Model) : ¬ m.v 286 ≤ m.v 295 → False := by
  intro n1700
  have n1699 : ¬ m.v 295 ≤ m.v 286 := (fun tmp => c277094 m tmp)
  exact neg_total n1700 n1699

theorem c277514 (m : Model) : ¬ m.v 286 ≤ m.v 304 → False := by
  intro n1728
  have n1727 : ¬ m.v 304 ≤ m.v 286 := (fun tmp => c277104 m tmp)
  exact neg_total n1728 n1727

theorem c277515 (m : Model) : ¬ m.v 286 ≤ m.v 314 → False := by
  intro n1758
  have n1757 : ¬ m.v 314 ≤ m.v 286 := (fun tmp => c277158 m tmp)
  exact neg_total n1758 n1757

theorem c277516 (m : Model) : ¬ m.v 286 ≤ m.v 376 → False := by
  intro n1696
  have n1695 : ¬ m.v 376 ≤ m.v 286 := (fun tmp => c277092 m tmp)
  exact neg_total n1696 n1695

theorem c277517 (m : Model) : ¬ m.v 286 ≤ m.v 385 → False := by
  intro n1724
  have n1723 : ¬ m.v 385 ≤ m.v 286 := (fun tmp => c277102 m tmp)
  exact neg_total n1724 n1723

theorem c277518 (m : Model) : ¬ m.v 286 ≤ m.v 395 → False := by
  intro n1754
  have n1753 : ¬ m.v 395 ≤ m.v 286 := (fun tmp => c277156 m tmp)
  exact neg_total n1754 n1753

theorem c277519 (m : Model) : ¬ m.v 287 ≤ m.v 296 → False := by
  intro n1714
  have n1713 : ¬ m.v 296 ≤ m.v 287 := (fun tmp => c277112 m tmp)
  exact neg_total n1714 n1713

theorem c277520 (m : Model) : ¬ m.v 287 ≤ m.v 305 → False := by
  intro n1742
  have n1741 : ¬ m.v 305 ≤ m.v 287 := (fun tmp => c277131 m tmp)
  exact neg_total n1742 n1741

theorem c277522 (m : Model) : ¬ m.v 287 ≤ m.v 377 → False := by
  intro n1710
  have n1709 : ¬ m.v 377 ≤ m.v 287 := (fun tmp => c277110 m tmp)
  exact neg_total n1710 n1709

theorem c277523 (m : Model) : ¬ m.v 287 ≤ m.v 386 → False := by
  intro n1738
  have n1737 : ¬ m.v 386 ≤ m.v 287 := (fun tmp => c277129 m tmp)
  exact neg_total n1738 n1737

theorem c277525 (m : Model) : ¬ m.v 294 ≤ m.v 295 → False := by
  intro n1775
  have n1774 : ¬ m.v 295 ≤ m.v 294 := (fun tmp => c277124 m tmp)
  exact neg_total n1775 n1774

theorem c277526 (m : Model) : ¬ m.v 294 ≤ m.v 296 → False := by
  intro n1790
  have n1789 : ¬ m.v 296 ≤ m.v 294 := (fun tmp => c277151 m tmp)
  exact neg_total n1790 n1789

theorem c277527 (m : Model) : ¬ m.v 294 ≤ m.v 304 → False := by
  intro n1773
  have n1772 : ¬ m.v 304 ≤ m.v 294 := (fun tmp => c277123 m tmp)
  exact neg_total n1773 n1772

theorem c277528 (m : Model) : ¬ m.v 294 ≤ m.v 305 → False := by
  intro n1788
  have n1787 : ¬ m.v 305 ≤ m.v 294 := (fun tmp => c277150 m tmp)
  exact neg_total n1788 n1787

theorem c277529 (m : Model) : ¬ m.v 294 ≤ m.v 466 → False := by
  intro n1769
  have n1768 : ¬ m.v 466 ≤ m.v 294 := (fun tmp => c277121 m tmp)
  exact neg_total n1769 n1768

theorem c277530 (m : Model) : ¬ m.v 294 ≤ m.v 467 → False := by
  intro n1784
  have n1783 : ¬ m.v 467 ≤ m.v 294 := (fun tmp => c277148 m tmp)
  exact neg_total n1784 n1783

theorem c277531 (m : Model) : ¬ m.v 295 ≤ m.v 296 → False := by
  intro n1805
  have n1804 : ¬ m.v 296 ≤ m.v 295 := (fun tmp => c277177 m tmp)
  exact neg_total n1805 n1804

theorem c277532 (m : Model) : ¬ m.v 295 ≤ m.v 304 → False := by
  intro n1771
  have n1770 : ¬ m.v 304 ≤ m.v 295 := (fun tmp => c277122 m tmp)
  exact neg_total n1771 n1770

theorem c277533 (m : Model) : ¬ m.v 295 ≤ m.v 314 → False := by
  intro n1803
  have n1802 : ¬ m.v 314 ≤ m.v 295 := (fun tmp => c277176 m tmp)
  exact neg_total n1803 n1802

theorem c277534 (m : Model) : ¬ m.v 295 ≤ m.v 376 → False := by
  intro n1694
  have n1693 : ¬ m.v 376 ≤ m.v 295 := (fun tmp => c277091 m tmp)
  exact neg_total n1694 n1693

theorem c277535 (m : Model) : ¬ m.v 295 ≤ m.v 466 → False := by
  intro n1767
  have n1766 : ¬ m.v 466 ≤ m.v 295 := (fun tmp => c277120 m tmp)
  exact neg_total n1767 n1766

theorem c277536 (m : Model) : ¬ m.v 295 ≤ m.v 476 → False := by
  intro n1799
  have n1798 : ¬ m.v 476 ≤ m.v 295 := (fun tmp => c277174 m tmp)
  exact neg_total n1799 n1798

theorem c277537 (m : Model) : ¬ m.v 296 ≤ m.v 305 → False := by
  intro n1786
  have n1785 : ¬ m.v 305 ≤ m.v 296 := (fun tmp => c277149 m tmp)
  exact neg_total n1786 n1785

theorem c277538 (m : Model) : ¬ m.v 296 ≤ m.v 314 → False := by
  intro n1801
  have n1800 : ¬ m.v 314 ≤ m.v 296 := (fun tmp => c277175 m tmp)
  exact neg_total n1801 n1800

theorem c277539 (m : Model) : ¬ m.v 296 ≤ m.v 377 → False := by
  intro n1708
  have n1707 : ¬ m.v 377 ≤ m.v 296 := (fun tmp => c277109 m tmp)
  exact neg_total n1708 n1707

theorem c277540 (m : Model) : ¬ m.v 296 ≤ m.v 467 → False := by
  intro n1782
  have n1781 : ¬ m.v 467 ≤ m.v 296 := (fun tmp => c277147 m tmp)
  exact neg_total n1782 n1781

theorem c277542 (m : Model) : ¬ m.v 304 ≤ m.v 305 → False := by
  intro n1820
  have n1819 : ¬ m.v 305 ≤ m.v 304 := (fun tmp => c277194 m tmp)
  exact neg_total n1820 n1819

theorem c277544 (m : Model) : ¬ m.v 304 ≤ m.v 385 → False := by
  intro n1722
  have n1721 : ¬ m.v 385 ≤ m.v 304 := (fun tmp => c277101 m tmp)
  exact neg_total n1722 n1721

theorem c277547 (m : Model) : ¬ m.v 305 ≤ m.v 314 → False := by
  intro n1816
  have n1815 : ¬ m.v 314 ≤ m.v 305 := (fun tmp => c277192 m tmp)
  exact neg_total n1816 n1815

theorem c277548 (m : Model) : ¬ m.v 305 ≤ m.v 386 → False := by
  intro n1736
  have n1735 : ¬ m.v 386 ≤ m.v 305 := (fun tmp => c277128 m tmp)
  exact neg_total n1736 n1735

theorem c277549 (m : Model) : ¬ m.v 305 ≤ m.v 467 → False := by
  intro n1780
  have n1779 : ¬ m.v 467 ≤ m.v 305 := (fun tmp => c277146 m tmp)
  exact neg_total n1780 n1779

theorem c277551 (m : Model) : ¬ m.v 314 ≤ m.v 395 → False := by
  intro n1750
  have n1749 : ¬ m.v 395 ≤ m.v 314 := (fun tmp => c277154 m tmp)
  exact neg_total n1750 n1749

theorem c277554 (m : Model) : ¬ m.v 375 ≤ m.v 376 → False := by
  intro n1834
  have n1833 : ¬ m.v 376 ≤ m.v 375 := (fun tmp => c277142 m tmp)
  exact neg_total n1834 n1833

theorem c277555 (m : Model) : ¬ m.v 375 ≤ m.v 377 → False := by
  intro n1848
  have n1847 : ¬ m.v 377 ≤ m.v 375 := (fun tmp => c277168 m tmp)
  exact neg_total n1848 n1847

theorem c277556 (m : Model) : ¬ m.v 375 ≤ m.v 385 → False := by
  intro n1832
  have n1831 : ¬ m.v 385 ≤ m.v 375 := (fun tmp => c277141 m tmp)
  exact neg_total n1832 n1831

theorem c277557 (m : Model) : ¬ m.v 375 ≤ m.v 386 → False := by
  intro n1846
  have n1845 : ¬ m.v 386 ≤ m.v 375 := (fun tmp => c277167 m tmp)
  exact neg_total n1846 n1845

theorem c277558 (m : Model) : ¬ m.v 375 ≤ m.v 466 → False := by
  intro n1828
  have n1827 : ¬ m.v 466 ≤ m.v 375 := (fun tmp => c277139 m tmp)
  exact neg_total n1828 n1827

theorem c277559 (m : Model) : ¬ m.v 375 ≤ m.v 467 → False := by
  intro n1842
  have n1841 : ¬ m.v 467 ≤ m.v 375 := (fun tmp => c277165 m tmp)
  exact neg_total n1842 n1841

theorem c277560 (m : Model) : ¬ m.v 376 ≤ m.v 377 → False := by
  intro n1862
  have n1861 : ¬ m.v 377 ≤ m.v 376 := (fun tmp => c277186 m tmp)
  exact neg_total n1862 n1861

theorem c277561 (m : Model) : ¬ m.v 376 ≤ m.v 385 → False := by
  intro n1830
  have n1829 : ¬ m.v 385 ≤ m.v 376 := (fun tmp => c277140 m tmp)
  exact neg_total n1830 n1829

theorem c277562 (m : Model) : ¬ m.v 376 ≤ m.v 395 → False := by
  intro n1860
  have n1859 : ¬ m.v 395 ≤ m.v 376 := (fun tmp => c277185 m tmp)
  exact neg_total n1860 n1859

theorem c277563 (m : Model) : ¬ m.v 376 ≤ m.v 466 → False := by
  intro n1826
  have n1825 : ¬ m.v 466 ≤ m.v 376 := (fun tmp => c277138 m tmp)
  exact neg_total n1826 n1825

theorem c277564 (m : Model) : ¬ m.v 376 ≤ m.v 476 → False := by
  intro n1856
  have n1855 : ¬ m.v 476 ≤ m.v 376 := (fun tmp => c277183 m tmp)
  exact neg_total n1856 n1855

theorem c277565 (m : Model) : ¬ m.v 377 ≤ m.v 386 → False := by
  intro n1844
  have n1843 : ¬ m.v 386 ≤ m.v 377 := (fun tmp => c277166 m tmp)
  exact neg_total n1844 n1843

theorem c277566 (m : Model) : ¬ m.v 377 ≤ m.v 395 → False := by
  intro n1858
  have n1857 : ¬ m.v 395 ≤ m.v 377 := (fun tmp => c277184 m tmp)
  exact neg_total n1858 n1857

theorem c277567 (m : Model) : ¬ m.v 377 ≤ m.v 467 → False := by
  intro n1840
  have n1839 : ¬ m.v 467 ≤ m.v 377 := (fun tmp => c277164 m tmp)
  exact neg_total n1840 n1839

theorem c277569 (m : Model) : ¬ m.v 385 ≤ m.v 386 → False := by
  intro n1877
  have n1876 : ¬ m.v 386 ≤ m.v 385 := (fun tmp => c277203 m tmp)
  exact neg_total n1877 n1876

theorem c277571 (m : Model) : ¬ m.v 385 ≤ m.v 466 → False := by
  intro n1824
  have n1823 : ¬ m.v 466 ≤ m.v 385 := (fun tmp => c277137 m tmp)
  exact neg_total n1824 n1823

theorem c277573 (m : Model) : ¬ m.v 386 ≤ m.v 395 → False := by
  intro n1873
  have n1872 : ¬ m.v 395 ≤ m.v 386 := (fun tmp => c277201 m tmp)
  exact neg_total n1873 n1872

theorem c277574 (m : Model) : ¬ m.v 386 ≤ m.v 467 → False := by
  intro n1838
  have n1837 : ¬ m.v 467 ≤ m.v 386 := (fun tmp => c277163 m tmp)
  exact neg_total n1838 n1837

theorem c277575 (m : Model) : ¬ m.v 386 ≤ m.v 557 → False := by
  intro n1869
  have n1868 : ¬ m.v 557 ≤ m.v 386 := (fun tmp => c277199 m tmp)
  exact neg_total n1869 n1868

theorem c277576 (m : Model) : ¬ m.v 395 ≤ m.v 476 → False := by
  intro n1852
  have n1851 : ¬ m.v 476 ≤ m.v 395 := (fun tmp => c277181 m tmp)
  exact neg_total n1852 n1851

theorem c277577 (m : Model) : ¬ m.v 395 ≤ m.v 557 → False := by
  intro n1867
  have n1866 : ¬ m.v 557 ≤ m.v 395 := (fun tmp => c277198 m tmp)
  exact neg_total n1867 n1866

theorem c277578 (m : Model) : ¬ m.v 466 ≤ m.v 467 → False := by
  intro n1891
  have n1890 : ¬ m.v 467 ≤ m.v 466 := (fun tmp => c277211 m tmp)
  exact neg_total n1891 n1890

theorem c277581 (m : Model) : ¬ m.v 467 ≤ m.v 476 → False := by
  intro n1887
  have n1886 : ¬ m.v 476 ≤ m.v 467 := (fun tmp => c277209 m tmp)
  exact neg_total n1887 n1886

theorem c277582 (m : Model) : ¬ m.v 467 ≤ m.v 557 → False := by
  intro n1883
  have n1882 : ¬ m.v 557 ≤ m.v 467 := (fun tmp => c277207 m tmp)
  exact neg_total n1883 n1882

theorem c277638 (m : Model) : m.v 11 ≤ m.v 31 → False := by
  intro p4469
  have p108 : m.v 31 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277428 m tmp)
  have n17 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c277219 m tmp)
  exact neg_trans p4469 p108 n17

theorem c277639 (m : Model) : m.v 11 = m.v 31 → False := by
  intro p4468
  have n4469 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c277638 m tmp)
  exact neg_eq_left p4468 n4469

theorem c277640 (m : Model) : ¬ m.v 31 ≤ m.v 11 → False := by
  intro n4470
  have n4469 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c277638 m tmp)
  exact neg_total n4469 n4470

theorem c277641 (m : Model) : m.v 11 ≤ m.v 32 → False := by
  intro p4515
  have p124 : m.v 32 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277429 m tmp)
  have n17 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c277219 m tmp)
  exact neg_trans p4515 p124 n17

theorem c277642 (m : Model) : m.v 11 = m.v 32 → False := by
  intro p4514
  have n4515 : ¬ m.v 11 ≤ m.v 32 := (fun tmp => c277641 m tmp)
  exact neg_eq_left p4514 n4515

theorem c277672 (m : Model) : m.v 11 ≤ m.v 41 → False := by
  intro p4699
  have p187 : m.v 41 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277436 m tmp)
  have n33 : ¬ m.v 11 ≤ m.v 13 := (fun tmp => c277227 m tmp)
  exact neg_trans p4699 p187 n33

theorem c277673 (m : Model) : m.v 11 = m.v 41 → False := by
  intro p4698
  have n4699 : ¬ m.v 11 ≤ m.v 41 := (fun tmp => c277672 m tmp)
  exact neg_eq_left p4698 n4699

theorem c277789 (m : Model) : m.v 11 ≤ m.v 112 → False := by
  intro p2859
  have p104 : m.v 112 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277431 m tmp)
  have n17 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c277219 m tmp)
  exact neg_trans p2859 p104 n17

theorem c277790 (m : Model) : m.v 11 = m.v 112 → False := by
  intro p2858
  have n2859 : ¬ m.v 11 ≤ m.v 112 := (fun tmp => c277789 m tmp)
  exact neg_eq_left p2858 n2859

theorem c277791 (m : Model) : ¬ m.v 112 ≤ m.v 11 → False := by
  intro n2860
  have n2859 : ¬ m.v 11 ≤ m.v 112 := (fun tmp => c277789 m tmp)
  exact neg_total n2859 n2860

theorem c277792 (m : Model) : m.v 11 ≤ m.v 113 → False := by
  intro p2905
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  have n17 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c277219 m tmp)
  exact neg_trans p2905 p120 n17

theorem c277793 (m : Model) : m.v 11 = m.v 113 → False := by
  intro p2904
  have n2905 : ¬ m.v 11 ≤ m.v 113 := (fun tmp => c277792 m tmp)
  exact neg_eq_left p2904 n2905

theorem c277794 (m : Model) : ¬ m.v 113 ≤ m.v 11 → False := by
  intro n2906
  have n2905 : ¬ m.v 11 ≤ m.v 113 := (fun tmp => c277792 m tmp)
  exact neg_total n2905 n2906

theorem c277829 (m : Model) : m.v 11 ≤ m.v 122 → False := by
  intro p3089
  have p183 : m.v 122 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277439 m tmp)
  have n33 : ¬ m.v 11 ≤ m.v 13 := (fun tmp => c277227 m tmp)
  exact neg_trans p3089 p183 n33

theorem c277830 (m : Model) : m.v 11 = m.v 122 → False := by
  intro p3088
  have n3089 : ¬ m.v 11 ≤ m.v 122 := (fun tmp => c277829 m tmp)
  exact neg_eq_left p3088 n3089

theorem c277933 (m : Model) : m.v 11 ≤ m.v 193 → False := by
  intro p2169
  have p339 : m.v 193 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277451 m tmp)
  have n15 : ¬ m.v 11 ≤ m.v 21 := (fun tmp => c277218 m tmp)
  exact neg_trans p2169 p339 n15

theorem c277934 (m : Model) : m.v 11 = m.v 193 → False := by
  intro p2168
  have n2169 : ¬ m.v 11 ≤ m.v 193 := (fun tmp => c277933 m tmp)
  exact neg_eq_left p2168 n2169

theorem c277935 (m : Model) : ¬ m.v 193 ≤ m.v 11 → False := by
  intro n2170
  have n2169 : ¬ m.v 11 ≤ m.v 193 := (fun tmp => c277933 m tmp)
  exact neg_total n2169 n2170

theorem c277938 (m : Model) : m.v 11 ≤ m.v 194 → False := by
  intro p2215
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  have n15 : ¬ m.v 11 ≤ m.v 21 := (fun tmp => c277218 m tmp)
  exact neg_trans p2215 p354 n15

theorem c277939 (m : Model) : m.v 11 = m.v 194 → False := by
  intro p2214
  have n2215 : ¬ m.v 11 ≤ m.v 194 := (fun tmp => c277938 m tmp)
  exact neg_eq_left p2214 n2215

theorem c277940 (m : Model) : ¬ m.v 194 ≤ m.v 11 → False := by
  intro n2216
  have n2215 : ¬ m.v 11 ≤ m.v 194 := (fun tmp => c277938 m tmp)
  exact neg_total n2215 n2216

theorem c277983 (m : Model) : m.v 11 ≤ m.v 203 → False := by
  intro p2399
  have p415 : m.v 203 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277458 m tmp)
  have n31 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => c277226 m tmp)
  exact neg_trans p2399 p415 n31

theorem c277984 (m : Model) : m.v 11 = m.v 203 → False := by
  intro p2398
  have n2399 : ¬ m.v 11 ≤ m.v 203 := (fun tmp => c277983 m tmp)
  exact neg_eq_left p2398 n2399

theorem c278157 (m : Model) : m.v 12 ≤ m.v 22 → False := by
  intro p4484
  have p28 : m.v 22 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277434 m tmp)
  have n111 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c277243 m tmp)
  exact neg_trans p4484 p28 n111

theorem c278158 (m : Model) : m.v 12 = m.v 22 → False := by
  intro p4483
  have n4484 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c278157 m tmp)
  exact neg_eq_left p4483 n4484

theorem c278159 (m : Model) : ¬ m.v 22 ≤ m.v 12 → False := by
  intro n4485
  have n4484 : ¬ m.v 12 ≤ m.v 22 := (fun tmp => c278157 m tmp)
  exact neg_total n4484 n4485

theorem c278161 (m : Model) : m.v 12 ≤ m.v 23 → False := by
  intro p4530
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  have n127 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c277251 m tmp)
  exact neg_trans p4530 p44 n127

theorem c278162 (m : Model) : m.v 12 = m.v 23 → False := by
  intro p4529
  have n4530 : ¬ m.v 12 ≤ m.v 23 := (fun tmp => c278161 m tmp)
  exact neg_eq_left p4529 n4530

theorem c278163 (m : Model) : ¬ m.v 23 ≤ m.v 12 → False := by
  intro n4531
  have n4530 : ¬ m.v 12 ≤ m.v 23 := (fun tmp => c278161 m tmp)
  exact neg_total n4530 n4531

theorem c278218 (m : Model) : m.v 12 ≤ m.v 41 → False := by
  intro p5159
  have p187 : m.v 41 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277436 m tmp)
  have n111 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c277243 m tmp)
  exact neg_trans p5159 p187 n111

theorem c278219 (m : Model) : m.v 12 = m.v 41 → False := by
  intro p5158
  have n5159 : ¬ m.v 12 ≤ m.v 41 := (fun tmp => c278218 m tmp)
  exact neg_eq_left p5158 n5159

theorem c278299 (m : Model) : m.v 12 ≤ m.v 103 → False := by
  intro p2874
  have p24 : m.v 103 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277437 m tmp)
  have n111 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c277243 m tmp)
  exact neg_trans p2874 p24 n111

theorem c278300 (m : Model) : m.v 12 = m.v 103 → False := by
  intro p2873
  have n2874 : ¬ m.v 12 ≤ m.v 103 := (fun tmp => c278299 m tmp)
  exact neg_eq_left p2873 n2874

theorem c278301 (m : Model) : ¬ m.v 103 ≤ m.v 12 → False := by
  intro n2875
  have n2874 : ¬ m.v 12 ≤ m.v 103 := (fun tmp => c278299 m tmp)
  exact neg_total n2874 n2875

theorem c278303 (m : Model) : m.v 12 ≤ m.v 104 → False := by
  intro p2920
  have p40 : m.v 104 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277443 m tmp)
  have n127 : ¬ m.v 12 ≤ m.v 14 := (fun tmp => c277251 m tmp)
  exact neg_trans p2920 p40 n127

theorem c278304 (m : Model) : m.v 12 = m.v 104 → False := by
  intro p2919
  have n2920 : ¬ m.v 12 ≤ m.v 104 := (fun tmp => c278303 m tmp)
  exact neg_eq_left p2919 n2920

theorem c278305 (m : Model) : ¬ m.v 104 ≤ m.v 12 → False := by
  intro n2921
  have n2920 : ¬ m.v 12 ≤ m.v 104 := (fun tmp => c278303 m tmp)
  exact neg_total n2920 n2921

theorem c278365 (m : Model) : m.v 12 ≤ m.v 116 → m.v 116 ≤ m.v 113 → False := by
  intro p169 p1190
  have n121 : ¬ m.v 12 ≤ m.v 113 := (fun tmp => c277248 m tmp)
  exact neg_trans p169 p1190 n121

theorem c278366 (m : Model) : m.v 12 ≤ m.v 122 → False := by
  intro p3549
  have p183 : m.v 122 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277439 m tmp)
  have n111 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c277243 m tmp)
  exact neg_trans p3549 p183 n111

theorem c278367 (m : Model) : m.v 12 = m.v 122 → False := by
  intro p3548
  have n3549 : ¬ m.v 12 ≤ m.v 122 := (fun tmp => c278366 m tmp)
  exact neg_eq_left p3548 n3549

theorem c278460 (m : Model) : m.v 12 ≤ m.v 193 → False := by
  intro p1939
  have p339 : m.v 193 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277451 m tmp)
  have n13 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c277217 m tmp)
  exact neg_trans p1939 p339 n13

theorem c278461 (m : Model) : m.v 12 = m.v 193 → False := by
  intro p1938
  have n1939 : ¬ m.v 12 ≤ m.v 193 := (fun tmp => c278460 m tmp)
  exact neg_eq_left p1938 n1939

theorem c278462 (m : Model) : ¬ m.v 193 ≤ m.v 12 → False := by
  intro n1940
  have n1939 : ¬ m.v 12 ≤ m.v 193 := (fun tmp => c278460 m tmp)
  exact neg_total n1939 n1940

theorem c278464 (m : Model) : m.v 12 ≤ m.v 194 → False := by
  intro p1985
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  have n13 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c277217 m tmp)
  exact neg_trans p1985 p354 n13

theorem c278465 (m : Model) : m.v 12 = m.v 194 → False := by
  intro p1984
  have n1985 : ¬ m.v 12 ≤ m.v 194 := (fun tmp => c278464 m tmp)
  exact neg_eq_left p1984 n1985

theorem c278466 (m : Model) : ¬ m.v 194 ≤ m.v 12 → False := by
  intro n1986
  have n1985 : ¬ m.v 12 ≤ m.v 194 := (fun tmp => c278464 m tmp)
  exact neg_total n1985 n1986

theorem c278508 (m : Model) : m.v 12 ≤ m.v 284 → False := by
  intro p2401
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  have n109 : ¬ m.v 12 ≤ m.v 31 := (fun tmp => c277242 m tmp)
  exact neg_trans p2401 p574 n109

theorem c278509 (m : Model) : m.v 12 = m.v 284 → False := by
  intro p2409
  have n2401 : ¬ m.v 12 ≤ m.v 284 := (fun tmp => c278508 m tmp)
  exact neg_eq_left p2409 n2401

theorem c278734 (m : Model) : m.v 13 ≤ m.v 21 → m.v 21 ≤ m.v 14 → False := by
  intro p4499 p4546
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_trans p4499 p4546 n190

theorem c278738 (m : Model) : m.v 13 ≤ m.v 23 → False := by
  intro p4714
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_trans p4714 p44 n190

theorem c278739 (m : Model) : m.v 13 = m.v 23 → False := by
  intro p4713
  have n4714 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c278738 m tmp)
  exact neg_eq_left p4713 n4714

theorem c278740 (m : Model) : ¬ m.v 23 ≤ m.v 13 → False := by
  intro n4715
  have n4714 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c278738 m tmp)
  exact neg_total n4714 n4715

theorem c278759 (m : Model) : m.v 13 ≤ m.v 32 → False := by
  intro p5174
  have p122 : m.v 32 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277441 m tmp)
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_trans p5174 p122 n190

theorem c278760 (m : Model) : m.v 13 = m.v 32 → False := by
  intro p5173
  have n5174 : ¬ m.v 13 ≤ m.v 32 := (fun tmp => c278759 m tmp)
  exact neg_eq_left p5173 n5174

theorem c278849 (m : Model) : m.v 13 ≤ m.v 102 → m.v 102 ≤ m.v 14 → False := by
  intro p2889 p2936
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_trans p2889 p2936 n190

theorem c278852 (m : Model) : m.v 13 ≤ m.v 102 → m.v 102 ≤ m.v 23 → False := by
  intro p2889 p2246
  have n4714 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c278738 m tmp)
  exact neg_trans p2889 p2246 n4714

theorem c278856 (m : Model) : m.v 13 ≤ m.v 104 → False := by
  intro p3104
  have p40 : m.v 104 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277443 m tmp)
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_trans p3104 p40 n190

theorem c278857 (m : Model) : m.v 13 = m.v 104 → False := by
  intro p3103
  have n3104 : ¬ m.v 13 ≤ m.v 104 := (fun tmp => c278856 m tmp)
  exact neg_eq_left p3103 n3104

theorem c278858 (m : Model) : ¬ m.v 104 ≤ m.v 13 → False := by
  intro n3105
  have n3104 : ¬ m.v 13 ≤ m.v 104 := (fun tmp => c278856 m tmp)
  exact neg_total n3104 n3105

theorem c278864 (m : Model) : m.v 13 ≤ m.v 105 → m.v 105 ≤ m.v 112 → False := by
  intro p3150 p6158
  have n103 : ¬ m.v 13 ≤ m.v 112 := (fun tmp => c277239 m tmp)
  exact neg_trans p3150 p6158 n103

theorem c278880 (m : Model) : m.v 13 ≤ m.v 113 → False := by
  intro p3564
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  have n190 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c277268 m tmp)
  exact neg_trans p3564 p118 n190

theorem c278881 (m : Model) : m.v 13 = m.v 113 → False := by
  intro p3563
  have n3564 : ¬ m.v 13 ≤ m.v 113 := (fun tmp => c278880 m tmp)
  exact neg_eq_left p3563 n3564

theorem c278882 (m : Model) : ¬ m.v 113 ≤ m.v 13 → False := by
  intro n3565
  have n3564 : ¬ m.v 13 ≤ m.v 113 := (fun tmp => c278880 m tmp)
  exact neg_total n3564 n3565

theorem c278980 (m : Model) : m.v 13 ≤ m.v 193 → False := by
  intro p1893
  have p337 : m.v 193 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277457 m tmp)
  have n29 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c277225 m tmp)
  exact neg_trans p1893 p337 n29

theorem c278981 (m : Model) : m.v 13 = m.v 193 → False := by
  intro p1892
  have n1893 : ¬ m.v 13 ≤ m.v 193 := (fun tmp => c278980 m tmp)
  exact neg_eq_left p1892 n1893

theorem c278982 (m : Model) : ¬ m.v 193 ≤ m.v 13 → False := by
  intro n1894
  have n1893 : ¬ m.v 13 ≤ m.v 193 := (fun tmp => c278980 m tmp)
  exact neg_total n1893 n1894

theorem c278984 (m : Model) : m.v 13 ≤ m.v 203 → False := by
  intro p1987
  have p415 : m.v 203 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277458 m tmp)
  have n29 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c277225 m tmp)
  exact neg_trans p1987 p415 n29

theorem c278985 (m : Model) : m.v 13 = m.v 203 → False := by
  intro p1995
  have n1987 : ¬ m.v 13 ≤ m.v 203 := (fun tmp => c278984 m tmp)
  exact neg_eq_left p1995 n1987

theorem c279020 (m : Model) : m.v 13 ≤ m.v 284 → False := by
  intro p2217
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  have n107 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c277241 m tmp)
  exact neg_trans p2217 p574 n107

theorem c279021 (m : Model) : m.v 13 = m.v 284 → False := by
  intro p2225
  have n2217 : ¬ m.v 13 ≤ m.v 284 := (fun tmp => c279020 m tmp)
  exact neg_eq_left p2225 n2217

theorem c279235 (m : Model) : m.v 13 ≤ m.v 102 → ¬ m.v 14 ≤ m.v 102 → False := by
  intro p2889 n2935
  have p189 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277433 m tmp)
  exact neg_trans p189 p2889 n2935

theorem c279292 (m : Model) : m.v 14 ≤ m.v 31 → ¬ m.v 14 ≤ m.v 22 → False := by
  intro p5189 n4729
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p5189 p341 n4729

theorem c279347 (m : Model) : m.v 14 ≤ m.v 102 → ¬ m.v 14 ≤ m.v 21 → False := by
  intro p2935 n4545
  have p6 : m.v 102 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277450 m tmp)
  exact neg_trans p2935 p6 n4545

theorem c279348 (m : Model) : m.v 14 ≤ m.v 102 → m.v 102 ≤ m.v 23 → False := by
  intro p2935 p2246
  have n45 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c277234 m tmp)
  exact neg_trans p2935 p2246 n45

theorem c279349 (m : Model) : m.v 14 ≤ m.v 102 → m.v 102 ≤ m.v 32 → False := by
  intro p2935 p2016
  have n123 : ¬ m.v 14 ≤ m.v 32 := (fun tmp => c277249 m tmp)
  exact neg_trans p2935 p2016 n123

theorem c279351 (m : Model) : m.v 14 ≤ m.v 103 → ¬ m.v 14 ≤ m.v 22 → False := by
  intro p3119 n4729
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  exact neg_trans p3119 p22 n4729

theorem c279352 (m : Model) : m.v 14 ≤ m.v 103 → m.v 103 ≤ m.v 23 → False := by
  intro p3119 p2430
  have n45 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c277234 m tmp)
  exact neg_trans p3119 p2430 n45

theorem c279354 (m : Model) : m.v 14 ≤ m.v 103 → ¬ m.v 14 ≤ m.v 102 → False := by
  intro p3119 n2935
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p3119 p889 n2935

theorem c279371 (m : Model) : m.v 14 ≤ m.v 112 → ¬ m.v 14 ≤ m.v 102 → False := by
  intro p3579 n2935
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p3579 p887 n2935

theorem c279372 (m : Model) : m.v 14 ≤ m.v 112 → ¬ m.v 14 ≤ m.v 103 → False := by
  intro p3579 n3119
  have p885 : m.v 112 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277483 m tmp)
  exact neg_trans p3579 p885 n3119

theorem c279426 (m : Model) : m.v 14 ≤ m.v 194 → False := by
  intro p1895
  have p352 : m.v 194 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277462 m tmp)
  have n45 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c277234 m tmp)
  exact neg_trans p1895 p352 n45

theorem c279427 (m : Model) : m.v 14 = m.v 194 → False := by
  intro p1903
  have n1895 : ¬ m.v 14 ≤ m.v 194 := (fun tmp => c279426 m tmp)
  exact neg_eq_left p1903 n1895

theorem c279428 (m : Model) : ¬ m.v 194 ≤ m.v 14 → False := by
  intro n1896
  have n1895 : ¬ m.v 14 ≤ m.v 194 := (fun tmp => c279426 m tmp)
  exact neg_total n1895 n1896

theorem c279430 (m : Model) : m.v 14 ≤ m.v 203 → False := by
  intro p1941
  have p413 : m.v 203 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277463 m tmp)
  have n45 : ¬ m.v 14 ≤ m.v 23 := (fun tmp => c277234 m tmp)
  exact neg_trans p1941 p413 n45

theorem c279431 (m : Model) : m.v 14 = m.v 203 → False := by
  intro p1949
  have n1941 : ¬ m.v 14 ≤ m.v 203 := (fun tmp => c279430 m tmp)
  exact neg_eq_left p1949 n1941

theorem c279459 (m : Model) : m.v 14 ≤ m.v 284 → False := by
  intro p2171
  have p572 : m.v 284 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277472 m tmp)
  have n123 : ¬ m.v 14 ≤ m.v 32 := (fun tmp => c277249 m tmp)
  exact neg_trans p2171 p572 n123

theorem c279460 (m : Model) : m.v 14 = m.v 284 → False := by
  intro p2179
  have n2171 : ¬ m.v 14 ≤ m.v 284 := (fun tmp => c279459 m tmp)
  exact neg_eq_left p2179 n2171

theorem c279562 (m : Model) : m.v 15 ≤ m.v 12 → ¬ m.v 15 ≤ m.v 11 → False := by
  intro p142 n64
  have p16 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277416 m tmp)
  exact neg_trans p142 p16 n64

theorem c279602 (m : Model) : m.v 15 ≤ m.v 102 → ¬ m.v 15 ≤ m.v 21 → False := by
  intro p2981 n4591
  have p6 : m.v 102 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277450 m tmp)
  exact neg_trans p2981 p6 n4591

theorem c279607 (m : Model) : m.v 15 ≤ m.v 103 → ¬ m.v 15 ≤ m.v 102 → False := by
  intro p3165 n2981
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p3165 p889 n2981

theorem c279613 (m : Model) : m.v 15 ≤ m.v 104 → ¬ m.v 15 ≤ m.v 102 → False := by
  intro p3303 n2981
  have p903 : m.v 104 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277477 m tmp)
  exact neg_trans p3303 p903 n2981

theorem c279619 (m : Model) : m.v 15 ≤ m.v 112 → ¬ m.v 15 ≤ m.v 102 → False := by
  intro p3625 n2981
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p3625 p887 n2981

theorem c279620 (m : Model) : m.v 15 ≤ m.v 112 → ¬ m.v 15 ≤ m.v 103 → False := by
  intro p3625 n3165
  have p885 : m.v 112 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277483 m tmp)
  exact neg_trans p3625 p885 n3165

theorem c279626 (m : Model) : m.v 15 ≤ m.v 113 → ¬ m.v 15 ≤ m.v 102 → False := by
  intro p3763 n2981
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p3763 p901 n2981

theorem c279627 (m : Model) : m.v 15 ≤ m.v 113 → ¬ m.v 15 ≤ m.v 104 → False := by
  intro p3763 n3303
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p3763 p899 n3303

theorem c279880 (m : Model) : m.v 11 ≤ m.v 24 → ¬ m.v 21 ≤ m.v 24 → False := by
  intro p63 n376
  have p14 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277419 m tmp)
  exact neg_trans p14 p63 n376

theorem c279916 (m : Model) : m.v 12 ≤ m.v 24 → ¬ m.v 21 ≤ m.v 24 → False := by
  intro p4576 n376
  have p12 : m.v 21 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277427 m tmp)
  exact neg_trans p12 p4576 n376

theorem c279937 (m : Model) : m.v 12 ≤ m.v 195 → ¬ m.v 21 ≤ m.v 195 → False := by
  intro p2031 n370
  have p12 : m.v 21 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277427 m tmp)
  exact neg_trans p12 p2031 n370

theorem c279951 (m : Model) : m.v 21 ≤ m.v 14 → m.v 14 ≤ m.v 22 → False := by
  intro p4546 p4729
  have n346 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c277259 m tmp)
  exact neg_trans p4546 p4729 n346

theorem c279953 (m : Model) : m.v 21 ≤ m.v 14 → m.v 14 ≤ m.v 102 → False := by
  intro p4546 p2935
  have n7 : ¬ m.v 21 ≤ m.v 102 := (fun tmp => c277214 m tmp)
  exact neg_trans p4546 p2935 n7

theorem c279954 (m : Model) : m.v 21 ≤ m.v 15 → m.v 15 ≤ m.v 22 → False := by
  intro p4592 p4775
  have n346 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c277259 m tmp)
  exact neg_trans p4592 p4775 n346

theorem c279956 (m : Model) : m.v 21 ≤ m.v 15 → m.v 15 ≤ m.v 31 → False := by
  intro p4592 p5235
  have n344 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => c277258 m tmp)
  exact neg_trans p4592 p5235 n344

theorem c279996 (m : Model) : m.v 21 ≤ m.v 33 → m.v 33 ≤ m.v 194 → False := by
  intro p374 p3306
  have n355 : ¬ m.v 21 ≤ m.v 194 := (fun tmp => c277272 m tmp)
  exact neg_trans p374 p3306 n355

theorem c280013 (m : Model) : m.v 21 ≤ m.v 41 → False := by
  intro p6079
  have p419 : m.v 41 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277455 m tmp)
  have n346 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c277259 m tmp)
  exact neg_trans p6079 p419 n346

theorem c280014 (m : Model) : m.v 21 = m.v 41 → False := by
  intro p6078
  have n6079 : ¬ m.v 21 ≤ m.v 41 := (fun tmp => c280013 m tmp)
  exact neg_eq_left p6078 n6079

theorem c280015 (m : Model) : ¬ m.v 41 ≤ m.v 21 → False := by
  intro n6080
  have n6079 : ¬ m.v 21 ≤ m.v 41 := (fun tmp => c280013 m tmp)
  exact neg_total n6079 n6080

theorem c280068 (m : Model) : m.v 21 ≤ m.v 103 → False := by
  intro p2184
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  have n346 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c277259 m tmp)
  exact neg_trans p2184 p22 n346

theorem c280069 (m : Model) : m.v 21 = m.v 103 → False := by
  intro p2183
  have n2184 : ¬ m.v 21 ≤ m.v 103 := (fun tmp => c280068 m tmp)
  exact neg_eq_left p2183 n2184

theorem c280070 (m : Model) : ¬ m.v 103 ≤ m.v 21 → False := by
  intro n2185
  have n2184 : ¬ m.v 21 ≤ m.v 103 := (fun tmp => c280068 m tmp)
  exact neg_total n2184 n2185

theorem c280074 (m : Model) : m.v 21 ≤ m.v 104 → False := by
  intro p2230
  have p38 : m.v 104 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277461 m tmp)
  have n361 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c277275 m tmp)
  exact neg_trans p2230 p38 n361

theorem c280075 (m : Model) : m.v 21 = m.v 104 → False := by
  intro p2229
  have n2230 : ¬ m.v 21 ≤ m.v 104 := (fun tmp => c280074 m tmp)
  exact neg_eq_left p2229 n2230

theorem c280076 (m : Model) : ¬ m.v 104 ≤ m.v 21 → False := by
  intro n2231
  have n2230 : ¬ m.v 21 ≤ m.v 104 := (fun tmp => c280074 m tmp)
  exact neg_total n2230 n2231

theorem c280083 (m : Model) : m.v 21 ≤ m.v 105 → m.v 105 ≤ m.v 194 → False := by
  intro p2276 p5376
  have n355 : ¬ m.v 21 ≤ m.v 194 := (fun tmp => c277272 m tmp)
  exact neg_trans p2276 p5376 n355

theorem c280100 (m : Model) : m.v 21 ≤ m.v 112 → False := by
  intro p1954
  have p100 : m.v 112 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277466 m tmp)
  have n344 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => c277258 m tmp)
  exact neg_trans p1954 p100 n344

theorem c280101 (m : Model) : m.v 21 = m.v 112 → False := by
  intro p1953
  have n1954 : ¬ m.v 21 ≤ m.v 112 := (fun tmp => c280100 m tmp)
  exact neg_eq_left p1953 n1954

theorem c280102 (m : Model) : ¬ m.v 112 ≤ m.v 21 → False := by
  intro n1955
  have n1954 : ¬ m.v 21 ≤ m.v 112 := (fun tmp => c280100 m tmp)
  exact neg_total n1954 n1955

theorem c280107 (m : Model) : m.v 21 ≤ m.v 113 → False := by
  intro p2000
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  have n359 : ¬ m.v 21 ≤ m.v 32 := (fun tmp => c277274 m tmp)
  exact neg_trans p2000 p116 n359

theorem c280108 (m : Model) : m.v 21 = m.v 113 → False := by
  intro p1999
  have n2000 : ¬ m.v 21 ≤ m.v 113 := (fun tmp => c280107 m tmp)
  exact neg_eq_left p1999 n2000

theorem c280109 (m : Model) : ¬ m.v 113 ≤ m.v 21 → False := by
  intro n2001
  have n2000 : ¬ m.v 21 ≤ m.v 113 := (fun tmp => c280107 m tmp)
  exact neg_total n2000 n2001

theorem c280134 (m : Model) : m.v 21 ≤ m.v 116 → m.v 116 ≤ m.v 113 → False := by
  intro p2138 p1190
  have n2000 : ¬ m.v 21 ≤ m.v 113 := (fun tmp => c280107 m tmp)
  exact neg_trans p2138 p1190 n2000

theorem c280172 (m : Model) : m.v 21 ≤ m.v 203 → False := by
  intro p3551
  have p415 : m.v 203 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277458 m tmp)
  have n346 : ¬ m.v 21 ≤ m.v 22 := (fun tmp => c277259 m tmp)
  exact neg_trans p3551 p415 n346

theorem c280173 (m : Model) : m.v 21 = m.v 203 → False := by
  intro p3559
  have n3551 : ¬ m.v 21 ≤ m.v 203 := (fun tmp => c280172 m tmp)
  exact neg_eq_left p3559 n3551

theorem c280269 (m : Model) : m.v 21 ≤ m.v 284 → False := by
  intro p3091
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  have n344 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => c277258 m tmp)
  exact neg_trans p3091 p574 n344

theorem c280270 (m : Model) : m.v 21 = m.v 284 → False := by
  intro p3099
  have n3091 : ¬ m.v 21 ≤ m.v 284 := (fun tmp => c280269 m tmp)
  exact neg_eq_left p3099 n3091

theorem c280330 (m : Model) : m.v 21 ≤ m.v 294 → ¬ m.v 21 ≤ m.v 296 → False := by
  intro p3275 n3367
  have p1790 : m.v 294 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277526 m tmp)
  exact neg_trans p3275 p1790 n3367

theorem c280354 (m : Model) : m.v 21 ≤ m.v 296 → m.v 296 ≤ m.v 113 → False := by
  intro p3367 p1184
  have n2000 : ¬ m.v 21 ≤ m.v 113 := (fun tmp => c280107 m tmp)
  exact neg_trans p3367 p1184 n2000

theorem c280426 (m : Model) : m.v 12 ≤ m.v 24 → ¬ m.v 22 ≤ m.v 24 → False := by
  intro p4576 n438
  have p4485 : m.v 22 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278159 m tmp)
  exact neg_trans p4485 p4576 n438

theorem c280456 (m : Model) : m.v 13 ≤ m.v 24 → ¬ m.v 22 ≤ m.v 24 → False := by
  intro p4760 n438
  have p28 : m.v 22 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277434 m tmp)
  exact neg_trans p28 p4760 n438

theorem c280478 (m : Model) : m.v 13 ≤ m.v 204 → ¬ m.v 22 ≤ m.v 204 → False := by
  intro p2033 n432
  have p28 : m.v 22 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277434 m tmp)
  exact neg_trans p28 p2033 n432

theorem c280490 (m : Model) : m.v 22 ≤ m.v 14 → m.v 14 ≤ m.v 31 → False := by
  intro p4730 p5189
  have n342 : ¬ m.v 22 ≤ m.v 31 := (fun tmp => c277257 m tmp)
  exact neg_trans p4730 p5189 n342

theorem c280492 (m : Model) : m.v 22 ≤ m.v 15 → m.v 15 ≤ m.v 23 → False := by
  intro p4776 p4913
  have n422 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c277283 m tmp)
  exact neg_trans p4776 p4913 n422

theorem c280493 (m : Model) : m.v 22 ≤ m.v 15 → m.v 15 ≤ m.v 31 → False := by
  intro p4776 p5235
  have n342 : ¬ m.v 22 ≤ m.v 31 := (fun tmp => c277257 m tmp)
  exact neg_trans p4776 p5235 n342

theorem c280543 (m : Model) : m.v 22 ≤ m.v 24 → m.v 24 ≤ m.v 41 → False := by
  intro p438 p6569
  have n420 : ¬ m.v 22 ≤ m.v 41 := (fun tmp => c277282 m tmp)
  exact neg_trans p438 p6569 n420

theorem c280560 (m : Model) : m.v 22 ≤ m.v 32 → False := by
  intro p6094
  have p356 : m.v 32 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277459 m tmp)
  have n422 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c277283 m tmp)
  exact neg_trans p6094 p356 n422

theorem c280561 (m : Model) : m.v 22 = m.v 32 → False := by
  intro p6093
  have n6094 : ¬ m.v 22 ≤ m.v 32 := (fun tmp => c280560 m tmp)
  exact neg_eq_left p6093 n6094

theorem c280562 (m : Model) : ¬ m.v 32 ≤ m.v 22 → False := by
  intro n6095
  have n6094 : ¬ m.v 22 ≤ m.v 32 := (fun tmp => c280560 m tmp)
  exact neg_total n6094 n6095

theorem c280626 (m : Model) : m.v 22 ≤ m.v 102 → m.v 102 ≤ m.v 23 → False := by
  intro p2199 p2246
  have n422 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c277283 m tmp)
  exact neg_trans p2199 p2246 n422

theorem c280631 (m : Model) : m.v 22 ≤ m.v 104 → False := by
  intro p2414
  have p38 : m.v 104 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277461 m tmp)
  have n422 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c277283 m tmp)
  exact neg_trans p2414 p38 n422

theorem c280632 (m : Model) : m.v 22 = m.v 104 → False := by
  intro p2413
  have n2414 : ¬ m.v 22 ≤ m.v 104 := (fun tmp => c280631 m tmp)
  exact neg_eq_left p2413 n2414

theorem c280649 (m : Model) : m.v 22 ≤ m.v 112 → False := by
  intro p1908
  have p100 : m.v 112 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277466 m tmp)
  have n342 : ¬ m.v 22 ≤ m.v 31 := (fun tmp => c277257 m tmp)
  exact neg_trans p1908 p100 n342

theorem c280650 (m : Model) : m.v 22 = m.v 112 → False := by
  intro p1907
  have n1908 : ¬ m.v 22 ≤ m.v 112 := (fun tmp => c280649 m tmp)
  exact neg_eq_left p1907 n1908

theorem c280651 (m : Model) : ¬ m.v 112 ≤ m.v 22 → False := by
  intro n1909
  have n1908 : ¬ m.v 22 ≤ m.v 112 := (fun tmp => c280649 m tmp)
  exact neg_total n1908 n1909

theorem c280656 (m : Model) : m.v 22 ≤ m.v 122 → False := by
  intro p2002
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  have n420 : ¬ m.v 22 ≤ m.v 41 := (fun tmp => c277282 m tmp)
  exact neg_trans p2002 p179 n420

theorem c280657 (m : Model) : m.v 22 = m.v 122 → False := by
  intro p2010
  have n2002 : ¬ m.v 22 ≤ m.v 122 := (fun tmp => c280656 m tmp)
  exact neg_eq_left p2010 n2002

theorem c280684 (m : Model) : m.v 22 ≤ m.v 194 → False := by
  intro p3566
  have p352 : m.v 194 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277462 m tmp)
  have n422 : ¬ m.v 22 ≤ m.v 23 := (fun tmp => c277283 m tmp)
  exact neg_trans p3566 p352 n422

theorem c280685 (m : Model) : m.v 22 = m.v 194 → False := by
  intro p3574
  have n3566 : ¬ m.v 22 ≤ m.v 194 := (fun tmp => c280684 m tmp)
  exact neg_eq_left p3574 n3566

theorem c280686 (m : Model) : ¬ m.v 194 ≤ m.v 22 → False := by
  intro n3567
  have n3566 : ¬ m.v 22 ≤ m.v 194 := (fun tmp => c280684 m tmp)
  exact neg_total n3566 n3567

theorem c280791 (m : Model) : m.v 22 ≤ m.v 284 → False := by
  intro p2907
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  have n342 : ¬ m.v 22 ≤ m.v 31 := (fun tmp => c277257 m tmp)
  exact neg_trans p2907 p574 n342

theorem c280792 (m : Model) : m.v 22 = m.v 284 → False := by
  intro p2915
  have n2907 : ¬ m.v 22 ≤ m.v 284 := (fun tmp => c280791 m tmp)
  exact neg_eq_left p2915 n2907

theorem c280915 (m : Model) : m.v 11 ≤ m.v 51 → ¬ m.v 23 ≤ m.v 51 → False := by
  intro p4883 n484
  have p46 : m.v 23 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277421 m tmp)
  exact neg_trans p46 p4883 n484

theorem c280933 (m : Model) : m.v 11 ≤ m.v 213 → ¬ m.v 23 ≤ m.v 213 → False := by
  intro p2583 n480
  have p46 : m.v 23 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277421 m tmp)
  exact neg_trans p46 p2583 n480

theorem c280944 (m : Model) : m.v 12 ≤ m.v 26 → ¬ m.v 23 ≤ m.v 26 → False := by
  intro p4668 n518
  have p4531 : m.v 23 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278163 m tmp)
  exact neg_trans p4531 p4668 n518

theorem c280951 (m : Model) : m.v 12 ≤ m.v 51 → ¬ m.v 23 ≤ m.v 51 → False := by
  intro p5343 n484
  have p4531 : m.v 23 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278163 m tmp)
  exact neg_trans p4531 p5343 n484

theorem c280972 (m : Model) : m.v 13 ≤ m.v 24 → ¬ m.v 23 ≤ m.v 24 → False := by
  intro p4760 n486
  have p4715 : m.v 23 ≤ m.v 13 := Classical.byContradiction (fun tmp => c278740 m tmp)
  exact neg_trans p4715 p4760 n486

theorem c281003 (m : Model) : m.v 14 ≤ m.v 24 → ¬ m.v 23 ≤ m.v 24 → False := by
  intro p4898 n486
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p44 p4898 n486

theorem c281019 (m : Model) : m.v 14 ≤ m.v 102 → ¬ m.v 23 ≤ m.v 102 → False := by
  intro p2935 n2245
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p44 p2935 n2245

theorem c281020 (m : Model) : m.v 14 ≤ m.v 103 → ¬ m.v 23 ≤ m.v 103 → False := by
  intro p3119 n2429
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p44 p3119 n2429

theorem c281027 (m : Model) : m.v 14 ≤ m.v 213 → ¬ m.v 23 ≤ m.v 213 → False := by
  intro p2035 n480
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p44 p2035 n480

theorem c281087 (m : Model) : m.v 22 ≤ m.v 24 → ¬ m.v 23 ≤ m.v 24 → False := by
  intro p438 n486
  have p421 : m.v 23 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277453 m tmp)
  exact neg_trans p421 p438 n486

theorem c281122 (m : Model) : m.v 23 ≤ m.v 24 → m.v 24 ≤ m.v 41 → False := by
  intro p486 p6569
  have n418 : ¬ m.v 23 ≤ m.v 41 := (fun tmp => c277281 m tmp)
  exact neg_trans p486 p6569 n418

theorem c281177 (m : Model) : m.v 23 ≤ m.v 102 → m.v 102 ≤ m.v 32 → False := by
  intro p2245 p2016
  have n357 : ¬ m.v 23 ≤ m.v 32 := (fun tmp => c277273 m tmp)
  exact neg_trans p2245 p2016 n357

theorem c281180 (m : Model) : m.v 23 ≤ m.v 103 → ¬ m.v 23 ≤ m.v 102 → False := by
  intro p2429 n2245
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p2429 p889 n2245

theorem c281191 (m : Model) : m.v 23 ≤ m.v 113 → False := by
  intro p1910
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  have n357 : ¬ m.v 23 ≤ m.v 32 := (fun tmp => c277273 m tmp)
  exact neg_trans p1910 p116 n357

theorem c281192 (m : Model) : m.v 23 = m.v 113 → False := by
  intro p1918
  have n1910 : ¬ m.v 23 ≤ m.v 113 := (fun tmp => c281191 m tmp)
  exact neg_eq_left p1918 n1910

theorem c281193 (m : Model) : ¬ m.v 113 ≤ m.v 23 → False := by
  intro n1911
  have n1910 : ¬ m.v 23 ≤ m.v 113 := (fun tmp => c281191 m tmp)
  exact neg_total n1910 n1911

theorem c281195 (m : Model) : m.v 23 ≤ m.v 122 → False := by
  intro p1956
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  have n418 : ¬ m.v 23 ≤ m.v 41 := (fun tmp => c277281 m tmp)
  exact neg_trans p1956 p179 n418

theorem c281196 (m : Model) : m.v 23 = m.v 122 → False := by
  intro p1964
  have n1956 : ¬ m.v 23 ≤ m.v 122 := (fun tmp => c281195 m tmp)
  exact neg_eq_left p1964 n1956

theorem c281215 (m : Model) : m.v 23 ≤ m.v 134 → m.v 134 ≤ m.v 113 → False := by
  intro p2142 p1188
  have n1910 : ¬ m.v 23 ≤ m.v 113 := (fun tmp => c281191 m tmp)
  exact neg_trans p2142 p1188 n1910

theorem c281222 (m : Model) : m.v 23 ≤ m.v 193 → ¬ m.v 23 ≤ m.v 102 → False := by
  intro p3582 n2245
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p3582 p883 n2245

theorem c281290 (m : Model) : m.v 23 ≤ m.v 284 → False := by
  intro p2861
  have p572 : m.v 284 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277472 m tmp)
  have n357 : ¬ m.v 23 ≤ m.v 32 := (fun tmp => c277273 m tmp)
  exact neg_trans p2861 p572 n357

theorem c281291 (m : Model) : m.v 23 = m.v 284 → False := by
  intro p2869
  have n2861 : ¬ m.v 23 ≤ m.v 284 := (fun tmp => c281290 m tmp)
  exact neg_eq_left p2869 n2861

theorem c281319 (m : Model) : m.v 23 ≤ m.v 296 → m.v 296 ≤ m.v 113 → False := by
  intro p3047 p1184
  have n1910 : ¬ m.v 23 ≤ m.v 113 := (fun tmp => c281191 m tmp)
  exact neg_trans p3047 p1184 n1910

theorem c281390 (m : Model) : m.v 24 ≤ m.v 21 → ¬ m.v 24 ≤ m.v 11 → False := by
  intro p375 n62
  have p14 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277419 m tmp)
  exact neg_trans p375 p14 n62

theorem c281391 (m : Model) : m.v 24 ≤ m.v 21 → ¬ m.v 24 ≤ m.v 12 → False := by
  intro p375 n4577
  have p12 : m.v 21 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277427 m tmp)
  exact neg_trans p375 p12 n4577

theorem c281399 (m : Model) : m.v 24 ≤ m.v 23 → ¬ m.v 24 ≤ m.v 14 → False := by
  intro p485 n4899
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p485 p44 n4899

theorem c281419 (m : Model) : m.v 24 ≤ m.v 41 → ¬ m.v 24 ≤ m.v 21 → False := by
  intro p6569 n375
  have p6080 : m.v 41 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280015 m tmp)
  exact neg_trans p6569 p6080 n375

theorem c281420 (m : Model) : m.v 24 ≤ m.v 41 → ¬ m.v 24 ≤ m.v 22 → False := by
  intro p6569 n437
  have p419 : m.v 41 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277455 m tmp)
  exact neg_trans p6569 p419 n437

theorem c281421 (m : Model) : m.v 24 ≤ m.v 41 → ¬ m.v 24 ≤ m.v 23 → False := by
  intro p6569 n485
  have p417 : m.v 41 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277460 m tmp)
  exact neg_trans p6569 p417 n485

theorem c281422 (m : Model) : m.v 24 ≤ m.v 41 → ¬ m.v 24 ≤ m.v 31 → False := by
  intro p6569 n6155
  have p578 : m.v 41 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277465 m tmp)
  exact neg_trans p6569 p578 n6155

theorem c281423 (m : Model) : m.v 24 ≤ m.v 41 → ¬ m.v 24 ≤ m.v 32 → False := by
  intro p6569 n6293
  have p576 : m.v 41 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277469 m tmp)
  exact neg_trans p6569 p576 n6293

theorem c281432 (m : Model) : m.v 24 ≤ m.v 103 → ¬ m.v 24 ≤ m.v 102 → False := by
  intro p2475 n2291
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p2475 p889 n2291

theorem c281450 (m : Model) : m.v 24 ≤ m.v 194 → ¬ m.v 24 ≤ m.v 11 → False := by
  intro p3766 n62
  have p2216 : m.v 194 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277940 m tmp)
  exact neg_trans p3766 p2216 n62

theorem c281453 (m : Model) : m.v 24 ≤ m.v 194 → ¬ m.v 24 ≤ m.v 21 → False := by
  intro p3766 n375
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  exact neg_trans p3766 p354 n375

theorem c281454 (m : Model) : m.v 24 ≤ m.v 194 → ¬ m.v 24 ≤ m.v 22 → False := by
  intro p3766 n437
  have p3567 : m.v 194 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280686 m tmp)
  exact neg_trans p3766 p3567 n437

theorem c281457 (m : Model) : m.v 24 ≤ m.v 194 → ¬ m.v 24 ≤ m.v 102 → False := by
  intro p3766 n2291
  have p897 : m.v 194 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277481 m tmp)
  exact neg_trans p3766 p897 n2291

theorem c281618 (m : Model) : m.v 26 ≤ m.v 22 → ¬ m.v 26 ≤ m.v 12 → False := by
  intro p469 n4669
  have p4485 : m.v 22 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278159 m tmp)
  exact neg_trans p469 p4485 n4669

theorem c281620 (m : Model) : m.v 26 ≤ m.v 22 → ¬ m.v 26 ≤ m.v 21 → False := by
  intro p469 n405
  have p345 : m.v 22 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277446 m tmp)
  exact neg_trans p469 p345 n405

theorem c281624 (m : Model) : m.v 26 ≤ m.v 23 → ¬ m.v 26 ≤ m.v 14 → False := by
  intro p517 n4991
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p517 p44 n4991

theorem c281729 (m : Model) : m.v 11 ≤ m.v 33 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p4561 n596
  have p4470 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277640 m tmp)
  exact neg_trans p4470 p4561 n596

theorem c281730 (m : Model) : m.v 11 ≤ m.v 34 → ¬ m.v 31 ≤ m.v 34 → False := by
  intro p4607 n611
  have p4470 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277640 m tmp)
  exact neg_trans p4470 p4607 n611

theorem c281759 (m : Model) : m.v 12 ≤ m.v 33 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p141 n596
  have p108 : m.v 31 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277428 m tmp)
  exact neg_trans p108 p141 n596

theorem c281761 (m : Model) : m.v 12 ≤ m.v 35 → ¬ m.v 31 ≤ m.v 35 → False := by
  intro p173 n626
  have p108 : m.v 31 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277428 m tmp)
  exact neg_trans p108 p173 n626

theorem c281795 (m : Model) : m.v 13 ≤ m.v 33 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p5220 n596
  have p106 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277435 m tmp)
  exact neg_trans p106 p5220 n596

theorem c281817 (m : Model) : m.v 13 ≤ m.v 285 → ¬ m.v 31 ≤ m.v 285 → False := by
  intro p2263 n590
  have p106 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277435 m tmp)
  exact neg_trans p106 p2263 n590

theorem c281837 (m : Model) : m.v 21 ≤ m.v 15 → ¬ m.v 31 ≤ m.v 15 → False := by
  intro p4592 n5236
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p343 p4592 n5236

theorem c281843 (m : Model) : m.v 21 ≤ m.v 33 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p374 n596
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p343 p374 n596

theorem c281845 (m : Model) : m.v 21 ≤ m.v 35 → ¬ m.v 31 ≤ m.v 35 → False := by
  intro p404 n626
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p343 p404 n626

theorem c281847 (m : Model) : m.v 21 ≤ m.v 43 → ¬ m.v 31 ≤ m.v 43 → False := by
  intro p6171 n609
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p343 p6171 n609

theorem c281848 (m : Model) : m.v 21 ≤ m.v 44 → ¬ m.v 31 ≤ m.v 44 → False := by
  intro p6217 n624
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p343 p6217 n624

theorem c281866 (m : Model) : m.v 21 ≤ m.v 287 → ¬ m.v 31 ≤ m.v 287 → False := by
  intro p3229 n620
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p343 p3229 n620

theorem c281874 (m : Model) : m.v 22 ≤ m.v 15 → ¬ m.v 31 ≤ m.v 15 → False := by
  intro p4776 n5236
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p341 p4776 n5236

theorem c281880 (m : Model) : m.v 22 ≤ m.v 33 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro p6140 n596
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p341 p6140 n596


end RectangularCircumradii.Signed.Nine
