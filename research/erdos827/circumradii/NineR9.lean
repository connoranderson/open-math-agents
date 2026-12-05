import NineR8

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c324821 (m : Model) : m.v 13 = m.v 204 → False := by
  intro p2041
  have n2033 : ¬ m.v 13 ≤ m.v 204 := (fun tmp => c324733 m tmp)
  exact neg_eq_left p2041 n2033

theorem c324827 (m : Model) : m.v 11 = m.v 123 → False := by
  intro p3134
  have n3135 : ¬ m.v 11 ≤ m.v 123 := (fun tmp => c324736 m tmp)
  exact neg_eq_left p3134 n3135

theorem c324828 (m : Model) : m.v 12 = m.v 123 → False := by
  intro p3594
  have n3595 : ¬ m.v 12 ≤ m.v 123 := (fun tmp => c324737 m tmp)
  exact neg_eq_left p3594 n3595

theorem c324829 (m : Model) : m.v 24 = m.v 123 → False := by
  intro p1965
  have n1958 : ¬ m.v 24 ≤ m.v 123 := (fun tmp => c324738 m tmp)
  exact neg_eq_left p1965 n1958

theorem c324833 (m : Model) : m.v 22 = m.v 123 → False := by
  intro p2056
  have n2048 : ¬ m.v 22 ≤ m.v 123 := (fun tmp => c324742 m tmp)
  exact neg_eq_left p2056 n2048

theorem c324838 (m : Model) : ¬ m.v 114 ≤ m.v 103 → False := by
  intro n6143
  have p973 : m.v 105 ≤ m.v 103 := Classical.byContradiction (fun tmp => c324744 m tmp)
  exact c312224 m n6143 p973

theorem c324839 (m : Model) : m.v 13 = m.v 105 → False := by
  intro p3149
  have n3150 : ¬ m.v 13 ≤ m.v 105 := (fun tmp => c324745 m tmp)
  exact neg_eq_left p3149 n3150

theorem c324840 (m : Model) : m.v 22 = m.v 105 → False := by
  intro p2459
  have n2460 : ¬ m.v 22 ≤ m.v 105 := (fun tmp => c324746 m tmp)
  exact neg_eq_left p2459 n2460

theorem c324842 (m : Model) : ¬ m.v 195 ≤ m.v 114 → False := by
  intro n907
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c324750 m tmp)
  exact neg_total n908 n907

theorem c324843 (m : Model) : m.v 103 ≤ m.v 195 → False := by
  intro p5222
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c324750 m tmp)
  have p6143 : m.v 114 ≤ m.v 103 := Classical.byContradiction (fun tmp => c324838 m tmp)
  exact neg_trans p6143 p5222 n908

theorem c324848 (m : Model) : m.q 1104 = 1 → False := by
  intro p1238
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2667 m p725 p1238

theorem c324849 (m : Model) : ¬ 1 < m.q 1833 → False := by
  intro n1239
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2670 m p725 n1239

theorem c324850 (m : Model) : ¬ 1 < m.q 1105 → False := by
  intro n740
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2672 m p725 n740

theorem c324851 (m : Model) : m.v 375 ≤ m.v 132 → False := by
  intro p1240
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2673 m p725 p1240

theorem c324852 (m : Model) : m.v 375 ≤ m.v 123 → False := by
  intro p1242
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2677 m p725 p1242

theorem c324853 (m : Model) : m.v 375 ≤ m.v 122 → False := by
  intro p1244
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2681 m p725 p1244

theorem c324854 (m : Model) : m.v 132 ≤ m.v 123 → False := by
  intro p1246
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2685 m p725 p1246

theorem c324855 (m : Model) : m.v 132 ≤ m.v 122 → False := by
  intro p1248
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2689 m p725 p1248

theorem c324856 (m : Model) : m.v 123 ≤ m.v 122 → False := by
  intro p1250
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c2693 m p725 p1250

theorem c324857 (m : Model) : m.q 1014 = 1 → False := by
  intro p1103
  have p725 : 1 < m.q 1104 := Classical.byContradiction (fun tmp => c324755 m tmp)
  exact c324630 m p1103 p725

theorem c324860 (m : Model) : ¬ 1 < m.q 385 → False := by
  intro n678
  have p646 : 1 < m.q 376 := Classical.byContradiction (fun tmp => c324756 m tmp)
  exact c1564 m p646 n678

theorem c324861 (m : Model) : ¬ 1 < m.q 377 → False := by
  intro n662
  have p646 : 1 < m.q 376 := Classical.byContradiction (fun tmp => c324756 m tmp)
  exact c1566 m p646 n662

theorem c324867 (m : Model) : m.v 43 ≤ m.v 41 → False := by
  intro p751
  have p646 : 1 < m.q 376 := Classical.byContradiction (fun tmp => c324756 m tmp)
  exact c1587 m p646 p751

theorem c324875 (m : Model) : m.v 31 = m.v 204 → False := by
  intro p2976
  have n2968 : ¬ m.v 31 ≤ m.v 204 := (fun tmp => c324790 m tmp)
  exact neg_eq_left p2976 n2968

theorem c324879 (m : Model) : m.v 13 = m.v 114 → False := by
  intro p3609
  have n3610 : ¬ m.v 13 ≤ m.v 114 := (fun tmp => c324796 m tmp)
  exact neg_eq_left p3609 n3610

theorem c324880 (m : Model) : m.v 22 = m.v 195 → False := by
  intro p3620
  have n3612 : ¬ m.v 22 ≤ m.v 195 := (fun tmp => c324798 m tmp)
  exact neg_eq_left p3620 n3612

theorem c324881 (m : Model) : ¬ m.v 204 ≤ m.v 51 → False := by
  intro n3125
  have p427 : m.v 204 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324801 m tmp)
  have p733 : m.v 42 ≤ m.v 51 := Classical.byContradiction (fun tmp => c324757 m tmp)
  exact neg_trans p427 p733 n3125

theorem c324884 (m : Model) : m.v 13 = m.v 24 → False := by
  intro p4759
  have n4760 : ¬ m.v 13 ≤ m.v 24 := (fun tmp => c324806 m tmp)
  exact neg_eq_left p4759 n4760

theorem c324886 (m : Model) : m.v 33 ≤ m.v 123 → False := by
  intro p2188
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c324807 m tmp)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => c324703 m tmp)
  exact neg_trans p591 p2188 n196

theorem c324887 (m : Model) : m.v 31 ≤ m.v 123 → False := by
  intro p2278
  have n196 : ¬ m.v 42 ≤ m.v 123 := (fun tmp => c324807 m tmp)
  have p593 : m.v 42 ≤ m.v 31 := Classical.byContradiction (fun tmp => c324710 m tmp)
  exact neg_trans p593 p2278 n196

theorem c324896 (m : Model) : m.v 213 ≤ m.v 204 → False := by
  intro p1536
  have p1239 : 1 < m.q 1833 := Classical.byContradiction (fun tmp => c324849 m tmp)
  exact c3325 m p1239 p1536

theorem c324900 (m : Model) : m.q 1105 = 1 → False := by
  intro p1253
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c324850 m tmp)
  exact c2699 m p740 p1253

theorem c324901 (m : Model) : ¬ 1 < m.q 1114 → False := by
  intro n770
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c324850 m tmp)
  exact c2704 m p740 n770

theorem c324902 (m : Model) : ¬ 1 < m.q 1106 → False := by
  intro n755
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c324850 m tmp)
  exact c2706 m p740 n755

theorem c324903 (m : Model) : m.v 376 ≤ m.v 133 → False := by
  intro p1255
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c324850 m tmp)
  exact c2707 m p740 p1255

theorem c324904 (m : Model) : m.v 376 ≤ m.v 124 → False := by
  intro p1257
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c324850 m tmp)
  exact c2711 m p740 p1257

theorem c324906 (m : Model) : m.v 133 ≤ m.v 124 → False := by
  intro p1261
  have p740 : 1 < m.q 1105 := Classical.byContradiction (fun tmp => c324850 m tmp)
  exact c2719 m p740 p1261

theorem c324909 (m : Model) : ¬ m.v 132 ≤ m.v 375 → False := by
  intro n1241
  have n1240 : ¬ m.v 375 ≤ m.v 132 := (fun tmp => c324851 m tmp)
  exact neg_total n1241 n1240

theorem c324910 (m : Model) : m.v 376 ≤ m.v 132 → False := by
  intro p5779
  have n1240 : ¬ m.v 375 ≤ m.v 132 := (fun tmp => c324851 m tmp)
  exact c299177 m p5779 n1240

theorem c324911 (m : Model) : m.v 377 ≤ m.v 132 → False := by
  intro p5825
  have n1240 : ¬ m.v 375 ≤ m.v 132 := (fun tmp => c324851 m tmp)
  exact c299219 m p5825 n1240

theorem c324913 (m : Model) : m.v 466 ≤ m.v 132 → False := by
  intro p1334
  have n1240 : ¬ m.v 375 ≤ m.v 132 := (fun tmp => c324851 m tmp)
  exact c299361 m p1334 n1240

theorem c324916 (m : Model) : m.v 377 ≤ m.v 123 → False := by
  intro p5963
  have n1242 : ¬ m.v 375 ≤ m.v 123 := (fun tmp => c324852 m tmp)
  exact c299216 m p5963 n1242

theorem c324922 (m : Model) : m.v 386 ≤ m.v 122 → False := by
  intro p5948
  have n1244 : ¬ m.v 375 ≤ m.v 122 := (fun tmp => c324853 m tmp)
  exact c299292 m p5948 n1244

theorem c324923 (m : Model) : m.v 395 ≤ m.v 122 → False := by
  intro p5994
  have n1244 : ¬ m.v 375 ≤ m.v 122 := (fun tmp => c324853 m tmp)
  exact c299323 m p5994 n1244

theorem c324925 (m : Model) : m.v 467 ≤ m.v 122 → False := by
  intro p5810
  have n1244 : ¬ m.v 375 ≤ m.v 122 := (fun tmp => c324853 m tmp)
  exact c299396 m p5810 n1244

theorem c324926 (m : Model) : m.v 476 ≤ m.v 122 → False := by
  intro p5856
  have n1244 : ¬ m.v 375 ≤ m.v 122 := (fun tmp => c324853 m tmp)
  exact c299427 m p5856 n1244

theorem c324927 (m : Model) : ¬ m.v 123 ≤ m.v 132 → False := by
  intro n1247
  have n1246 : ¬ m.v 132 ≤ m.v 123 := (fun tmp => c324854 m tmp)
  exact neg_total n1247 n1246

theorem c324928 (m : Model) : m.v 134 ≤ m.v 123 → False := by
  intro p7523
  have n1246 : ¬ m.v 132 ≤ m.v 123 := (fun tmp => c324854 m tmp)
  exact c313755 m n1246 p7523

theorem c324930 (m : Model) : ¬ m.v 122 ≤ m.v 132 → False := by
  intro n1249
  have n1248 : ¬ m.v 132 ≤ m.v 122 := (fun tmp => c324855 m tmp)
  exact neg_total n1249 n1248

theorem c324933 (m : Model) : m.v 152 ≤ m.v 122 → False := by
  intro p7554
  have n1248 : ¬ m.v 132 ≤ m.v 122 := (fun tmp => c324855 m tmp)
  exact c313837 m p7554 n1248

theorem c324934 (m : Model) : m.v 143 ≤ m.v 122 → False := by
  intro p7508
  have n1248 : ¬ m.v 132 ≤ m.v 122 := (fun tmp => c324855 m tmp)
  exact c313799 m n1248 p7508

theorem c324936 (m : Model) : ¬ m.v 122 ≤ m.v 123 → False := by
  intro n1251
  have n1250 : ¬ m.v 123 ≤ m.v 122 := (fun tmp => c324856 m tmp)
  exact neg_total n1251 n1250

theorem c324941 (m : Model) : ¬ m.q 1014 < 1 → False := by
  intro n1102
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c324857 m tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  exact c2361 m n584 n1102 n1103

theorem c324946 (m : Model) : ¬ 1 < m.q 386 → False := by
  intro n694
  have p678 : 1 < m.q 385 := Classical.byContradiction (fun tmp => c324860 m tmp)
  exact c1632 m p678 n694

theorem c324952 (m : Model) : m.v 43 ≤ m.v 42 → False := by
  intro p782
  have p678 : 1 < m.q 385 := Classical.byContradiction (fun tmp => c324860 m tmp)
  exact c1653 m p678 p782

theorem c324960 (m : Model) : m.v 44 ≤ m.v 41 → False := by
  intro p766
  have p662 : 1 < m.q 377 := Classical.byContradiction (fun tmp => c324861 m tmp)
  exact c1619 m p662 p766

theorem c324988 (m : Model) : ¬ m.v 41 ≤ m.v 43 → False := by
  intro n752
  have n751 : ¬ m.v 43 ≤ m.v 41 := (fun tmp => c324867 m tmp)
  exact neg_total n752 n751

theorem c325000 (m : Model) : m.v 33 = m.v 123 → False := by
  intro p2195
  have n2188 : ¬ m.v 33 ≤ m.v 123 := (fun tmp => c324886 m tmp)
  exact neg_eq_left p2195 n2188

theorem c325001 (m : Model) : m.v 31 = m.v 123 → False := by
  intro p2286
  have n2278 : ¬ m.v 31 ≤ m.v 123 := (fun tmp => c324887 m tmp)
  exact neg_eq_left p2286 n2278

theorem c325006 (m : Model) : ¬ m.v 204 ≤ m.v 213 → False := by
  intro n1537
  have n1536 : ¬ m.v 213 ≤ m.v 204 := (fun tmp => c324896 m tmp)
  exact neg_total n1537 n1536

theorem c325014 (m : Model) : m.q 1114 = 1 → False := by
  intro p1283
  have p770 : 1 < m.q 1114 := Classical.byContradiction (fun tmp => c324901 m tmp)
  exact c2765 m p770 p1283

theorem c325015 (m : Model) : ¬ 1 < m.q 1195 → False := by
  intro n818
  have p770 : 1 < m.q 1114 := Classical.byContradiction (fun tmp => c324901 m tmp)
  exact c2770 m p770 n818

theorem c325022 (m : Model) : m.q 1106 = 1 → False := by
  intro p1268
  have p755 : 1 < m.q 1106 := Classical.byContradiction (fun tmp => c324902 m tmp)
  exact c2733 m p755 p1268

theorem c325025 (m : Model) : m.v 134 ≤ m.v 125 → False := by
  intro p1276
  have p755 : 1 < m.q 1106 := Classical.byContradiction (fun tmp => c324902 m tmp)
  exact c2751 m p755 p1276

theorem c325027 (m : Model) : m.v 377 ≤ m.v 133 → False := by
  intro p5871
  have n1255 : ¬ m.v 376 ≤ m.v 133 := (fun tmp => c324903 m tmp)
  exact c299782 m p5871 n1255

theorem c325031 (m : Model) : m.v 377 ≤ m.v 124 → False := by
  intro p6009
  have n1257 : ¬ m.v 376 ≤ m.v 124 := (fun tmp => c324904 m tmp)
  exact c299779 m p6009 n1257

theorem c325035 (m : Model) : m.v 134 ≤ m.v 124 → False := by
  intro p7569
  have n1261 : ¬ m.v 133 ≤ m.v 124 := (fun tmp => c324906 m tmp)
  exact c314035 m p7569 n1261

theorem c325044 (m : Model) : ¬ m.v 132 ≤ m.v 385 → False := by
  intro n5686
  have p1241 : m.v 132 ≤ m.v 375 := Classical.byContradiction (fun tmp => c324909 m tmp)
  exact c289346 m p1241 n5686

theorem c325047 (m : Model) : m.v 132 = m.v 377 → False := by
  intro p5830
  have n5825 : ¬ m.v 377 ≤ m.v 132 := (fun tmp => c324911 m tmp)
  exact neg_eq_right p5830 n5825

theorem c325049 (m : Model) : m.q 1195 = 1 → False := by
  intro p1328
  have n1334 : ¬ m.v 466 ≤ m.v 132 := (fun tmp => c324913 m tmp)
  exact c2882 m p1328 n1334

theorem c325055 (m : Model) : m.v 123 = m.v 377 → False := by
  intro p5968
  have n5963 : ¬ m.v 377 ≤ m.v 123 := (fun tmp => c324916 m tmp)
  exact neg_eq_right p5968 n5963

theorem c325065 (m : Model) : m.v 122 = m.v 386 → False := by
  intro p5953
  have n5948 : ¬ m.v 386 ≤ m.v 122 := (fun tmp => c324922 m tmp)
  exact neg_eq_right p5953 n5948

theorem c325066 (m : Model) : m.v 122 = m.v 395 → False := by
  intro p5999
  have n5994 : ¬ m.v 395 ≤ m.v 122 := (fun tmp => c324923 m tmp)
  exact neg_eq_right p5999 n5994

theorem c325068 (m : Model) : m.v 122 = m.v 467 → False := by
  intro p5815
  have n5810 : ¬ m.v 467 ≤ m.v 122 := (fun tmp => c324925 m tmp)
  exact neg_eq_right p5815 n5810

theorem c325069 (m : Model) : m.v 122 = m.v 476 → False := by
  intro p5861
  have n5856 : ¬ m.v 476 ≤ m.v 122 := (fun tmp => c324926 m tmp)
  exact neg_eq_right p5861 n5856

theorem c325070 (m : Model) : ¬ m.v 123 ≤ m.v 134 → False := by
  intro n7522
  have p1247 : m.v 123 ≤ m.v 132 := Classical.byContradiction (fun tmp => c324927 m tmp)
  exact c312883 m p1247 n7522

theorem c325071 (m : Model) : ¬ m.v 204 ≤ m.v 132 → False := by
  intro n4735
  have p1247 : m.v 123 ≤ m.v 132 := Classical.byContradiction (fun tmp => c324927 m tmp)
  have p963 : m.v 204 ≤ m.v 123 := Classical.byContradiction (fun tmp => c324725 m tmp)
  exact neg_trans p963 p1247 n4735

theorem c325072 (m : Model) : m.v 123 = m.v 134 → False := by
  intro p7530
  have n7523 : ¬ m.v 134 ≤ m.v 123 := (fun tmp => c324928 m tmp)
  exact neg_eq_right p7530 n7523

theorem c325074 (m : Model) : ¬ m.v 203 ≤ m.v 132 → False := by
  intro n4781
  have p1249 : m.v 122 ≤ m.v 132 := Classical.byContradiction (fun tmp => c324930 m tmp)
  exact c291773 m p1249 n4781

theorem c325083 (m : Model) : m.v 122 = m.v 152 → False := by
  intro p7561
  have n7554 : ¬ m.v 152 ≤ m.v 122 := (fun tmp => c324933 m tmp)
  exact neg_eq_right p7561 n7554

theorem c325084 (m : Model) : m.v 122 = m.v 143 → False := by
  intro p7515
  have n7508 : ¬ m.v 143 ≤ m.v 122 := (fun tmp => c324934 m tmp)
  exact neg_eq_right p7515 n7508

theorem c325085 (m : Model) : ¬ m.v 203 ≤ m.v 123 → False := by
  intro n4919
  have p1251 : m.v 122 ≤ m.v 123 := Classical.byContradiction (fun tmp => c324936 m tmp)
  exact c291770 m p1251 n4919

theorem c325098 (m : Model) : m.v 112 ≤ m.v 114 → False := by
  intro p1116
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c324941 m tmp)
  exact c2392 m p1102 p1116

theorem c325099 (m : Model) : ¬ m.v 287 ≤ m.v 143 → False := by
  intro n5245
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c324941 m tmp)
  exact c305323 m n5245 p1102

theorem c325110 (m : Model) : ¬ 1 < m.q 395 → False := by
  intro n710
  have p694 : 1 < m.q 386 := Classical.byContradiction (fun tmp => c324946 m tmp)
  exact c1666 m p694 n710

theorem c325113 (m : Model) : m.v 386 ≤ m.v 42 → False := by
  intro p792
  have p694 : 1 < m.q 386 := Classical.byContradiction (fun tmp => c324946 m tmp)
  exact c1675 m p694 p792

theorem c325114 (m : Model) : m.v 62 ≤ m.v 44 → False := by
  intro p794
  have p694 : 1 < m.q 386 := Classical.byContradiction (fun tmp => c324946 m tmp)
  exact c1679 m p694 p794

theorem c325116 (m : Model) : m.v 44 ≤ m.v 42 → False := by
  intro p798
  have p694 : 1 < m.q 386 := Classical.byContradiction (fun tmp => c324946 m tmp)
  exact c1687 m p694 p798

theorem c325134 (m : Model) : ¬ m.v 42 ≤ m.v 43 → False := by
  intro n783
  have n782 : ¬ m.v 43 ≤ m.v 42 := (fun tmp => c324952 m tmp)
  exact neg_total n783 n782

theorem c325154 (m : Model) : ¬ m.v 41 ≤ m.v 44 → False := by
  intro n767
  have n766 : ¬ m.v 44 ≤ m.v 41 := (fun tmp => c324960 m tmp)
  exact neg_total n767 n766

theorem c325227 (m : Model) : m.v 142 ≤ m.v 133 → False := by
  intro p1336
  have p818 : 1 < m.q 1195 := Classical.byContradiction (fun tmp => c325015 m tmp)
  exact c2883 m p818 p1336

theorem c325229 (m : Model) : m.v 133 ≤ m.v 132 → False := by
  intro p1340
  have p818 : 1 < m.q 1195 := Classical.byContradiction (fun tmp => c325015 m tmp)
  exact c2891 m p818 p1340

theorem c325240 (m : Model) : ¬ m.v 125 ≤ m.v 134 → False := by
  intro n1277
  have n1276 : ¬ m.v 134 ≤ m.v 125 := (fun tmp => c325025 m tmp)
  exact neg_total n1277 n1276

theorem c325244 (m : Model) : m.v 133 = m.v 377 → False := by
  intro p5876
  have n5871 : ¬ m.v 377 ≤ m.v 133 := (fun tmp => c325027 m tmp)
  exact neg_eq_right p5876 n5871

theorem c325248 (m : Model) : m.v 124 = m.v 377 → False := by
  intro p6014
  have n6009 : ¬ m.v 377 ≤ m.v 124 := (fun tmp => c325031 m tmp)
  exact neg_eq_right p6014 n6009

theorem c325253 (m : Model) : m.v 124 = m.v 134 → False := by
  intro p7576
  have n7569 : ¬ m.v 134 ≤ m.v 124 := (fun tmp => c325035 m tmp)
  exact neg_eq_right p7576 n7569

theorem c325263 (m : Model) : ¬ m.v 203 ≤ m.v 134 → False := by
  intro n4873
  have p7522 : m.v 123 ≤ m.v 134 := Classical.byContradiction (fun tmp => c325070 m tmp)
  have p4919 : m.v 203 ≤ m.v 123 := Classical.byContradiction (fun tmp => c325085 m tmp)
  exact neg_trans p4919 p7522 n4873

theorem c325286 (m : Model) : m.v 112 ≤ m.v 195 → False := by
  intro p4762
  have n1116 : ¬ m.v 112 ≤ m.v 114 := (fun tmp => c325098 m tmp)
  have p907 : m.v 195 ≤ m.v 114 := Classical.byContradiction (fun tmp => c324842 m tmp)
  exact neg_trans p4762 p907 n1116

theorem c325310 (m : Model) : m.v 44 ≤ m.v 43 → False := by
  intro p814
  have p710 : 1 < m.q 395 := Classical.byContradiction (fun tmp => c325110 m tmp)
  exact c1719 m p710 p814

theorem c325316 (m : Model) : ¬ m.v 42 ≤ m.v 386 → False := by
  intro n793
  have n792 : ¬ m.v 386 ≤ m.v 42 := (fun tmp => c325113 m tmp)
  exact neg_total n793 n792

theorem c325317 (m : Model) : ¬ m.v 44 ≤ m.v 62 → False := by
  intro n795
  have n794 : ¬ m.v 62 ≤ m.v 44 := (fun tmp => c325114 m tmp)
  exact neg_total n795 n794

theorem c325459 (m : Model) : ¬ m.v 43 ≤ m.v 44 → False := by
  intro n815
  have n814 : ¬ m.v 44 ≤ m.v 43 := (fun tmp => c325310 m tmp)
  exact neg_total n815 n814

theorem c325507 (m : Model) : 1 < m.q 1016 → False := by
  intro p614
  have p1102 : m.q 1014 < 1 := Classical.byContradiction (fun tmp => c324941 m tmp)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2431 m p614 tmp)
  exact c305192 m p614 n1133 p1102

theorem c325508 (m : Model) : ¬ m.q 287 < 1 → False := by
  intro n612
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c325507 m tmp)
  exact c1293 m n612 n614

theorem c325509 (m : Model) : 1 < m.q 287 → False := by
  intro p458
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c325507 m tmp)
  exact c1294 m p458 n614

theorem c325510 (m : Model) : ¬ m.q 935 < 1 → False := by
  intro n989
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c325507 m tmp)
  exact c2109 m n989 n614

theorem c325511 (m : Model) : 1 < m.q 935 → False := by
  intro p457
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c325507 m tmp)
  exact c2110 m p457 n614

theorem c325512 (m : Model) : ¬ m.q 1015 < 1 → False := by
  intro n1117
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c325507 m tmp)
  exact c2403 m n1117 n614

theorem c325514 (m : Model) : m.q 287 = 1 → False := by
  intro p613
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c325508 m tmp)
  exact c1292 m p612 p613

theorem c325515 (m : Model) : m.v 44 ≤ m.v 287 → False := by
  intro p616
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c325508 m tmp)
  exact c1298 m p612 p616

theorem c325517 (m : Model) : m.v 31 ≤ m.v 287 → False := by
  intro p620
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c325508 m tmp)
  exact c1306 m p612 p620

theorem c325518 (m : Model) : m.v 35 ≤ m.v 44 → False := by
  intro p622
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c325508 m tmp)
  exact c1310 m p612 p622

theorem c325519 (m : Model) : m.v 31 ≤ m.v 44 → False := by
  intro p624
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c325508 m tmp)
  exact c1314 m p612 p624

theorem c325520 (m : Model) : m.v 31 ≤ m.v 35 → False := by
  intro p626
  have p612 : m.q 287 < 1 := Classical.byContradiction (fun tmp => c325508 m tmp)
  exact c1318 m p612 p626

theorem c325521 (m : Model) : ¬ m.q 206 < 1 → False := by
  intro n455
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c325509 m tmp)
  exact c957 m n455 n458

theorem c325522 (m : Model) : 1 < m.q 206 → False := by
  intro p225
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c325509 m tmp)
  exact c958 m p225 n458

theorem c325523 (m : Model) : ¬ m.q 286 < 1 → False := by
  intro n597
  have n458 : ¬ 1 < m.q 287 := (fun tmp => c325509 m tmp)
  exact c1263 m n597 n458

theorem c325525 (m : Model) : m.q 935 = 1 → False := by
  intro p990
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2108 m p989 p990

theorem c325526 (m : Model) : m.v 125 ≤ m.v 206 → False := by
  intro p992
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2114 m p989 p992

theorem c325527 (m : Model) : m.v 107 ≤ m.v 206 → False := by
  intro p994
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2118 m p989 p994

theorem c325528 (m : Model) : m.v 103 ≤ m.v 206 → False := by
  intro p996
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2122 m p989 p996

theorem c325529 (m : Model) : m.v 107 ≤ m.v 125 → False := by
  intro p998
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2126 m p989 p998

theorem c325530 (m : Model) : m.v 103 ≤ m.v 125 → False := by
  intro p1000
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2130 m p989 p1000

theorem c325531 (m : Model) : m.v 103 ≤ m.v 107 → False := by
  intro p1002
  have p989 : m.q 935 < 1 := Classical.byContradiction (fun tmp => c325510 m tmp)
  exact c2134 m p989 p1002

theorem c325532 (m : Model) : ¬ m.q 926 < 1 → False := by
  intro n933
  have n457 : ¬ 1 < m.q 935 := (fun tmp => c325511 m tmp)
  exact c1979 m n933 n457

theorem c325533 (m : Model) : 1 < m.q 926 → False := by
  intro p394
  have n457 : ¬ 1 < m.q 935 := (fun tmp => c325511 m tmp)
  exact c1980 m p394 n457

theorem c325539 (m : Model) : m.v 112 ≤ m.v 286 → False := by
  intro p1125
  have p1117 : m.q 1015 < 1 := Classical.byContradiction (fun tmp => c325512 m tmp)
  exact c2414 m p1117 p1125

theorem c325540 (m : Model) : m.v 115 ≤ m.v 124 → False := by
  intro p1127
  have p1117 : m.q 1015 < 1 := Classical.byContradiction (fun tmp => c325512 m tmp)
  exact c2418 m p1117 p1127

theorem c325542 (m : Model) : m.v 112 ≤ m.v 115 → False := by
  intro p1131
  have p1117 : m.q 1015 < 1 := Classical.byContradiction (fun tmp => c325512 m tmp)
  exact c2426 m p1117 p1131

theorem c325543 (m : Model) : ¬ m.v 287 ≤ m.v 44 → False := by
  intro n615
  have n616 : ¬ m.v 44 ≤ m.v 287 := (fun tmp => c325515 m tmp)
  exact neg_total n616 n615

theorem c325555 (m : Model) : m.v 21 ≤ m.v 287 → False := by
  intro p3229
  have n620 : ¬ m.v 31 ≤ m.v 287 := (fun tmp => c325517 m tmp)
  exact c281866 m p3229 n620

theorem c325556 (m : Model) : m.v 22 ≤ m.v 287 → False := by
  intro p3045
  have n620 : ¬ m.v 31 ≤ m.v 287 := (fun tmp => c325517 m tmp)
  exact c281904 m p3045 n620

theorem c325558 (m : Model) : ¬ m.v 44 ≤ m.v 35 → False := by
  intro n621
  have n622 : ¬ m.v 35 ≤ m.v 44 := (fun tmp => c325518 m tmp)
  exact neg_total n622 n621

theorem c325562 (m : Model) : ¬ m.v 44 ≤ m.v 31 → False := by
  intro n623
  have n624 : ¬ m.v 31 ≤ m.v 44 := (fun tmp => c325519 m tmp)
  exact neg_total n624 n623

theorem c325566 (m : Model) : m.v 21 ≤ m.v 44 → False := by
  intro p6217
  have n624 : ¬ m.v 31 ≤ m.v 44 := (fun tmp => c325519 m tmp)
  exact c281848 m p6217 n624

theorem c325569 (m : Model) : ¬ m.v 35 ≤ m.v 31 → False := by
  intro n625
  have n626 : ¬ m.v 31 ≤ m.v 35 := (fun tmp => c325520 m tmp)
  exact neg_total n626 n625

theorem c325573 (m : Model) : m.v 21 ≤ m.v 35 → False := by
  intro p404
  have n626 : ¬ m.v 31 ≤ m.v 35 := (fun tmp => c325520 m tmp)
  exact c281845 m p404 n626

theorem c325574 (m : Model) : m.v 22 ≤ m.v 35 → False := by
  intro p6232
  have n626 : ¬ m.v 31 ≤ m.v 35 := (fun tmp => c325520 m tmp)
  exact c281882 m p6232 n626

theorem c325575 (m : Model) : m.q 206 = 1 → False := by
  intro p456
  have p455 : m.q 206 < 1 := Classical.byContradiction (fun tmp => c325521 m tmp)
  exact c954 m p455 p456

theorem c325576 (m : Model) : m.v 44 ≤ m.v 206 → False := by
  intro p460
  have p455 : m.q 206 < 1 := Classical.byContradiction (fun tmp => c325521 m tmp)
  exact c962 m p455 p460

theorem c325577 (m : Model) : m.v 26 ≤ m.v 206 → False := by
  intro p462
  have p455 : m.q 206 < 1 := Classical.byContradiction (fun tmp => c325521 m tmp)
  exact c966 m p455 p462

theorem c325579 (m : Model) : m.v 26 ≤ m.v 44 → False := by
  intro p466
  have p455 : m.q 206 < 1 := Classical.byContradiction (fun tmp => c325521 m tmp)
  exact c974 m p455 p466

theorem c325581 (m : Model) : ¬ m.q 125 < 1 → False := by
  intro n223
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c325522 m tmp)
  exact c459 m n223 n225

theorem c325583 (m : Model) : ¬ m.q 197 < 1 → False := by
  intro n392
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c325522 m tmp)
  exact c819 m n392 n225

theorem c325584 (m : Model) : 1 < m.q 197 → False := by
  intro p162
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c325522 m tmp)
  exact c820 m p162 n225

theorem c325585 (m : Model) : ¬ m.q 205 < 1 → False := by
  intro n439
  have n225 : ¬ 1 < m.q 206 := (fun tmp => c325522 m tmp)
  exact c925 m n439 n225

theorem c325587 (m : Model) : m.q 286 = 1 → False := by
  intro p598
  have p597 : m.q 286 < 1 := Classical.byContradiction (fun tmp => c325523 m tmp)
  exact c1258 m p597 p598

theorem c325590 (m : Model) : m.v 34 ≤ m.v 43 → False := by
  intro p607
  have p597 : m.q 286 < 1 := Classical.byContradiction (fun tmp => c325523 m tmp)
  exact c1278 m p597 p607

theorem c325591 (m : Model) : m.v 31 ≤ m.v 34 → False := by
  intro p611
  have p597 : m.q 286 < 1 := Classical.byContradiction (fun tmp => c325523 m tmp)
  exact c1286 m p597 p611

theorem c325592 (m : Model) : ¬ m.v 206 ≤ m.v 125 → False := by
  intro n991
  have n992 : ¬ m.v 125 ≤ m.v 206 := (fun tmp => c325526 m tmp)
  exact neg_total n992 n991

theorem c325597 (m : Model) : ¬ m.v 206 ≤ m.v 107 → False := by
  intro n993
  have n994 : ¬ m.v 107 ≤ m.v 206 := (fun tmp => c325527 m tmp)
  exact neg_total n994 n993

theorem c325604 (m : Model) : m.v 21 ≤ m.v 206 → False := by
  intro p3689
  have n996 : ¬ m.v 103 ≤ m.v 206 := (fun tmp => c325528 m tmp)
  exact c285436 m p3689 n996

theorem c325605 (m : Model) : m.v 102 ≤ m.v 206 → False := by
  intro p5299
  have n996 : ¬ m.v 103 ≤ m.v 206 := (fun tmp => c325528 m tmp)
  exact c285541 m p5299 n996

theorem c325607 (m : Model) : ¬ m.v 125 ≤ m.v 107 → False := by
  intro n997
  have n998 : ¬ m.v 107 ≤ m.v 125 := (fun tmp => c325529 m tmp)
  exact neg_total n998 n997

theorem c325611 (m : Model) : ¬ m.v 125 ≤ m.v 103 → False := by
  intro n999
  have n1000 : ¬ m.v 103 ≤ m.v 125 := (fun tmp => c325530 m tmp)
  exact neg_total n1000 n999

theorem c325616 (m : Model) : m.v 102 ≤ m.v 125 → False := by
  intro p6219
  have n1000 : ¬ m.v 103 ≤ m.v 125 := (fun tmp => c325530 m tmp)
  exact c285529 m p6219 n1000

theorem c325618 (m : Model) : ¬ m.v 107 ≤ m.v 103 → False := by
  intro n1001
  have n1002 : ¬ m.v 103 ≤ m.v 107 := (fun tmp => c325531 m tmp)
  exact neg_total n1002 n1001

theorem c325625 (m : Model) : m.q 926 = 1 → False := by
  intro p934
  have p933 : m.q 926 < 1 := Classical.byContradiction (fun tmp => c325532 m tmp)
  exact c1978 m p933 p934

theorem c325626 (m : Model) : m.v 116 ≤ m.v 197 → False := by
  intro p936
  have p933 : m.q 926 < 1 := Classical.byContradiction (fun tmp => c325532 m tmp)
  exact c1982 m p933 p936

theorem c325627 (m : Model) : m.v 107 ≤ m.v 197 → False := by
  intro p938
  have p933 : m.q 926 < 1 := Classical.byContradiction (fun tmp => c325532 m tmp)
  exact c1986 m p933 p938

theorem c325629 (m : Model) : m.v 107 ≤ m.v 116 → False := by
  intro p942
  have p933 : m.q 926 < 1 := Classical.byContradiction (fun tmp => c325532 m tmp)
  exact c1994 m p933 p942

theorem c325631 (m : Model) : ¬ m.q 925 < 1 → False := by
  intro n919
  have n394 : ¬ 1 < m.q 926 := (fun tmp => c325533 m tmp)
  exact c1949 m n919 n394

theorem c325648 (m : Model) : m.v 21 ≤ m.v 286 → False := by
  intro p3183
  have n1125 : ¬ m.v 112 ≤ m.v 286 := (fun tmp => c325539 m tmp)
  exact c286777 m p3183 n1125

theorem c325649 (m : Model) : m.v 22 ≤ m.v 286 → False := by
  intro p2999
  have n1125 : ¬ m.v 112 ≤ m.v 286 := (fun tmp => c325539 m tmp)
  exact c286808 m p2999 n1125

theorem c325652 (m : Model) : ¬ m.v 124 ≤ m.v 115 → False := by
  intro n1126
  have n1127 : ¬ m.v 115 ≤ m.v 124 := (fun tmp => c325540 m tmp)
  exact neg_total n1127 n1126

theorem c325662 (m : Model) : ¬ m.v 115 ≤ m.v 112 → False := by
  intro n1130
  have n1131 : ¬ m.v 112 ≤ m.v 115 := (fun tmp => c325542 m tmp)
  exact neg_total n1131 n1130

theorem c325671 (m : Model) : m.v 26 ≤ m.v 287 → False := by
  intro p2867
  have p615 : m.v 287 ≤ m.v 44 := Classical.byContradiction (fun tmp => c325543 m tmp)
  have n466 : ¬ m.v 26 ≤ m.v 44 := (fun tmp => c325579 m tmp)
  exact neg_trans p2867 p615 n466

theorem c325673 (m : Model) : ¬ m.v 287 ≤ m.v 62 → False := by
  intro n3635
  have p615 : m.v 287 ≤ m.v 44 := Classical.byContradiction (fun tmp => c325543 m tmp)
  have p795 : m.v 44 ≤ m.v 62 := Classical.byContradiction (fun tmp => c325317 m tmp)
  exact neg_trans p615 p795 n3635

theorem c325693 (m : Model) : m.v 21 = m.v 287 → False := by
  intro p3237
  have n3229 : ¬ m.v 21 ≤ m.v 287 := (fun tmp => c325555 m tmp)
  exact neg_eq_left p3237 n3229

theorem c325694 (m : Model) : m.v 22 = m.v 287 → False := by
  intro p3053
  have n3045 : ¬ m.v 22 ≤ m.v 287 := (fun tmp => c325556 m tmp)
  exact neg_eq_left p3053 n3045

theorem c325695 (m : Model) : m.v 35 ≤ m.v 206 → False := by
  intro p2882
  have p621 : m.v 44 ≤ m.v 35 := Classical.byContradiction (fun tmp => c325558 m tmp)
  have n460 : ¬ m.v 44 ≤ m.v 206 := (fun tmp => c325576 m tmp)
  exact neg_trans p621 p2882 n460

theorem c325698 (m : Model) : ¬ m.v 43 ≤ m.v 35 → False := by
  intro n7260
  have p621 : m.v 44 ≤ m.v 35 := Classical.byContradiction (fun tmp => c325558 m tmp)
  have p815 : m.v 43 ≤ m.v 44 := Classical.byContradiction (fun tmp => c325459 m tmp)
  exact neg_trans p815 p621 n7260

theorem c325707 (m : Model) : m.v 31 ≤ m.v 206 → False := by
  intro p3060
  have p623 : m.v 44 ≤ m.v 31 := Classical.byContradiction (fun tmp => c325562 m tmp)
  have n460 : ¬ m.v 44 ≤ m.v 206 := (fun tmp => c325576 m tmp)
  exact neg_trans p623 p3060 n460

theorem c325715 (m : Model) : m.v 21 = m.v 44 → False := by
  intro p6216
  have n6217 : ¬ m.v 21 ≤ m.v 44 := (fun tmp => c325566 m tmp)
  exact neg_eq_left p6216 n6217

theorem c325716 (m : Model) : m.v 21 ≤ m.v 43 → False := by
  intro p6171
  have n6217 : ¬ m.v 21 ≤ m.v 44 := (fun tmp => c325566 m tmp)
  have p815 : m.v 43 ≤ m.v 44 := Classical.byContradiction (fun tmp => c325459 m tmp)
  exact neg_trans p6171 p815 n6217

theorem c325722 (m : Model) : ¬ m.v 35 ≤ m.v 22 → False := by
  intro n6233
  have p625 : m.v 35 ≤ m.v 31 := Classical.byContradiction (fun tmp => c325569 m tmp)
  exact c283052 m p625 n6233

theorem c325726 (m : Model) : m.q 197 = 1 → False := by
  intro p393
  have n404 : ¬ m.v 21 ≤ m.v 35 := (fun tmp => c325573 m tmp)
  exact c839 m p393 n404

theorem c325727 (m : Model) : m.v 22 = m.v 35 → False := by
  intro p6231
  have n6232 : ¬ m.v 22 ≤ m.v 35 := (fun tmp => c325574 m tmp)
  exact neg_eq_left p6231 n6232

theorem c325728 (m : Model) : ¬ m.v 206 ≤ m.v 44 → False := by
  intro n459
  have n460 : ¬ m.v 44 ≤ m.v 206 := (fun tmp => c325576 m tmp)
  exact neg_total n460 n459

theorem c325733 (m : Model) : ¬ m.v 206 ≤ m.v 26 → False := by
  intro n461
  have n462 : ¬ m.v 26 ≤ m.v 206 := (fun tmp => c325577 m tmp)
  exact neg_total n462 n461

theorem c325739 (m : Model) : ¬ m.v 44 ≤ m.v 26 → False := by
  intro n465
  have n466 : ¬ m.v 26 ≤ m.v 44 := (fun tmp => c325579 m tmp)
  exact neg_total n466 n465

theorem c325750 (m : Model) : m.v 17 ≤ m.v 44 → False := by
  intro p234
  have p223 : m.q 125 < 1 := Classical.byContradiction (fun tmp => c325581 m tmp)
  exact c476 m p223 p234

theorem c325756 (m : Model) : m.v 35 ≤ m.v 197 → False := by
  intro p396
  have p392 : m.q 197 < 1 := Classical.byContradiction (fun tmp => c325583 m tmp)
  exact c822 m p392 p396

theorem c325760 (m : Model) : ¬ m.q 196 < 1 → False := by
  intro n377
  have n162 : ¬ 1 < m.q 197 := (fun tmp => c325584 m tmp)
  exact c787 m n377 n162

theorem c325762 (m : Model) : m.q 205 = 1 → False := by
  intro p440
  have p439 : m.q 205 < 1 := Classical.byContradiction (fun tmp => c325585 m tmp)
  exact c918 m p439 p440

theorem c325765 (m : Model) : m.v 25 ≤ m.v 43 → False := by
  intro p450
  have p439 : m.q 205 < 1 := Classical.byContradiction (fun tmp => c325585 m tmp)
  exact c940 m p439 p450

theorem c325773 (m : Model) : ¬ m.v 43 ≤ m.v 34 → False := by
  intro n606
  have n607 : ¬ m.v 34 ≤ m.v 43 := (fun tmp => c325590 m tmp)
  exact neg_total n607 n606

theorem c325775 (m : Model) : m.v 34 ≤ m.v 42 → False := by
  intro p7167
  have n607 : ¬ m.v 34 ≤ m.v 43 := (fun tmp => c325590 m tmp)
  have p783 : m.v 42 ≤ m.v 43 := Classical.byContradiction (fun tmp => c325134 m tmp)
  exact neg_trans p7167 p783 n607

theorem c325776 (m : Model) : ¬ m.v 34 ≤ m.v 31 → False := by
  intro n610
  have n611 : ¬ m.v 31 ≤ m.v 34 := (fun tmp => c325591 m tmp)
  exact neg_total n611 n610

theorem c325781 (m : Model) : m.v 22 ≤ m.v 34 → False := by
  intro p6186
  have n611 : ¬ m.v 31 ≤ m.v 34 := (fun tmp => c325591 m tmp)
  exact c281881 m p6186 n611

theorem c325783 (m : Model) : ¬ m.v 206 ≤ m.v 143 → False := by
  intro n4785
  have p991 : m.v 206 ≤ m.v 125 := Classical.byContradiction (fun tmp => c325592 m tmp)
  exact c318117 m n4785 p991

theorem c325793 (m : Model) : ¬ m.v 204 ≤ m.v 107 → False := by
  intro n5837
  have p993 : m.v 206 ≤ m.v 107 := Classical.byContradiction (fun tmp => c325597 m tmp)
  exact c317175 m p993 n5837

theorem c325807 (m : Model) : m.v 21 = m.v 206 → False := by
  intro p3697
  have n3689 : ¬ m.v 21 ≤ m.v 206 := (fun tmp => c325604 m tmp)
  exact neg_eq_left p3697 n3689

theorem c325808 (m : Model) : m.v 21 ≤ m.v 205 → False := by
  intro p3643
  have n3689 : ¬ m.v 21 ≤ m.v 206 := (fun tmp => c325604 m tmp)
  exact c307188 m p3643 n3689

theorem c325809 (m : Model) : m.v 102 = m.v 206 → False := by
  intro p5307
  have n5299 : ¬ m.v 102 ≤ m.v 206 := (fun tmp => c325605 m tmp)
  exact neg_eq_left p5307 n5299

theorem c325821 (m : Model) : ¬ m.v 125 ≤ m.v 102 → False := by
  intro n6220
  have p999 : m.v 125 ≤ m.v 103 := Classical.byContradiction (fun tmp => c325611 m tmp)
  exact c289094 m p999 n6220

theorem c325826 (m : Model) : m.v 102 = m.v 125 → False := by
  intro p6227
  have n6219 : ¬ m.v 102 ≤ m.v 125 := (fun tmp => c325616 m tmp)
  exact neg_eq_left p6227 n6219

theorem c325833 (m : Model) : m.v 103 ≤ m.v 116 → False := by
  intro p6234
  have p1001 : m.v 107 ≤ m.v 103 := Classical.byContradiction (fun tmp => c325618 m tmp)
  have n942 : ¬ m.v 107 ≤ m.v 116 := (fun tmp => c325629 m tmp)
  exact neg_trans p1001 p6234 n942

theorem c325834 (m : Model) : m.v 103 ≤ m.v 197 → False := by
  intro p5314
  have p1001 : m.v 107 ≤ m.v 103 := Classical.byContradiction (fun tmp => c325618 m tmp)
  have n938 : ¬ m.v 107 ≤ m.v 197 := (fun tmp => c325627 m tmp)
  exact neg_trans p1001 p5314 n938

theorem c325840 (m : Model) : ¬ m.v 197 ≤ m.v 116 → False := by
  intro n935
  have n936 : ¬ m.v 116 ≤ m.v 197 := (fun tmp => c325626 m tmp)
  exact neg_total n936 n935

theorem c325851 (m : Model) : m.v 115 ≤ m.v 196 → False := by
  intro p922
  have p919 : m.q 925 < 1 := Classical.byContradiction (fun tmp => c325631 m tmp)
  exact c1952 m p919 p922

theorem c325891 (m : Model) : m.v 21 = m.v 286 → False := by
  intro p3191
  have n3183 : ¬ m.v 21 ≤ m.v 286 := (fun tmp => c325648 m tmp)
  exact neg_eq_left p3191 n3183

theorem c325892 (m : Model) : m.v 22 = m.v 286 → False := by
  intro p3007
  have n2999 : ¬ m.v 22 ≤ m.v 286 := (fun tmp => c325649 m tmp)
  exact neg_eq_left p3007 n2999

theorem c325922 (m : Model) : m.v 112 ≤ m.v 196 → False := by
  intro p4808
  have p1130 : m.v 115 ≤ m.v 112 := Classical.byContradiction (fun tmp => c325662 m tmp)
  have n922 : ¬ m.v 115 ≤ m.v 196 := (fun tmp => c325851 m tmp)
  exact neg_trans p1130 p4808 n922

theorem c325930 (m : Model) : m.v 26 = m.v 287 → False := by
  intro p2872
  have n2867 : ¬ m.v 26 ≤ m.v 287 := (fun tmp => c325671 m tmp)
  exact neg_eq_left p2872 n2867

theorem c325931 (m : Model) : ¬ m.v 287 ≤ m.v 26 → False := by
  intro n2868
  have n2867 : ¬ m.v 26 ≤ m.v 287 := (fun tmp => c325671 m tmp)
  exact neg_total n2867 n2868

theorem c325935 (m : Model) : m.v 35 = m.v 206 → False := by
  intro p2887
  have n2882 : ¬ m.v 35 ≤ m.v 206 := (fun tmp => c325695 m tmp)
  exact neg_eq_left p2887 n2882

theorem c325936 (m : Model) : ¬ m.v 206 ≤ m.v 35 → False := by
  intro n2883
  have n2882 : ¬ m.v 35 ≤ m.v 206 := (fun tmp => c325695 m tmp)
  exact neg_total n2882 n2883

theorem c325942 (m : Model) : m.v 31 = m.v 206 → False := by
  intro p3068
  have n3060 : ¬ m.v 31 ≤ m.v 206 := (fun tmp => c325707 m tmp)
  exact neg_eq_left p3068 n3060

theorem c325944 (m : Model) : m.v 31 ≤ m.v 205 → False := by
  intro p3014
  have n3060 : ¬ m.v 31 ≤ m.v 206 := (fun tmp => c325707 m tmp)
  exact c308406 m p3014 n3060

theorem c325947 (m : Model) : m.v 21 = m.v 43 → False := by
  intro p6170
  have n6171 : ¬ m.v 21 ≤ m.v 43 := (fun tmp => c325716 m tmp)
  exact neg_eq_left p6170 n6171

theorem c325948 (m : Model) : m.v 22 ≤ m.v 197 → False := by
  intro p3704
  have p6233 : m.v 35 ≤ m.v 22 := Classical.byContradiction (fun tmp => c325722 m tmp)
  have n396 : ¬ m.v 35 ≤ m.v 197 := (fun tmp => c325756 m tmp)
  exact neg_trans p6233 p3704 n396

theorem c325989 (m : Model) : ¬ m.v 44 ≤ m.v 17 → False := by
  intro n233
  have n234 : ¬ m.v 17 ≤ m.v 44 := (fun tmp => c325750 m tmp)
  exact neg_total n234 n233

theorem c326009 (m : Model) : m.v 31 ≤ m.v 197 → False := by
  intro p3244
  have n396 : ¬ m.v 35 ≤ m.v 197 := (fun tmp => c325756 m tmp)
  have p625 : m.v 35 ≤ m.v 31 := Classical.byContradiction (fun tmp => c325569 m tmp)
  exact neg_trans p625 p3244 n396

theorem c326013 (m : Model) : m.q 196 = 1 → False := by
  intro p378
  have p377 : m.q 196 < 1 := Classical.byContradiction (fun tmp => c325760 m tmp)
  exact c782 m p377 p378

theorem c326014 (m : Model) : m.v 34 ≤ m.v 196 → False := by
  intro p381
  have p377 : m.q 196 < 1 := Classical.byContradiction (fun tmp => c325760 m tmp)
  exact c790 m p377 p381

theorem c326027 (m : Model) : m.v 25 ≤ m.v 42 → False := by
  intro p6707
  have n450 : ¬ m.v 25 ≤ m.v 43 := (fun tmp => c325765 m tmp)
  have p783 : m.v 42 ≤ m.v 43 := Classical.byContradiction (fun tmp => c325134 m tmp)
  exact neg_trans p6707 p783 n450

theorem c326046 (m : Model) : ¬ m.v 41 ≤ m.v 34 → False := by
  intro n7076
  have p606 : m.v 43 ≤ m.v 34 := Classical.byContradiction (fun tmp => c325773 m tmp)
  have p752 : m.v 41 ≤ m.v 43 := Classical.byContradiction (fun tmp => c324988 m tmp)
  exact neg_trans p752 p606 n7076

theorem c326055 (m : Model) : m.v 31 ≤ m.v 196 → False := by
  intro p3198
  have p610 : m.v 34 ≤ m.v 31 := Classical.byContradiction (fun tmp => c325776 m tmp)
  have n381 : ¬ m.v 34 ≤ m.v 196 := (fun tmp => c326014 m tmp)
  exact neg_trans p610 p3198 n381

theorem c326058 (m : Model) : m.v 22 = m.v 34 → False := by
  intro p6185
  have n6186 : ¬ m.v 22 ≤ m.v 34 := (fun tmp => c325781 m tmp)
  exact neg_eq_left p6185 n6186

theorem c326070 (m : Model) : m.v 21 = m.v 205 → False := by
  intro p3651
  have n3643 : ¬ m.v 21 ≤ m.v 205 := (fun tmp => c325808 m tmp)
  exact neg_eq_left p3651 n3643

theorem c326081 (m : Model) : m.v 103 = m.v 116 → False := by
  intro p6242
  have n6234 : ¬ m.v 103 ≤ m.v 116 := (fun tmp => c325833 m tmp)
  exact neg_eq_left p6242 n6234

theorem c326083 (m : Model) : m.v 103 = m.v 197 → False := by
  intro p5322
  have n5314 : ¬ m.v 103 ≤ m.v 197 := (fun tmp => c325834 m tmp)
  exact neg_eq_left p5322 n5314

theorem c326128 (m : Model) : m.v 22 ≤ m.v 196 → False := by
  intro p3658
  have n4808 : ¬ m.v 112 ≤ m.v 196 := (fun tmp => c325922 m tmp)
  exact c286802 m p3658 n4808

theorem c326129 (m : Model) : m.v 25 = m.v 286 → False := by
  intro p2871
  have p2868 : m.v 287 ≤ m.v 26 := Classical.byContradiction (fun tmp => c325931 m tmp)
  exact c7133 m p2871 p2868

theorem c326130 (m : Model) : m.v 34 = m.v 205 → False := by
  intro p2886
  have p2883 : m.v 206 ≤ m.v 35 := Classical.byContradiction (fun tmp => c325936 m tmp)
  exact c7173 m p2886 p2883

theorem c326131 (m : Model) : m.v 31 = m.v 205 → False := by
  intro p3022
  have n3014 : ¬ m.v 31 ≤ m.v 205 := (fun tmp => c325944 m tmp)
  exact neg_eq_left p3022 n3014

theorem c326132 (m : Model) : m.v 22 = m.v 197 → False := by
  intro p3712
  have n3704 : ¬ m.v 22 ≤ m.v 197 := (fun tmp => c325948 m tmp)
  exact neg_eq_left p3712 n3704

theorem c326155 (m : Model) : ¬ m.v 41 ≤ m.v 17 → False := by
  intro n5742
  have p233 : m.v 44 ≤ m.v 17 := Classical.byContradiction (fun tmp => c325989 m tmp)
  have p767 : m.v 41 ≤ m.v 44 := Classical.byContradiction (fun tmp => c325154 m tmp)
  exact neg_trans p767 p233 n5742

theorem c326190 (m : Model) : m.v 31 = m.v 197 → False := by
  intro p3252
  have n3244 : ¬ m.v 31 ≤ m.v 197 := (fun tmp => c326009 m tmp)
  exact neg_eq_left p3252 n3244

theorem c326221 (m : Model) : m.v 31 = m.v 196 → False := by
  intro p3206
  have n3198 : ¬ m.v 31 ≤ m.v 196 := (fun tmp => c326055 m tmp)
  exact neg_eq_left p3206 n3198

theorem c326229 (m : Model) : m.v 22 = m.v 196 → False := by
  intro p3666
  have n3658 : ¬ m.v 22 ≤ m.v 196 := (fun tmp => c326128 m tmp)
  exact neg_eq_left p3666 n3658

theorem c326230 (m : Model) : m.v 42 ≤ m.v 195 → False := by
  intro p2894
  have n5222 : ¬ m.v 103 ≤ m.v 195 := (fun tmp => c324843 m tmp)
  have n908 : ¬ m.v 114 ≤ m.v 195 := (fun tmp => c324750 m tmp)
  have n910 : ¬ m.v 105 ≤ m.v 195 := (fun tmp => c324751 m tmp)
  have n4762 : ¬ m.v 112 ≤ m.v 195 := (fun tmp => c325286 m tmp)
  have p585 : m.v 285 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324694 m tmp)
  have n584 : ¬ 1 < m.q 1014 := (fun tmp => c324662 m tmp)
  have p737 : m.v 41 ≤ m.v 42 := Classical.byContradiction (fun tmp => c324667 m tmp)
  have n614 : ¬ 1 < m.q 1016 := (fun tmp => c325507 m tmp)
  have n1103 : ¬ m.q 1014 = 1 := (fun tmp => c324857 m tmp)
  have n5219 : ¬ m.v 13 = m.v 33 := (fun tmp => c324795 m tmp)
  have n5204 : ¬ m.v 12 = m.v 42 := (fun tmp => c324785 m tmp)
  have n2470 : ¬ m.v 31 = m.v 114 := (fun tmp => c324800 m tmp)
  have n3609 : ¬ m.v 13 = m.v 114 := (fun tmp => c324879 m tmp)
  have n3594 : ¬ m.v 12 = m.v 123 := (fun tmp => c324828 m tmp)
  have n2286 : ¬ m.v 31 = m.v 123 := (fun tmp => c325001 m tmp)
  have n2271 : ¬ m.v 13 = m.v 285 := (fun tmp => c324774 m tmp)
  have n2455 : ¬ m.v 12 = m.v 285 := (fun tmp => c324769 m tmp)
  have n2195 : ¬ m.v 33 = m.v 123 := (fun tmp => c325000 m tmp)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c324668 m tmp)
  have n2180 : ¬ m.v 15 = m.v 285 := (fun tmp => c324770 m tmp)
  have n4759 : ¬ m.v 13 = m.v 24 := (fun tmp => c324884 m tmp)
  have n4744 : ¬ m.v 11 = m.v 42 := (fun tmp => c324784 m tmp)
  have n3149 : ¬ m.v 13 = m.v 105 := (fun tmp => c324839 m tmp)
  have n3134 : ¬ m.v 11 = m.v 123 := (fun tmp => c324827 m tmp)
  have n2459 : ¬ m.v 22 = m.v 105 := (fun tmp => c324840 m tmp)
  have n2444 : ¬ m.v 11 = m.v 204 := (fun tmp => c324816 m tmp)
  have n1965 : ¬ m.v 24 = m.v 123 := (fun tmp => c324829 m tmp)
  have n2056 : ¬ m.v 22 = m.v 123 := (fun tmp => c324833 m tmp)
  have n2041 : ¬ m.v 13 = m.v 204 := (fun tmp => c324821 m tmp)
  have n1950 : ¬ m.v 15 = m.v 204 := (fun tmp => c324818 m tmp)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c324718 m tmp)
  have n192 : ¬ m.q 123 = 1 := (fun tmp => c324786 m tmp)
  have n962 : ¬ m.q 933 = 1 := (fun tmp => c324677 m tmp)
  have n2065 : ¬ m.v 103 ≤ m.v 42 := (fun tmp => neg_trans tmp p2894 n5222)
  have n2205 : ¬ m.v 114 ≤ m.v 42 := (fun tmp => neg_trans tmp p2894 n908)
  have n1975 : ¬ m.v 105 ≤ m.v 42 := (fun tmp => neg_trans tmp p2894 n910)
  have n2295 : ¬ m.v 112 ≤ m.v 42 := (fun tmp => neg_trans tmp p2894 n4762)
  have n2985 : ¬ m.v 193 ≤ m.v 42 := (fun tmp => c324603 m p2894 tmp p585)
  have n2072 : ¬ m.v 42 = m.v 103 := (fun tmp => neg_eq_right tmp n2065)
  have n2211 : ¬ m.v 42 = m.v 114 := (fun tmp => neg_eq_right tmp n2205)
  have n1981 : ¬ m.v 42 = m.v 105 := (fun tmp => neg_eq_right tmp n1975)
  have n2302 : ¬ m.v 42 = m.v 112 := (fun tmp => neg_eq_right tmp n2295)
  have p2984 : m.v 42 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_total tmp n2985)
  have p2938 : m.v 41 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_trans p737 p2984 tmp)
  have p4590 : m.v 15 = m.v 21 := Classical.byContradiction (fun tmp => c324606 m p2938 p737 n2211 tmp n2302 n614 n584 n1103)
  have p4592 : m.v 21 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_eq_right p4590 tmp)
  have n4775 : ¬ m.v 15 ≤ m.v 22 := (fun tmp => c279954 m p4592 tmp)
  have n5235 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c279956 m p4592 tmp)
  have n3165 : ¬ m.v 15 ≤ m.v 103 := (fun tmp => c307026 m p4592 tmp)
  have n3625 : ¬ m.v 15 ≤ m.v 112 := (fun tmp => c307028 m p4592 tmp)
  have n4774 : ¬ m.v 15 = m.v 22 := (fun tmp => neg_eq_left tmp n4775)
  have n5234 : ¬ m.v 15 = m.v 31 := (fun tmp => neg_eq_left tmp n5235)
  have n3164 : ¬ m.v 15 = m.v 103 := (fun tmp => neg_eq_left tmp n3165)
  have n3624 : ¬ m.v 15 = m.v 112 := (fun tmp => neg_eq_left tmp n3625)
  have p2486 : m.v 33 = m.v 112 := Classical.byContradiction (fun tmp => c305367 m n5234 tmp n192 n2302 n3624 n2180 n2211 n583 n2195 n2455 n2271 n2286 n3594 n3609 n2470 n5204 n5219 n1103)
  have p2474 : m.v 24 = m.v 103 := Classical.byContradiction (fun tmp => c305362 m tmp n3164 n962 n192 n424 n1950 n2041 n2056 n1965 n2444 n2459 n1981 n3134 n3149 n4774 n4744 n4759 n2072)
  exact c5980 m p2474 p2486

theorem c326239 (m : Model) : m.v 143 = m.v 375 → False := by
  intro p5754
  have p5742 : m.v 41 ≤ m.v 17 := Classical.byContradiction (fun tmp => c326155 m tmp)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c325022 m tmp)
  have n5876 : ¬ m.v 133 = m.v 377 := (fun tmp => c325244 m tmp)
  have n7576 : ¬ m.v 124 = m.v 134 := (fun tmp => c325253 m tmp)
  have n1283 : ¬ m.q 1114 = 1 := (fun tmp => c325014 m tmp)
  have n5861 : ¬ m.v 122 = m.v 476 := (fun tmp => c325069 m tmp)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c324900 m tmp)
  have n5999 : ¬ m.v 122 = m.v 395 := (fun tmp => c325066 m tmp)
  have n7561 : ¬ m.v 122 = m.v 152 := (fun tmp => c325083 m tmp)
  have n6014 : ¬ m.v 124 = m.v 377 := (fun tmp => c325248 m tmp)
  have n1336 : ¬ m.v 142 ≤ m.v 133 := (fun tmp => c325227 m tmp)
  exact c305195 m p5754 n7576 n6014 n5876 n1336 n1283 n5861 n1253 n5999 n7561 p5742 n1268

theorem c326273 (m : Model) : m.v 42 = m.v 195 → False := by
  intro p2901
  have n2894 : ¬ m.v 42 ≤ m.v 195 := (fun tmp => c326230 m tmp)
  exact neg_eq_left p2901 n2894

theorem c326274 (m : Model) : ¬ m.v 195 ≤ m.v 42 → False := by
  intro n2895
  have n2894 : ¬ m.v 42 ≤ m.v 195 := (fun tmp => c326230 m tmp)
  exact neg_total n2894 n2895

theorem c326279 (m : Model) : m.v 386 ≤ m.v 195 → False := by
  intro p6224
  have n2894 : ¬ m.v 42 ≤ m.v 195 := (fun tmp => c326230 m tmp)
  have p793 : m.v 42 ≤ m.v 386 := Classical.byContradiction (fun tmp => c325316 m tmp)
  exact neg_trans p793 p6224 n2894

theorem c326294 (m : Model) : ¬ m.v 195 ≤ m.v 51 → False := by
  intro n2941
  have p2895 : m.v 195 ≤ m.v 42 := Classical.byContradiction (fun tmp => c326274 m tmp)
  have n723 : ¬ m.q 375 < 1 := (fun tmp => c324685 m tmp)
  exact c324595 m n2941 n723 p2895

theorem c326306 (m : Model) : m.v 195 = m.v 386 → False := by
  intro p6229
  have n6224 : ¬ m.v 386 ≤ m.v 195 := (fun tmp => c326279 m tmp)
  exact neg_eq_right p6229 n6224

theorem c326316 (m : Model) : m.v 134 = m.v 375 → False := by
  intro p5846
  have p5837 : m.v 204 ≤ m.v 107 := Classical.byContradiction (fun tmp => c325793 m tmp)
  have n1276 : ¬ m.v 134 ≤ m.v 125 := (fun tmp => c325025 m tmp)
  have n1283 : ¬ m.q 1114 = 1 := (fun tmp => c325014 m tmp)
  have n1328 : ¬ m.q 1195 = 1 := (fun tmp => c325049 m tmp)
  have n5847 : ¬ m.v 152 = m.v 385 := (fun tmp => c16209 m p5846 tmp)
  have n5835 : ¬ m.outer 1115 := (fun tmp => c16184 m p5846 tmp p5837)
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c305199 m tmp n5847 n1328 n1283 n1276)
  exact c16189 m p5846 n5835 p5843

theorem c326318 (m : Model) : m.v 125 = m.v 132 → m.v 287 ≤ m.v 294 → False := by
  intro p7546 p7542
  have n7549 : ¬ m.v 395 = m.v 466 := (fun tmp => c21386 m p7546 tmp)
  have n7537 : ¬ m.outer 3383 := (fun tmp => c21346 m p7546 tmp p7542)
  have n7545 : ¬ m.v 466 ≤ m.v 395 := (fun tmp => c21349 m p7546 n7537 tmp)
  have n7453 : ¬ m.v 466 ≤ m.v 296 := (fun tmp => c302593 m tmp n7545)
  have n7407 : ¬ m.v 466 ≤ m.v 305 := (fun tmp => c302598 m tmp n7545)
  have n7361 : ¬ m.v 466 ≤ m.v 314 := (fun tmp => c302601 m tmp n7545)
  have n7637 : ¬ m.v 466 ≤ m.v 377 := (fun tmp => c302604 m tmp n7545)
  have n7591 : ¬ m.v 466 ≤ m.v 386 := (fun tmp => c302605 m tmp n7545)
  have n7499 : ¬ m.v 467 ≤ m.v 395 := (fun tmp => c302643 m tmp n7545)
  have n7457 : ¬ m.v 296 = m.v 466 := (fun tmp => neg_eq_right tmp n7453)
  have n7411 : ¬ m.v 305 = m.v 466 := (fun tmp => neg_eq_right tmp n7407)
  have n7365 : ¬ m.v 314 = m.v 466 := (fun tmp => neg_eq_right tmp n7361)
  have n7315 : ¬ m.v 467 ≤ m.v 314 := (fun tmp => c302642 m tmp n7361)
  have n7641 : ¬ m.v 377 = m.v 466 := (fun tmp => neg_eq_right tmp n7637)
  have n7595 : ¬ m.v 386 = m.v 466 := (fun tmp => neg_eq_right tmp n7591)
  have n7503 : ¬ m.v 395 = m.v 467 := (fun tmp => neg_eq_right tmp n7499)
  have n7319 : ¬ m.v 314 = m.v 467 := (fun tmp => neg_eq_right tmp n7315)
  have p7687 : m.v 377 = m.v 385 := Classical.byContradiction (fun tmp => c305438 m n7503 n7595 n7641 tmp n7549)
  have p7686 : m.v 296 = m.v 304 := Classical.byContradiction (fun tmp => c305437 m n7411 n7319 n7365 n7457 tmp)
  exact c21809 m p7686 p7687

theorem c326321 (m : Model) : m.v 287 = m.v 294 → m.v 132 ≤ m.v 125 → False := by
  intro p7548 p7539
  have n7549 : ¬ m.v 395 = m.v 466 := (fun tmp => c21389 m p7548 tmp)
  have n7537 : ¬ m.outer 3383 := (fun tmp => c21364 m p7548 tmp p7539)
  have n7545 : ¬ m.v 466 ≤ m.v 395 := (fun tmp => c21369 m p7548 n7537 tmp)
  have n7453 : ¬ m.v 466 ≤ m.v 296 := (fun tmp => c302593 m tmp n7545)
  have n7407 : ¬ m.v 466 ≤ m.v 305 := (fun tmp => c302598 m tmp n7545)
  have n7361 : ¬ m.v 466 ≤ m.v 314 := (fun tmp => c302601 m tmp n7545)
  have n7637 : ¬ m.v 466 ≤ m.v 377 := (fun tmp => c302604 m tmp n7545)
  have n7591 : ¬ m.v 466 ≤ m.v 386 := (fun tmp => c302605 m tmp n7545)
  have n7499 : ¬ m.v 467 ≤ m.v 395 := (fun tmp => c302643 m tmp n7545)
  have n7457 : ¬ m.v 296 = m.v 466 := (fun tmp => neg_eq_right tmp n7453)
  have n7411 : ¬ m.v 305 = m.v 466 := (fun tmp => neg_eq_right tmp n7407)
  have n7365 : ¬ m.v 314 = m.v 466 := (fun tmp => neg_eq_right tmp n7361)
  have n7315 : ¬ m.v 467 ≤ m.v 314 := (fun tmp => c302642 m tmp n7361)
  have n7641 : ¬ m.v 377 = m.v 466 := (fun tmp => neg_eq_right tmp n7637)
  have n7595 : ¬ m.v 386 = m.v 466 := (fun tmp => neg_eq_right tmp n7591)
  have n7503 : ¬ m.v 395 = m.v 467 := (fun tmp => neg_eq_right tmp n7499)
  have n7319 : ¬ m.v 314 = m.v 467 := (fun tmp => neg_eq_right tmp n7315)
  have p7687 : m.v 377 = m.v 385 := Classical.byContradiction (fun tmp => c305438 m n7503 n7595 n7641 tmp n7549)
  have p7686 : m.v 296 = m.v 304 := Classical.byContradiction (fun tmp => c305437 m n7411 n7319 n7365 n7457 tmp)
  exact c21809 m p7686 p7687

theorem c326322 (m : Model) : ¬ m.v 385 ≤ m.v 152 → False := by
  intro n5843
  have n1276 : ¬ m.v 134 ≤ m.v 125 := (fun tmp => c325025 m tmp)
  have n1283 : ¬ m.q 1114 = 1 := (fun tmp => c325014 m tmp)
  have n1328 : ¬ m.q 1195 = 1 := (fun tmp => c325049 m tmp)
  have n5847 : ¬ m.v 152 = m.v 385 := (fun tmp => neg_eq_right tmp n5843)
  exact c305199 m n5843 n5847 n1328 n1283 n1276

theorem c326325 (m : Model) : ¬ m.v 376 ≤ m.v 152 → False := by
  intro n5751
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  exact c299824 m p5843 n5751

theorem c326328 (m : Model) : m.v 152 ≤ m.v 376 → False := by
  intro p5750
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  exact c300801 m p5843 p5750

theorem c326337 (m : Model) : m.v 152 = m.v 376 → False := by
  intro p5755
  have n5750 : ¬ m.v 152 ≤ m.v 376 := (fun tmp => c326328 m tmp)
  exact neg_eq_left p5755 n5750

theorem c326341 (m : Model) : m.v 314 = m.v 467 → ¬ m.v 386 = m.v 466 → ¬ m.v 377 = m.v 466 → ¬ m.v 143 = m.v 466 → ¬ m.v 134 = m.v 466 → ¬ m.v 152 = m.v 466 → ¬ m.v 314 ≤ m.v 152 → False := by
  intro p7319 n7595 n7641 n6031 n6077 n5985 n1225
  have n1328 : ¬ m.q 1195 = 1 := (fun tmp => c325049 m tmp)
  have p7314 : m.v 314 ≤ m.v 467 := Classical.byContradiction (fun tmp => neg_eq_left p7319 tmp)
  have p7315 : m.v 467 ≤ m.v 314 := Classical.byContradiction (fun tmp => neg_eq_right p7319 tmp)
  have n5935 : ¬ m.v 467 ≤ m.v 152 := (fun tmp => neg_trans p7314 tmp n1225)
  have n7498 : ¬ m.v 395 ≤ m.v 467 := (fun tmp => c302183 m tmp p7315)
  have n5939 : ¬ m.v 152 = m.v 467 := (fun tmp => neg_eq_right tmp n5935)
  have n7503 : ¬ m.v 395 = m.v 467 := (fun tmp => neg_eq_left tmp n7498)
  have n7544 : ¬ m.v 395 ≤ m.v 466 := (fun tmp => c302182 m tmp n7498)
  have p7684 : m.v 134 = m.v 142 := Classical.byContradiction (fun tmp => c305417 m n6077 tmp n1328 n5939 n5985 n6031)
  have n7549 : ¬ m.v 395 = m.v 466 := (fun tmp => neg_eq_left tmp n7544)
  have n7687 : ¬ m.v 377 = m.v 385 := (fun tmp => c21806 m p7684 tmp)
  exact c305438 m n7503 n7595 n7641 n7687 n7549

theorem c326342 (m : Model) : m.v 314 = m.v 466 → m.v 132 ≤ m.v 116 → m.v 287 ≤ m.v 375 → False := by
  intro p7365 p7355 p7358
  have n7353 : ¬ m.outer 2654 := (fun tmp => c20814 m p7365 tmp p7355)
  exact c20819 m p7365 n7353 p7358

theorem c326343 (m : Model) : ¬ m.v 386 = m.v 466 → ¬ m.v 377 = m.v 466 → ¬ m.v 143 = m.v 466 → ¬ m.v 134 = m.v 466 → ¬ m.v 296 = m.v 466 → ¬ m.v 305 = m.v 466 → ¬ m.v 314 = m.v 466 → ¬ m.v 152 = m.v 466 → ¬ m.v 314 ≤ m.v 152 → False := by
  intro n7595 n7641 n6031 n6077 n7457 n7411 n7365 n5985 n1225
  have n1328 : ¬ m.q 1195 = 1 := (fun tmp => c325049 m tmp)
  have n7319 : ¬ m.v 314 = m.v 467 := (fun tmp => c326341 m tmp n7595 n7641 n6031 n6077 n5985 n1225)
  have p7686 : m.v 296 = m.v 304 := Classical.byContradiction (fun tmp => c305437 m n7411 n7319 n7365 n7457 tmp)
  have n7684 : ¬ m.v 134 = m.v 142 := (fun tmp => c21805 m tmp p7686)
  have n7687 : ¬ m.v 377 = m.v 385 := (fun tmp => c21809 m p7686 tmp)
  have p5939 : m.v 152 = m.v 467 := Classical.byContradiction (fun tmp => c305417 m n6077 n7684 n1328 tmp n5985 n6031)
  have p5935 : m.v 467 ≤ m.v 152 := Classical.byContradiction (fun tmp => neg_eq_right p5939 tmp)
  have n7498 : ¬ m.v 395 ≤ m.v 467 := (fun tmp => c323282 m tmp p5935)
  have n7503 : ¬ m.v 395 = m.v 467 := (fun tmp => neg_eq_left tmp n7498)
  have n7544 : ¬ m.v 395 ≤ m.v 466 := (fun tmp => c302182 m tmp n7498)
  have p7549 : m.v 395 = m.v 466 := Classical.byContradiction (fun tmp => c305438 m n7503 n7595 n7641 n7687 tmp)
  exact neg_eq_left p7549 n7544

theorem c326344 (m : Model) : m.v 386 = m.v 466 → m.v 377 ≤ m.v 305 → ¬ m.v 287 = m.v 376 → ¬ m.v 125 = m.v 376 → ¬ m.v 296 ≤ m.v 134 → False := by
  intro p7595 p7039 n7410 n6030 n1180
  have p7260 : m.v 43 ≤ m.v 35 := Classical.byContradiction (fun tmp => c325698 m tmp)
  have n5755 : ¬ m.v 152 = m.v 376 := (fun tmp => c326337 m tmp)
  have n7576 : ¬ m.v 124 = m.v 134 := (fun tmp => c325253 m tmp)
  have n7561 : ¬ m.v 122 = m.v 152 := (fun tmp => c325083 m tmp)
  have n6014 : ¬ m.v 124 = m.v 377 := (fun tmp => c325248 m tmp)
  have n5999 : ¬ m.v 122 = m.v 395 := (fun tmp => c325066 m tmp)
  have n5861 : ¬ m.v 122 = m.v 476 := (fun tmp => c325069 m tmp)
  have n5876 : ¬ m.v 133 = m.v 377 := (fun tmp => c325244 m tmp)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c325022 m tmp)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c324900 m tmp)
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  have n7084 : ¬ m.v 314 ≤ m.v 377 := (fun tmp => c298890 m tmp p7039)
  have n7130 : ¬ m.v 314 ≤ m.v 376 := (fun tmp => c298887 m tmp n7084)
  have n7135 : ¬ m.v 314 = m.v 376 := (fun tmp => neg_eq_left tmp n7130)
  have n7089 : ¬ m.v 314 = m.v 377 := (fun tmp => neg_eq_left tmp n7084)
  have n7592 : ¬ m.v 125 = m.v 133 := (fun tmp => c21526 m tmp p7595)
  have n7594 : ¬ m.v 287 = m.v 295 := (fun tmp => c21529 m tmp p7595)
  have p7272 : m.v 296 = m.v 376 := Classical.byContradiction (fun tmp => c305435 m tmp n7089 n7594 n7135 n7410)
  have p7266 : m.v 296 ≤ m.v 376 := Classical.byContradiction (fun tmp => neg_eq_left p7272 tmp)
  have n7261 : ¬ m.outer 2582 := (fun tmp => c20522 m p7272 tmp p7260)
  have n5887 : ¬ m.v 376 ≤ m.v 134 := (fun tmp => neg_trans p7266 tmp n1180)
  have n7269 : ¬ m.v 385 ≤ m.v 305 := (fun tmp => c20529 m p7272 n7261 tmp)
  have n5892 : ¬ m.v 134 = m.v 376 := (fun tmp => neg_eq_right tmp n5887)
  have n7683 : ¬ m.v 385 ≤ m.v 377 := (fun tmp => neg_trans tmp p7039 n7269)
  have p5709 : m.v 152 = m.v 377 := Classical.byContradiction (fun tmp => c305415 m n5892 n5755 n1253 tmp n1268 n5876 n5861 n5999 n6014 n6030 n7561 n7576 n7592)
  have n5704 : ¬ m.v 152 ≤ m.v 377 := (fun tmp => neg_trans p5843 tmp n7683)
  exact neg_eq_left p5709 n5704

theorem c326345 (m : Model) : m.v 143 = m.v 466 → ¬ m.v 314 = m.v 376 → ¬ m.v 314 = m.v 377 → m.v 143 ≤ m.v 296 → ¬ m.v 287 = m.v 376 → m.v 125 ≤ m.v 376 → m.v 287 ≤ m.v 116 → False := by
  intro p6031 n7135 n7089 p5382 n7410 p6024 p1137
  have p6027 : m.v 466 ≤ m.v 143 := Classical.byContradiction (fun tmp => neg_eq_right p6031 tmp)
  have p6019 : m.outer 1205 := Classical.byContradiction (fun tmp => c16759 m p6031 tmp p6024)
  have p7453 : m.v 466 ≤ m.v 296 := Classical.byContradiction (fun tmp => neg_trans p6027 p5382 tmp)
  have n6023 : ¬ m.v 295 ≤ m.v 116 := (fun tmp => c16756 m p6031 p6019 tmp)
  have n7266 : ¬ m.v 296 ≤ m.v 376 := (fun tmp => c302590 m p7453 tmp)
  have n7589 : ¬ m.v 295 ≤ m.v 287 := (fun tmp => neg_trans tmp p1137 n6023)
  have n7272 : ¬ m.v 296 = m.v 376 := (fun tmp => neg_eq_left tmp n7266)
  have n7594 : ¬ m.v 287 = m.v 295 := (fun tmp => neg_eq_right tmp n7589)
  exact c305435 m n7272 n7089 n7594 n7135 n7410

theorem c326346 (m : Model) : m.v 466 ≤ m.v 134 → ¬ m.v 314 = m.v 376 → ¬ m.v 314 = m.v 377 → ¬ m.v 287 = m.v 376 → m.v 125 = m.v 375 → m.v 287 ≤ m.v 116 → ¬ m.v 296 ≤ m.v 134 → False := by
  intro p6073 n7135 n7089 n7410 p5984 p1137 n1180
  have p5887 : m.v 376 ≤ m.v 134 := Classical.byContradiction (fun tmp => c299929 m p6073 tmp)
  have p5981 : m.v 466 ≤ m.v 152 := Classical.byContradiction (fun tmp => c323432 m tmp p6073)
  have n7266 : ¬ m.v 296 ≤ m.v 376 := (fun tmp => neg_trans tmp p5887 n1180)
  have p5973 : m.outer 1196 := Classical.byContradiction (fun tmp => c16609 m p5984 tmp p5981)
  have n7272 : ¬ m.v 296 = m.v 376 := (fun tmp => neg_eq_left tmp n7266)
  have n5977 : ¬ m.v 294 ≤ m.v 116 := (fun tmp => c16606 m p5984 p5973 tmp)
  have p7594 : m.v 287 = m.v 295 := Classical.byContradiction (fun tmp => c305435 m n7272 n7089 tmp n7135 n7410)
  have n6023 : ¬ m.v 295 ≤ m.v 116 := (fun tmp => c295826 m tmp n5977)
  have p7589 : m.v 295 ≤ m.v 287 := Classical.byContradiction (fun tmp => neg_eq_right p7594 tmp)
  exact neg_trans p7589 p1137 n6023

theorem c326347 (m : Model) : ¬ m.v 305 = m.v 466 → ¬ m.v 296 = m.v 466 → ¬ m.v 134 = m.v 466 → ¬ m.v 143 = m.v 466 → ¬ m.v 386 = m.v 466 → ¬ m.v 314 = m.v 466 → ¬ m.v 287 = m.v 304 → m.v 377 ≤ m.v 305 → ¬ m.v 287 = m.v 385 → ¬ m.v 152 = m.v 466 → ¬ m.v 314 ≤ m.v 152 → False := by
  intro n7411 n7457 n6077 n6031 n7595 n7365 n7640 p7039 n7456 n5985 n1225
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  have n1328 : ¬ m.q 1195 = 1 := (fun tmp => c325049 m tmp)
  have n7222 : ¬ m.v 314 ≤ m.v 385 := (fun tmp => neg_trans tmp p5843 n1225)
  have n7227 : ¬ m.v 314 = m.v 385 := (fun tmp => neg_eq_left tmp n7222)
  have p7641 : m.v 377 = m.v 466 := Classical.byContradiction (fun tmp => c326343 m n7595 tmp n6031 n6077 n7457 n7411 n7365 n5985 n1225)
  have p7637 : m.v 466 ≤ m.v 377 := Classical.byContradiction (fun tmp => neg_eq_right p7641 tmp)
  have n7682 : ¬ m.v 377 ≤ m.v 385 := (fun tmp => c302602 m p7637 tmp)
  have n7268 : ¬ m.v 305 ≤ m.v 385 := (fun tmp => neg_trans p7039 tmp n7682)
  have n7273 : ¬ m.v 305 = m.v 385 := (fun tmp => neg_eq_left tmp n7268)
  have p7181 : m.v 314 = m.v 386 := Classical.byContradiction (fun tmp => c305436 m n7273 n7456 n7227 tmp n7640)
  have p7176 : m.v 314 ≤ m.v 386 := Classical.byContradiction (fun tmp => neg_eq_left p7181 tmp)
  have p7314 : m.v 314 ≤ m.v 467 := Classical.byContradiction (fun tmp => c298897 m p7176 tmp)
  have n7315 : ¬ m.v 467 ≤ m.v 314 := (fun tmp => c303204 m tmp p7176)
  have n5935 : ¬ m.v 467 ≤ m.v 152 := (fun tmp => neg_trans p7314 tmp n1225)
  have n7319 : ¬ m.v 314 = m.v 467 := (fun tmp => neg_eq_right tmp n7315)
  have n5939 : ¬ m.v 152 = m.v 467 := (fun tmp => neg_eq_right tmp n5935)
  have p7686 : m.v 296 = m.v 304 := Classical.byContradiction (fun tmp => c305437 m n7411 n7319 n7365 n7457 tmp)
  have p7684 : m.v 134 = m.v 142 := Classical.byContradiction (fun tmp => c305417 m n6077 tmp n1328 n5939 n5985 n6031)
  exact c21805 m p7684 p7686

theorem c326348 (m : Model) : m.v 305 = m.v 466 → ¬ m.v 314 = m.v 376 → ¬ m.v 314 = m.v 377 → ¬ m.v 287 = m.v 376 → m.v 287 ≤ m.v 376 → m.v 287 ≤ m.v 116 → m.v 133 ≤ m.v 295 → False := by
  intro p7411 n7135 n7089 n7410 p7404 p1137 p1166
  have p7260 : m.v 43 ≤ m.v 35 := Classical.byContradiction (fun tmp => c325698 m tmp)
  have p7407 : m.v 466 ≤ m.v 305 := Classical.byContradiction (fun tmp => neg_eq_right p7411 tmp)
  have p7399 : m.outer 2663 := Classical.byContradiction (fun tmp => c20959 m p7411 tmp p7404)
  have p7269 : m.v 385 ≤ m.v 305 := Classical.byContradiction (fun tmp => c301021 m p7407 tmp)
  have n7401 : ¬ m.v 133 ≤ m.v 116 := (fun tmp => c20954 m p7411 p7399 tmp)
  have n6023 : ¬ m.v 295 ≤ m.v 116 := (fun tmp => neg_trans p1166 tmp n7401)
  have n7589 : ¬ m.v 295 ≤ m.v 287 := (fun tmp => neg_trans tmp p1137 n6023)
  have n7594 : ¬ m.v 287 = m.v 295 := (fun tmp => neg_eq_right tmp n7589)
  have p7272 : m.v 296 = m.v 376 := Classical.byContradiction (fun tmp => c305435 m tmp n7089 n7594 n7135 n7410)
  have n7261 : ¬ m.outer 2582 := (fun tmp => c20522 m p7272 tmp p7260)
  exact c20529 m p7272 n7261 p7269

theorem c326349 (m : Model) : m.v 125 = m.v 375 → m.q 1016 < 1 → 1 < m.q 1023 → False := by
  intro p5984 p1132 p629
  have p1277 : m.v 125 ≤ m.v 134 := Classical.byContradiction (fun tmp => c325240 m tmp)
  have n1240 : ¬ m.v 375 ≤ m.v 132 := (fun tmp => c324851 m tmp)
  have p1241 : m.v 132 ≤ m.v 375 := Classical.byContradiction (fun tmp => c324909 m tmp)
  have n1276 : ¬ m.v 134 ≤ m.v 125 := (fun tmp => c325025 m tmp)
  have p7030 : m.v 41 ≤ m.v 33 := Classical.byContradiction (fun tmp => c324782 m tmp)
  have n1142 : ¬ m.v 116 ≤ m.v 125 := (fun tmp => c2450 m p1132 tmp)
  have p1141 : m.v 125 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_total n1142 tmp)
  have n1138 : ¬ m.v 116 ≤ m.v 287 := (fun tmp => c2442 m p1132 tmp)
  have p1137 : m.v 287 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_total n1138 tmp)
  have n1136 : ¬ m.v 125 ≤ m.v 287 := (fun tmp => c2438 m p1132 tmp)
  have p1135 : m.v 287 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_total n1136 tmp)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have p661 : 1 < m.q 1025 := Classical.byContradiction (fun tmp => c2506 m p645 tmp)
  have n1182 : ¬ m.v 296 ≤ m.v 116 := (fun tmp => c2545 m p661 tmp)
  have n5352 : ¬ m.v 467 ≤ m.v 116 := (fun tmp => c297394 m tmp n1182)
  have n5356 : ¬ m.v 116 = m.v 467 := (fun tmp => neg_eq_right tmp n5352)
  have n1180 : ¬ m.v 296 ≤ m.v 134 := (fun tmp => c2541 m p661 tmp)
  have n5367 : ¬ m.v 305 ≤ m.v 134 := (fun tmp => c297199 m tmp n1180)
  have n5371 : ¬ m.v 134 = m.v 305 := (fun tmp => neg_eq_right tmp n5367)
  have p677 : 1 < m.q 1033 := Classical.byContradiction (fun tmp => c2504 m p645 tmp)
  have p693 : 1 < m.q 1034 := Classical.byContradiction (fun tmp => c2574 m p677 tmp)
  have n1210 : ¬ m.v 305 ≤ m.v 143 := (fun tmp => c2609 m p693 tmp)
  have n5229 : ¬ m.v 305 ≤ m.v 125 := (fun tmp => c321773 m tmp n1210)
  have p709 : 1 < m.q 1043 := Classical.byContradiction (fun tmp => c2608 m p693 tmp)
  have n1225 : ¬ m.v 314 ≤ m.v 152 := (fun tmp => c2641 m p709 tmp)
  have n5183 : ¬ m.v 296 ≤ m.v 125 := (fun tmp => neg_trans tmp p1277 n1180)
  have n1158 : ¬ m.v 132 ≤ m.v 113 := (fun tmp => c2487 m p629 tmp)
  have n7324 : ¬ m.v 143 ≤ m.v 113 := (fun tmp => c313795 m n1158 tmp)
  have n7331 : ¬ m.v 113 = m.v 143 := (fun tmp => neg_eq_right tmp n7324)
  have n1156 : ¬ m.v 132 ≤ m.v 114 := (fun tmp => c2483 m p629 tmp)
  have n7339 : ¬ m.v 134 ≤ m.v 114 := (fun tmp => c313751 m n1156 tmp)
  have n7346 : ¬ m.v 114 = m.v 134 := (fun tmp => neg_eq_right tmp n7339)
  have n1154 : ¬ m.v 294 ≤ m.v 113 := (fun tmp => c2479 m p629 tmp)
  have n5534 : ¬ m.v 467 ≤ m.v 113 := (fun tmp => c296179 m tmp n1154)
  have n5539 : ¬ m.v 113 = m.v 467 := (fun tmp => neg_eq_right tmp n5534)
  have n5946 : ¬ m.v 305 ≤ m.v 113 := (fun tmp => c295952 m tmp n1154)
  have n5952 : ¬ m.v 113 = m.v 305 := (fun tmp => neg_eq_right tmp n5946)
  have n1152 : ¬ m.v 294 ≤ m.v 114 := (fun tmp => c2475 m p629 tmp)
  have n5442 : ¬ m.v 467 ≤ m.v 114 := (fun tmp => c296180 m tmp n1152)
  have n5447 : ¬ m.v 114 = m.v 467 := (fun tmp => neg_eq_right tmp n5442)
  have n1214 : ¬ m.v 305 ≤ m.v 114 := (fun tmp => c295953 m tmp n1152)
  have n1208 : ¬ m.q 1034 = 1 := (fun tmp => c2620 m tmp n1214)
  have n5961 : ¬ m.v 296 ≤ m.v 114 := (fun tmp => c295870 m tmp n1152)
  have n5967 : ¬ m.v 114 = m.v 296 := (fun tmp => neg_eq_right tmp n5961)
  have n1150 : ¬ m.v 294 ≤ m.v 132 := (fun tmp => c2471 m p629 tmp)
  have n5457 : ¬ m.v 305 ≤ m.v 132 := (fun tmp => c295957 m tmp n1150)
  have n5462 : ¬ m.v 132 = m.v 305 := (fun tmp => neg_eq_right tmp n5457)
  have n5549 : ¬ m.v 296 ≤ m.v 132 := (fun tmp => c295874 m tmp n1150)
  have n5554 : ¬ m.v 132 = m.v 296 := (fun tmp => neg_eq_right tmp n5549)
  have n1165 : ¬ m.v 295 ≤ m.v 133 := (fun tmp => c2507 m p645 tmp)
  have p1166 : m.v 133 ≤ m.v 295 := Classical.byContradiction (fun tmp => neg_total tmp n1165)
  have n1148 : ¬ m.q 1023 = 1 := (fun tmp => c2463 m p629 tmp)
  have p5978 : m.v 125 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_eq_left p5984 tmp)
  have p5979 : m.v 375 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_eq_right p5984 tmp)
  have n5983 : ¬ m.v 116 = m.v 294 := (fun tmp => c16627 m tmp p5984)
  have n5985 : ¬ m.v 152 = m.v 466 := (fun tmp => c16629 m p5984 tmp)
  have p6024 : m.v 125 ≤ m.v 376 := Classical.byContradiction (fun tmp => c289195 m p5978 tmp)
  have p6070 : m.v 125 ≤ m.v 385 := Classical.byContradiction (fun tmp => c289197 m p5978 tmp)
  have n6025 : ¬ m.v 376 ≤ m.v 125 := (fun tmp => c299634 m tmp p5978)
  have n7359 : ¬ m.v 375 ≤ m.v 287 := (fun tmp => neg_trans p5978 tmp n1136)
  have p7358 : m.v 287 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_trans p1135 p5978 tmp)
  have n5748 : ¬ m.v 143 ≤ m.v 375 := (fun tmp => c315208 m tmp p5979)
  have n7538 : ¬ m.v 125 ≤ m.v 132 := (fun tmp => neg_trans p5979 tmp n1240)
  have p7539 : m.v 132 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_trans p1241 p5979 tmp)
  have n5840 : ¬ m.v 134 ≤ m.v 375 := (fun tmp => neg_trans tmp p5979 n1276)
  have n7220 : ¬ m.v 296 ≤ m.v 375 := (fun tmp => neg_trans tmp p5979 n5183)
  have n7128 : ¬ m.v 305 ≤ m.v 375 := (fun tmp => neg_trans tmp p5979 n5229)
  have n7405 : ¬ m.v 376 ≤ m.v 287 := (fun tmp => neg_trans p6024 tmp n1136)
  have p7404 : m.v 287 ≤ m.v 376 := Classical.byContradiction (fun tmp => neg_trans p1135 p6024 tmp)
  have n7451 : ¬ m.v 385 ≤ m.v 287 := (fun tmp => neg_trans p6070 tmp n1136)
  have n6030 : ¬ m.v 125 = m.v 376 := (fun tmp => neg_eq_right tmp n6025)
  have n7364 : ¬ m.v 287 = m.v 375 := (fun tmp => neg_eq_right tmp n7359)
  have n5472 : ¬ m.v 143 ≤ m.v 294 := (fun tmp => c315184 m tmp n5748)
  have n7354 : ¬ m.v 116 ≤ m.v 132 := (fun tmp => neg_trans p1141 tmp n7538)
  have p7355 : m.v 132 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_trans p7539 p1141 tmp)
  have n5564 : ¬ m.v 134 ≤ m.v 294 := (fun tmp => c314470 m tmp n5840)
  have n7226 : ¬ m.v 296 = m.v 375 := (fun tmp => neg_eq_left tmp n7220)
  have n7134 : ¬ m.v 305 = m.v 375 := (fun tmp => neg_eq_left tmp n7128)
  have n7410 : ¬ m.v 287 = m.v 376 := (fun tmp => neg_eq_right tmp n7405)
  have n7456 : ¬ m.v 287 = m.v 385 := (fun tmp => neg_eq_right tmp n7451)
  have n5478 : ¬ m.v 143 = m.v 294 := (fun tmp => neg_eq_left tmp n5472)
  have n7362 : ¬ m.v 116 = m.v 132 := (fun tmp => neg_eq_left tmp n7354)
  have n5570 : ¬ m.v 134 = m.v 294 := (fun tmp => neg_eq_left tmp n5564)
  have p5387 : m.v 143 = m.v 296 := Classical.byContradiction (fun tmp => c305411 m n5983 n7346 n5952 n1208 n7362 n5356 n5447 n5462 n5371 n1148 tmp n5570 n5478 n5539 n7331 n5554 n5967)
  have p5382 : m.v 143 ≤ m.v 296 := Classical.byContradiction (fun tmp => neg_eq_left p5387 tmp)
  have p5383 : m.v 296 ≤ m.v 143 := Classical.byContradiction (fun tmp => neg_eq_right p5387 tmp)
  have p5429 : m.v 296 ≤ m.v 152 := Classical.byContradiction (fun tmp => c321665 m tmp p5383)
  have n7548 : ¬ m.v 287 = m.v 294 := (fun tmp => c326321 m tmp p7539)
  have p7043 : m.v 305 = m.v 377 := Classical.byContradiction (fun tmp => c305434 m n7226 n7364 n7548 tmp n7134)
  have p7039 : m.v 377 ≤ m.v 305 := Classical.byContradiction (fun tmp => neg_eq_right p7043 tmp)
  have n7031 : ¬ m.outer 2562 := (fun tmp => c19832 m p7043 tmp p7030)
  have n7084 : ¬ m.v 314 ≤ m.v 377 := (fun tmp => c298890 m tmp p7039)
  have n7036 : ¬ m.v 304 ≤ m.v 376 := (fun tmp => c19839 m p7043 n7031 tmp)
  have n7089 : ¬ m.v 314 = m.v 377 := (fun tmp => neg_eq_left tmp n7084)
  have n7130 : ¬ m.v 314 ≤ m.v 376 := (fun tmp => c298887 m tmp n7084)
  have n7135 : ¬ m.v 314 = m.v 376 := (fun tmp => neg_eq_left tmp n7130)
  have n7635 : ¬ m.v 304 ≤ m.v 287 := (fun tmp => neg_trans tmp p7404 n7036)
  have n7640 : ¬ m.v 287 = m.v 304 := (fun tmp => neg_eq_right tmp n7635)
  have n7365 : ¬ m.v 314 = m.v 466 := (fun tmp => c326342 m tmp p7355 p7358)
  have n7595 : ¬ m.v 386 = m.v 466 := (fun tmp => c326344 m tmp p7039 n7410 n6030 n1180)
  have n6031 : ¬ m.v 143 = m.v 466 := (fun tmp => c326345 m tmp n7135 n7089 p5382 n7410 p6024 p1137)
  have n6073 : ¬ m.v 466 ≤ m.v 134 := (fun tmp => c326346 m tmp n7135 n7089 n7410 p5984 p1137 n1180)
  have n6077 : ¬ m.v 134 = m.v 466 := (fun tmp => neg_eq_right tmp n6073)
  have n7411 : ¬ m.v 305 = m.v 466 := (fun tmp => c326348 m tmp n7135 n7089 n7410 p7404 p1137 p1166)
  have p7457 : m.v 296 = m.v 466 := Classical.byContradiction (fun tmp => c326347 m n7411 tmp n6077 n6031 n7595 n7365 n7640 p7039 n7456 n5985 n1225)
  have p7453 : m.v 466 ≤ m.v 296 := Classical.byContradiction (fun tmp => neg_eq_right p7457 tmp)
  have n7266 : ¬ m.v 296 ≤ m.v 376 := (fun tmp => c302590 m p7453 tmp)
  have p5981 : m.v 466 ≤ m.v 152 := Classical.byContradiction (fun tmp => neg_trans p7453 p5429 tmp)
  have n7272 : ¬ m.v 296 = m.v 376 := (fun tmp => neg_eq_left tmp n7266)
  have p5973 : m.outer 1196 := Classical.byContradiction (fun tmp => c16609 m p5984 tmp p5981)
  have p7594 : m.v 287 = m.v 295 := Classical.byContradiction (fun tmp => c305435 m n7272 n7089 tmp n7135 n7410)
  have n5977 : ¬ m.v 294 ≤ m.v 116 := (fun tmp => c16606 m p5984 p5973 tmp)
  have p7589 : m.v 295 ≤ m.v 287 := Classical.byContradiction (fun tmp => neg_eq_right p7594 tmp)
  have n7543 : ¬ m.v 294 ≤ m.v 287 := (fun tmp => neg_trans tmp p1137 n5977)
  exact c295842 m p7589 n7543

theorem c326353 (m : Model) : m.v 152 ≤ m.v 295 → False := by
  intro p5474
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  exact c300799 m p5843 p5474

theorem c326355 (m : Model) : m.v 152 = m.v 295 → False := by
  intro p5479
  have n5474 : ¬ m.v 152 ≤ m.v 295 := (fun tmp => c326353 m tmp)
  exact neg_eq_left p5479 n5474

theorem c326361 (m : Model) : m.v 296 = m.v 376 → ¬ m.v 287 = m.v 375 → ¬ m.v 125 = m.v 133 → ¬ m.v 125 = m.v 376 → ¬ m.v 287 = m.v 294 → ¬ m.v 296 ≤ m.v 134 → False := by
  intro p7272 n7364 n7592 n6030 n7548 n1180
  have p7260 : m.v 43 ≤ m.v 35 := Classical.byContradiction (fun tmp => c325698 m tmp)
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  have n5755 : ¬ m.v 152 = m.v 376 := (fun tmp => c326337 m tmp)
  have n7576 : ¬ m.v 124 = m.v 134 := (fun tmp => c325253 m tmp)
  have n7561 : ¬ m.v 122 = m.v 152 := (fun tmp => c325083 m tmp)
  have n6014 : ¬ m.v 124 = m.v 377 := (fun tmp => c325248 m tmp)
  have n5999 : ¬ m.v 122 = m.v 395 := (fun tmp => c325066 m tmp)
  have n5861 : ¬ m.v 122 = m.v 476 := (fun tmp => c325069 m tmp)
  have n5876 : ¬ m.v 133 = m.v 377 := (fun tmp => c325244 m tmp)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c325022 m tmp)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c324900 m tmp)
  have p7266 : m.v 296 ≤ m.v 376 := Classical.byContradiction (fun tmp => neg_eq_left p7272 tmp)
  have p7267 : m.v 376 ≤ m.v 296 := Classical.byContradiction (fun tmp => neg_eq_right p7272 tmp)
  have n7261 : ¬ m.outer 2582 := (fun tmp => c20522 m p7272 tmp p7260)
  have n5887 : ¬ m.v 376 ≤ m.v 134 := (fun tmp => neg_trans p7266 tmp n1180)
  have p7221 : m.v 375 ≤ m.v 296 := Classical.byContradiction (fun tmp => c299192 m p7267 tmp)
  have n7220 : ¬ m.v 296 ≤ m.v 375 := (fun tmp => c299749 m p7267 tmp)
  have n7269 : ¬ m.v 385 ≤ m.v 305 := (fun tmp => c20529 m p7272 n7261 tmp)
  have n5892 : ¬ m.v 134 = m.v 376 := (fun tmp => neg_eq_right tmp n5887)
  have n7128 : ¬ m.v 305 ≤ m.v 375 := (fun tmp => c298364 m tmp p7221)
  have n7226 : ¬ m.v 296 = m.v 375 := (fun tmp => neg_eq_left tmp n7220)
  have n5520 : ¬ m.v 152 ≤ m.v 305 := (fun tmp => neg_trans p5843 tmp n7269)
  have p5709 : m.v 152 = m.v 377 := Classical.byContradiction (fun tmp => c305415 m n5892 n5755 n1253 tmp n1268 n5876 n5861 n5999 n6014 n6030 n7561 n7576 n7592)
  have n7134 : ¬ m.v 305 = m.v 375 := (fun tmp => neg_eq_left tmp n7128)
  have p5704 : m.v 152 ≤ m.v 377 := Classical.byContradiction (fun tmp => neg_eq_left p5709 tmp)
  have p7043 : m.v 305 = m.v 377 := Classical.byContradiction (fun tmp => c305434 m n7226 n7364 n7548 tmp n7134)
  have n7039 : ¬ m.v 377 ≤ m.v 305 := (fun tmp => neg_trans p5704 tmp n5520)
  exact neg_eq_right p7043 n7039

theorem c326362 (m : Model) : m.v 295 ≤ m.v 287 → ¬ m.v 152 = m.v 296 → m.q 1016 < 1 → 1 < m.q 1023 → False := by
  intro p7589 n5433 p1132 p629
  have p1277 : m.v 125 ≤ m.v 134 := Classical.byContradiction (fun tmp => c325240 m tmp)
  have n5479 : ¬ m.v 152 = m.v 295 := (fun tmp => c326355 m tmp)
  have n1136 : ¬ m.v 125 ≤ m.v 287 := (fun tmp => c2438 m p1132 tmp)
  have n5198 : ¬ m.v 134 ≤ m.v 287 := (fun tmp => neg_trans p1277 tmp n1136)
  have n1138 : ¬ m.v 116 ≤ m.v 287 := (fun tmp => c2442 m p1132 tmp)
  have n1152 : ¬ m.v 294 ≤ m.v 114 := (fun tmp => c2475 m p629 tmp)
  have p1153 : m.v 114 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1152)
  have p5395 : m.v 114 ≤ m.v 466 := Classical.byContradiction (fun tmp => c287855 m p1153 tmp)
  have n5402 : ¬ m.v 116 = m.v 476 := (fun tmp => c14839 m tmp p5395)
  have n1150 : ¬ m.v 294 ≤ m.v 132 := (fun tmp => c2471 m p629 tmp)
  have p1151 : m.v 132 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1150)
  have p5410 : m.v 132 ≤ m.v 304 := Classical.byContradiction (fun tmp => c289324 m p1151 tmp)
  have n5417 : ¬ m.v 134 = m.v 314 := (fun tmp => c14879 m tmp p5410)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have n1171 : ¬ m.v 133 ≤ m.v 115 := (fun tmp => c2519 m p645 tmp)
  have n7385 : ¬ m.v 134 ≤ m.v 115 := (fun tmp => c314031 m tmp n1171)
  have n7392 : ¬ m.v 115 = m.v 134 := (fun tmp => neg_eq_right tmp n7385)
  have n1167 : ¬ m.v 295 ≤ m.v 115 := (fun tmp => c2511 m p645 tmp)
  have n5444 : ¬ m.v 476 ≤ m.v 115 := (fun tmp => c296852 m tmp n1167)
  have n5448 : ¬ m.v 115 = m.v 476 := (fun tmp => neg_eq_right tmp n5444)
  have n1229 : ¬ m.v 314 ≤ m.v 115 := (fun tmp => c296607 m tmp n1167)
  have n1223 : ¬ m.q 1043 = 1 := (fun tmp => c2652 m tmp n1229)
  have n6007 : ¬ m.v 296 ≤ m.v 115 := (fun tmp => c296489 m tmp n1167)
  have n6013 : ¬ m.v 115 = m.v 296 := (fun tmp => neg_eq_right tmp n6007)
  have n1165 : ¬ m.v 295 ≤ m.v 133 := (fun tmp => c2507 m p645 tmp)
  have n5459 : ¬ m.v 314 ≤ m.v 133 := (fun tmp => c296610 m tmp n1165)
  have n5463 : ¬ m.v 133 = m.v 314 := (fun tmp => neg_eq_right tmp n5459)
  have n5595 : ¬ m.v 296 ≤ m.v 133 := (fun tmp => c296493 m tmp n1165)
  have n5600 : ¬ m.v 133 = m.v 296 := (fun tmp => neg_eq_right tmp n5595)
  have n1158 : ¬ m.v 132 ≤ m.v 113 := (fun tmp => c2487 m p629 tmp)
  have n7370 : ¬ m.v 152 ≤ m.v 113 := (fun tmp => c313833 m tmp n1158)
  have n7377 : ¬ m.v 113 = m.v 152 := (fun tmp => neg_eq_right tmp n7370)
  have n1154 : ¬ m.v 294 ≤ m.v 113 := (fun tmp => c2479 m p629 tmp)
  have n5580 : ¬ m.v 476 ≤ m.v 113 := (fun tmp => c296212 m tmp n1154)
  have n5585 : ¬ m.v 113 = m.v 476 := (fun tmp => neg_eq_right tmp n5580)
  have n5992 : ¬ m.v 314 ≤ m.v 113 := (fun tmp => c295987 m tmp n1154)
  have n5998 : ¬ m.v 113 = m.v 314 := (fun tmp => neg_eq_right tmp n5992)
  have p1166 : m.v 133 ≤ m.v 295 := Classical.byContradiction (fun tmp => neg_total tmp n1165)
  have n1163 : ¬ m.q 1024 = 1 := (fun tmp => c2497 m p645 tmp)
  have n6022 : ¬ m.v 116 ≤ m.v 295 := (fun tmp => neg_trans tmp p7589 n1138)
  have n5610 : ¬ m.v 134 ≤ m.v 295 := (fun tmp => neg_trans tmp p7589 n5198)
  have n6029 : ¬ m.v 116 = m.v 295 := (fun tmp => neg_eq_left tmp n6022)
  have n7400 : ¬ m.v 116 ≤ m.v 133 := (fun tmp => neg_trans tmp p1166 n6022)
  have n5616 : ¬ m.v 134 = m.v 295 := (fun tmp => neg_eq_left tmp n5610)
  have p7408 : m.v 116 = m.v 133 := Classical.byContradiction (fun tmp => c305412 m n5616 n5479 n5600 n5402 n1223 n5585 n5448 n5463 n5417 n1163 n6013 n7392 tmp n6029 n5433 n5998 n7377)
  exact neg_eq_left p7408 n7400

theorem c326363 (m : Model) : m.v 125 = m.v 132 → m.q 1016 < 1 → 1 < m.q 1023 → False := by
  intro p7546 p1132 p629
  have p1126 : m.v 124 ≤ m.v 115 := Classical.byContradiction (fun tmp => c325652 m tmp)
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  have p5751 : m.v 376 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326325 m tmp)
  have p1277 : m.v 125 ≤ m.v 134 := Classical.byContradiction (fun tmp => c325240 m tmp)
  have p1241 : m.v 132 ≤ m.v 375 := Classical.byContradiction (fun tmp => c324909 m tmp)
  have p5686 : m.v 132 ≤ m.v 385 := Classical.byContradiction (fun tmp => c325044 m tmp)
  have n5779 : ¬ m.v 376 ≤ m.v 132 := (fun tmp => c324910 m tmp)
  have n1340 : ¬ m.v 133 ≤ m.v 132 := (fun tmp => c325229 m tmp)
  have p5245 : m.v 287 ≤ m.v 143 := Classical.byContradiction (fun tmp => c325099 m tmp)
  have p7076 : m.v 41 ≤ m.v 34 := Classical.byContradiction (fun tmp => c326046 m tmp)
  have n1136 : ¬ m.v 125 ≤ m.v 287 := (fun tmp => c2438 m p1132 tmp)
  have p1135 : m.v 287 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_total n1136 tmp)
  have p5199 : m.v 287 ≤ m.v 134 := Classical.byContradiction (fun tmp => neg_trans p1135 p1277 tmp)
  have n1138 : ¬ m.v 116 ≤ m.v 287 := (fun tmp => c2442 m p1132 tmp)
  have p1137 : m.v 287 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_total n1138 tmp)
  have n1142 : ¬ m.v 116 ≤ m.v 125 := (fun tmp => c2450 m p1132 tmp)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have p677 : 1 < m.q 1033 := Classical.byContradiction (fun tmp => c2504 m p645 tmp)
  have p693 : 1 < m.q 1034 := Classical.byContradiction (fun tmp => c2574 m p677 tmp)
  have p709 : 1 < m.q 1043 := Classical.byContradiction (fun tmp => c2608 m p693 tmp)
  have n1225 : ¬ m.v 314 ≤ m.v 152 := (fun tmp => c2641 m p709 tmp)
  have n7130 : ¬ m.v 314 ≤ m.v 376 := (fun tmp => neg_trans tmp p5751 n1225)
  have n7135 : ¬ m.v 314 = m.v 376 := (fun tmp => neg_eq_left tmp n7130)
  have n7222 : ¬ m.v 314 ≤ m.v 385 := (fun tmp => neg_trans tmp p5843 n1225)
  have n7227 : ¬ m.v 314 = m.v 385 := (fun tmp => neg_eq_left tmp n7222)
  have n1235 : ¬ m.v 116 ≤ m.v 115 := (fun tmp => c2661 m p709 tmp)
  have p1236 : m.v 115 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_total tmp n1235)
  have p7263 : m.v 124 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_trans p1126 p1236 tmp)
  have p661 : 1 < m.q 1025 := Classical.byContradiction (fun tmp => c2506 m p645 tmp)
  have n1182 : ¬ m.v 296 ≤ m.v 116 := (fun tmp => c2545 m p661 tmp)
  have n5352 : ¬ m.v 467 ≤ m.v 116 := (fun tmp => c297394 m tmp n1182)
  have n5356 : ¬ m.v 116 = m.v 467 := (fun tmp => neg_eq_right tmp n5352)
  have n1180 : ¬ m.v 296 ≤ m.v 134 := (fun tmp => c2541 m p661 tmp)
  have n5367 : ¬ m.v 305 ≤ m.v 134 := (fun tmp => c297199 m tmp n1180)
  have n5371 : ¬ m.v 134 = m.v 305 := (fun tmp => neg_eq_right tmp n5367)
  have n1158 : ¬ m.v 132 ≤ m.v 113 := (fun tmp => c2487 m p629 tmp)
  have n7324 : ¬ m.v 143 ≤ m.v 113 := (fun tmp => c313795 m n1158 tmp)
  have n7331 : ¬ m.v 113 = m.v 143 := (fun tmp => neg_eq_right tmp n7324)
  have n1156 : ¬ m.v 132 ≤ m.v 114 := (fun tmp => c2483 m p629 tmp)
  have n7339 : ¬ m.v 134 ≤ m.v 114 := (fun tmp => c313751 m n1156 tmp)
  have n7346 : ¬ m.v 114 = m.v 134 := (fun tmp => neg_eq_right tmp n7339)
  have n1154 : ¬ m.v 294 ≤ m.v 113 := (fun tmp => c2479 m p629 tmp)
  have n5534 : ¬ m.v 467 ≤ m.v 113 := (fun tmp => c296179 m tmp n1154)
  have n5539 : ¬ m.v 113 = m.v 467 := (fun tmp => neg_eq_right tmp n5534)
  have n5946 : ¬ m.v 305 ≤ m.v 113 := (fun tmp => c295952 m tmp n1154)
  have n5952 : ¬ m.v 113 = m.v 305 := (fun tmp => neg_eq_right tmp n5946)
  have n1152 : ¬ m.v 294 ≤ m.v 114 := (fun tmp => c2475 m p629 tmp)
  have n5442 : ¬ m.v 467 ≤ m.v 114 := (fun tmp => c296180 m tmp n1152)
  have n5447 : ¬ m.v 114 = m.v 467 := (fun tmp => neg_eq_right tmp n5442)
  have n1214 : ¬ m.v 305 ≤ m.v 114 := (fun tmp => c295953 m tmp n1152)
  have n1208 : ¬ m.q 1034 = 1 := (fun tmp => c2620 m tmp n1214)
  have n5961 : ¬ m.v 296 ≤ m.v 114 := (fun tmp => c295870 m tmp n1152)
  have n5967 : ¬ m.v 114 = m.v 296 := (fun tmp => neg_eq_right tmp n5961)
  have n1150 : ¬ m.v 294 ≤ m.v 132 := (fun tmp => c2471 m p629 tmp)
  have n5457 : ¬ m.v 305 ≤ m.v 132 := (fun tmp => c295957 m tmp n1150)
  have n5462 : ¬ m.v 132 = m.v 305 := (fun tmp => neg_eq_right tmp n5457)
  have n5549 : ¬ m.v 296 ≤ m.v 132 := (fun tmp => c295874 m tmp n1150)
  have n5554 : ¬ m.v 132 = m.v 296 := (fun tmp => neg_eq_right tmp n5549)
  have n1148 : ¬ m.q 1023 = 1 := (fun tmp => c2463 m p629 tmp)
  have p7538 : m.v 125 ≤ m.v 132 := Classical.byContradiction (fun tmp => neg_eq_left p7546 tmp)
  have p7539 : m.v 132 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_eq_right p7546 tmp)
  have n7548 : ¬ m.v 287 = m.v 294 := (fun tmp => c21385 m p7546 tmp)
  have n7542 : ¬ m.v 287 ≤ m.v 294 := (fun tmp => c326318 m p7546 tmp)
  have p5978 : m.v 125 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_trans p7538 p1241 tmp)
  have p6070 : m.v 125 ≤ m.v 385 := Classical.byContradiction (fun tmp => neg_trans p7538 p5686 tmp)
  have n6025 : ¬ m.v 376 ≤ m.v 125 := (fun tmp => neg_trans tmp p7538 n5779)
  have n7585 : ¬ m.v 133 ≤ m.v 125 := (fun tmp => neg_trans tmp p7538 n1340)
  have n7354 : ¬ m.v 116 ≤ m.v 132 := (fun tmp => neg_trans tmp p7539 n1142)
  have n5564 : ¬ m.v 134 ≤ m.v 294 := (fun tmp => neg_trans p5199 tmp n7542)
  have n5472 : ¬ m.v 143 ≤ m.v 294 := (fun tmp => neg_trans p5245 tmp n7542)
  have n5976 : ¬ m.v 116 ≤ m.v 294 := (fun tmp => neg_trans p1137 tmp n7542)
  have n7359 : ¬ m.v 375 ≤ m.v 287 := (fun tmp => neg_trans p5978 tmp n1136)
  have n7451 : ¬ m.v 385 ≤ m.v 287 := (fun tmp => neg_trans p6070 tmp n1136)
  have n6030 : ¬ m.v 125 = m.v 376 := (fun tmp => neg_eq_right tmp n6025)
  have n7405 : ¬ m.v 376 ≤ m.v 287 := (fun tmp => neg_trans tmp p1135 n6025)
  have n7592 : ¬ m.v 125 = m.v 133 := (fun tmp => neg_eq_right tmp n7585)
  have n7362 : ¬ m.v 116 = m.v 132 := (fun tmp => neg_eq_left tmp n7354)
  have n5570 : ¬ m.v 134 = m.v 294 := (fun tmp => neg_eq_left tmp n5564)
  have n5478 : ¬ m.v 143 = m.v 294 := (fun tmp => neg_eq_left tmp n5472)
  have n5983 : ¬ m.v 116 = m.v 294 := (fun tmp => neg_eq_left tmp n5976)
  have n7364 : ¬ m.v 287 = m.v 375 := (fun tmp => neg_eq_right tmp n7359)
  have n7456 : ¬ m.v 287 = m.v 385 := (fun tmp => neg_eq_right tmp n7451)
  have n7410 : ¬ m.v 287 = m.v 376 := (fun tmp => neg_eq_right tmp n7405)
  have p5387 : m.v 143 = m.v 296 := Classical.byContradiction (fun tmp => c305411 m n5983 n7346 n5952 n1208 n7362 n5356 n5447 n5462 n5371 n1148 tmp n5570 n5478 n5539 n7331 n5554 n5967)
  have p5383 : m.v 296 ≤ m.v 143 := Classical.byContradiction (fun tmp => neg_eq_right p5387 tmp)
  have n5428 : ¬ m.v 152 ≤ m.v 296 := (fun tmp => c315668 m tmp p5383)
  have n5433 : ¬ m.v 152 = m.v 296 := (fun tmp => neg_eq_left tmp n5428)
  have n7272 : ¬ m.v 296 = m.v 376 := (fun tmp => c326361 m tmp n7364 n7592 n6030 n7548 n1180)
  have n7589 : ¬ m.v 295 ≤ m.v 287 := (fun tmp => c326362 m tmp n5433 p1132 p629)
  have n7594 : ¬ m.v 287 = m.v 295 := (fun tmp => neg_eq_right tmp n7589)
  have n7635 : ¬ m.v 304 ≤ m.v 287 := (fun tmp => c296550 m tmp n7589)
  have p7089 : m.v 314 = m.v 377 := Classical.byContradiction (fun tmp => c305435 m n7272 tmp n7594 n7135 n7410)
  have n7640 : ¬ m.v 287 = m.v 304 := (fun tmp => neg_eq_right tmp n7635)
  have p7084 : m.v 314 ≤ m.v 377 := Classical.byContradiction (fun tmp => neg_eq_left p7089 tmp)
  have n7077 : ¬ m.outer 2563 := (fun tmp => c19972 m p7089 tmp p7076)
  have n7039 : ¬ m.v 377 ≤ m.v 305 := (fun tmp => c298890 m p7084 tmp)
  have n7177 : ¬ m.v 386 ≤ m.v 314 := (fun tmp => c301542 m tmp p7084)
  have n7082 : ¬ m.v 304 ≤ m.v 375 := (fun tmp => c19979 m p7089 n7077 tmp)
  have n7043 : ¬ m.v 305 = m.v 377 := (fun tmp => neg_eq_right tmp n7039)
  have n7181 : ¬ m.v 314 = m.v 386 := (fun tmp => neg_eq_right tmp n7177)
  have n7128 : ¬ m.v 305 ≤ m.v 375 := (fun tmp => c297733 m tmp n7082)
  have p7273 : m.v 305 = m.v 385 := Classical.byContradiction (fun tmp => c305436 m tmp n7456 n7227 n7181 n7640)
  have n7134 : ¬ m.v 305 = m.v 375 := (fun tmp => neg_eq_left tmp n7128)
  have n7266 : ¬ m.v 296 ≤ m.v 376 := (fun tmp => c305201 m p7273 tmp p7263)
  have p7226 : m.v 296 = m.v 375 := Classical.byContradiction (fun tmp => c305434 m tmp n7364 n7548 n7043 n7134)
  have n7220 : ¬ m.v 296 ≤ m.v 375 := (fun tmp => c297264 m tmp n7266)
  exact neg_eq_left p7226 n7220

theorem c326364 (m : Model) : m.q 1016 < 1 → 1 < m.q 1023 → False := by
  intro p1132 p629
  have p1277 : m.v 125 ≤ m.v 134 := Classical.byContradiction (fun tmp => c325240 m tmp)
  have p5843 : m.v 385 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326322 m tmp)
  have p5751 : m.v 376 ≤ m.v 152 := Classical.byContradiction (fun tmp => c326325 m tmp)
  have n5815 : ¬ m.v 122 = m.v 467 := (fun tmp => c325068 m tmp)
  have n7530 : ¬ m.v 123 = m.v 134 := (fun tmp => c325072 m tmp)
  have n5846 : ¬ m.v 134 = m.v 375 := (fun tmp => c326316 m tmp)
  have n5754 : ¬ m.v 143 = m.v 375 := (fun tmp => c326239 m tmp)
  have n7515 : ¬ m.v 122 = m.v 143 := (fun tmp => c325084 m tmp)
  have n1238 : ¬ m.q 1104 = 1 := (fun tmp => c324848 m tmp)
  have n5830 : ¬ m.v 132 = m.v 377 := (fun tmp => c325047 m tmp)
  have n5968 : ¬ m.v 123 = m.v 377 := (fun tmp => c325055 m tmp)
  have n5953 : ¬ m.v 122 = m.v 386 := (fun tmp => c325065 m tmp)
  have n5755 : ¬ m.v 152 = m.v 376 := (fun tmp => c326337 m tmp)
  have n7576 : ¬ m.v 124 = m.v 134 := (fun tmp => c325253 m tmp)
  have n7561 : ¬ m.v 122 = m.v 152 := (fun tmp => c325083 m tmp)
  have n6014 : ¬ m.v 124 = m.v 377 := (fun tmp => c325248 m tmp)
  have n5999 : ¬ m.v 122 = m.v 395 := (fun tmp => c325066 m tmp)
  have n5861 : ¬ m.v 122 = m.v 476 := (fun tmp => c325069 m tmp)
  have n5876 : ¬ m.v 133 = m.v 377 := (fun tmp => c325244 m tmp)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c325022 m tmp)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c324900 m tmp)
  have p645 : 1 < m.q 1024 := Classical.byContradiction (fun tmp => c2470 m p629 tmp)
  have p677 : 1 < m.q 1033 := Classical.byContradiction (fun tmp => c2504 m p645 tmp)
  have p693 : 1 < m.q 1034 := Classical.byContradiction (fun tmp => c2574 m p677 tmp)
  have p709 : 1 < m.q 1043 := Classical.byContradiction (fun tmp => c2608 m p693 tmp)
  have n1225 : ¬ m.v 314 ≤ m.v 152 := (fun tmp => c2641 m p709 tmp)
  have n7130 : ¬ m.v 314 ≤ m.v 376 := (fun tmp => neg_trans tmp p5751 n1225)
  have n7135 : ¬ m.v 314 = m.v 376 := (fun tmp => neg_eq_left tmp n7130)
  have n7222 : ¬ m.v 314 ≤ m.v 385 := (fun tmp => neg_trans tmp p5843 n1225)
  have n7227 : ¬ m.v 314 = m.v 385 := (fun tmp => neg_eq_left tmp n7222)
  have n1210 : ¬ m.v 305 ≤ m.v 143 := (fun tmp => c2609 m p693 tmp)
  have n5505 : ¬ m.v 314 ≤ m.v 143 := (fun tmp => c298341 m tmp n1210)
  have p661 : 1 < m.q 1025 := Classical.byContradiction (fun tmp => c2506 m p645 tmp)
  have n1180 : ¬ m.v 296 ≤ m.v 134 := (fun tmp => c2541 m p661 tmp)
  have n5183 : ¬ m.v 296 ≤ m.v 125 := (fun tmp => neg_trans tmp p1277 n1180)
  have n1195 : ¬ m.v 304 ≤ m.v 142 := (fun tmp => c2575 m p677 tmp)
  have p1196 : m.v 142 ≤ m.v 304 := Classical.byContradiction (fun tmp => neg_total tmp n1195)
  have n1165 : ¬ m.v 295 ≤ m.v 133 := (fun tmp => c2507 m p645 tmp)
  have p1166 : m.v 133 ≤ m.v 295 := Classical.byContradiction (fun tmp => neg_total tmp n1165)
  have n1138 : ¬ m.v 116 ≤ m.v 287 := (fun tmp => c2442 m p1132 tmp)
  have p1137 : m.v 287 ≤ m.v 116 := Classical.byContradiction (fun tmp => neg_total n1138 tmp)
  have n5984 : ¬ m.v 125 = m.v 375 := (fun tmp => c326349 m tmp p1132 p629)
  have n7546 : ¬ m.v 125 = m.v 132 := (fun tmp => c326363 m tmp p1132 p629)
  have p5663 : m.v 143 = m.v 377 := Classical.byContradiction (fun tmp => c305414 m n5846 n7515 n5953 n5968 n5830 n1238 tmp n5984 n5754 n7546 n1268 n7530 n5815)
  have p5659 : m.v 377 ≤ m.v 143 := Classical.byContradiction (fun tmp => neg_eq_right p5663 tmp)
  have n5656 : ¬ m.v 142 ≤ m.v 376 := (fun tmp => c324540 m tmp p5663)
  have p5383 : m.v 296 ≤ m.v 143 := Classical.byContradiction (fun tmp => c297292 m p5659 tmp)
  have n5704 : ¬ m.v 152 ≤ m.v 377 := (fun tmp => c315705 m tmp p5659)
  have n7084 : ¬ m.v 314 ≤ m.v 377 := (fun tmp => neg_trans tmp p5659 n5505)
  have n7036 : ¬ m.v 304 ≤ m.v 376 := (fun tmp => neg_trans p1196 tmp n5656)
  have n5428 : ¬ m.v 152 ≤ m.v 296 := (fun tmp => c315668 m tmp p5383)
  have n5709 : ¬ m.v 152 = m.v 377 := (fun tmp => neg_eq_left tmp n5704)
  have n7089 : ¬ m.v 314 = m.v 377 := (fun tmp => neg_eq_left tmp n7084)
  have n5433 : ¬ m.v 152 = m.v 296 := (fun tmp => neg_eq_left tmp n5428)
  have n7589 : ¬ m.v 295 ≤ m.v 287 := (fun tmp => c326362 m tmp n5433 p1132 p629)
  have n7594 : ¬ m.v 287 = m.v 295 := (fun tmp => neg_eq_right tmp n7589)
  have p7588 : m.v 287 ≤ m.v 295 := Classical.byContradiction (fun tmp => neg_total tmp n7589)
  have n7635 : ¬ m.v 304 ≤ m.v 287 := (fun tmp => c296550 m tmp n7589)
  have n7405 : ¬ m.v 376 ≤ m.v 287 := (fun tmp => c296667 m tmp n7589)
  have n7451 : ¬ m.v 385 ≤ m.v 287 := (fun tmp => c296732 m tmp n7589)
  have p7404 : m.v 287 ≤ m.v 376 := Classical.byContradiction (fun tmp => c295327 m p7588 tmp)
  have n7640 : ¬ m.v 287 = m.v 304 := (fun tmp => neg_eq_right tmp n7635)
  have n7410 : ¬ m.v 287 = m.v 376 := (fun tmp => neg_eq_right tmp n7405)
  have n7456 : ¬ m.v 287 = m.v 385 := (fun tmp => neg_eq_right tmp n7451)
  have n7411 : ¬ m.v 305 = m.v 466 := (fun tmp => c326348 m tmp n7135 n7089 n7410 p7404 p1137 p1166)
  have p7272 : m.v 296 = m.v 376 := Classical.byContradiction (fun tmp => c305435 m tmp n7089 n7594 n7135 n7410)
  have p7266 : m.v 296 ≤ m.v 376 := Classical.byContradiction (fun tmp => neg_eq_left p7272 tmp)
  have n7273 : ¬ m.v 305 = m.v 385 := (fun tmp => c20549 m p7272 tmp)
  have n7453 : ¬ m.v 466 ≤ m.v 296 := (fun tmp => c302590 m tmp p7266)
  have n6025 : ¬ m.v 376 ≤ m.v 125 := (fun tmp => neg_trans p7266 tmp n5183)
  have n5887 : ¬ m.v 376 ≤ m.v 134 := (fun tmp => neg_trans p7266 tmp n1180)
  have n7681 : ¬ m.v 304 ≤ m.v 296 := (fun tmp => neg_trans tmp p7266 n7036)
  have p7181 : m.v 314 = m.v 386 := Classical.byContradiction (fun tmp => c305436 m n7273 n7456 n7227 tmp n7640)
  have n7457 : ¬ m.v 296 = m.v 466 := (fun tmp => neg_eq_right tmp n7453)
  have n6030 : ¬ m.v 125 = m.v 376 := (fun tmp => neg_eq_right tmp n6025)
  have n5892 : ¬ m.v 134 = m.v 376 := (fun tmp => neg_eq_right tmp n5887)
  have n7686 : ¬ m.v 296 = m.v 304 := (fun tmp => neg_eq_right tmp n7681)
  have p7176 : m.v 314 ≤ m.v 386 := Classical.byContradiction (fun tmp => neg_eq_left p7181 tmp)
  have p7592 : m.v 125 = m.v 133 := Classical.byContradiction (fun tmp => c305415 m n5892 n5755 n1253 n5709 n1268 n5876 n5861 n5999 n6014 n6030 n7561 n7576 tmp)
  have n7315 : ¬ m.v 467 ≤ m.v 314 := (fun tmp => c303204 m tmp p7176)
  have n7583 : ¬ m.outer 3392 := (fun tmp => c21486 m p7592 tmp p7588)
  have n7319 : ¬ m.v 314 = m.v 467 := (fun tmp => neg_eq_right tmp n7315)
  have n7591 : ¬ m.v 466 ≤ m.v 386 := (fun tmp => c21489 m p7592 n7583 tmp)
  have p7365 : m.v 314 = m.v 466 := Classical.byContradiction (fun tmp => c305437 m n7411 n7319 tmp n7457 n7686)
  have n7361 : ¬ m.v 466 ≤ m.v 314 := (fun tmp => neg_trans tmp p7176 n7591)
  exact neg_eq_right p7365 n7361

theorem c326365 (m : Model) : 1 < m.q 1023 → m.q 1743 < 1 → False := by
  intro p629 p1401
  have p4781 : m.v 203 ≤ m.v 132 := Classical.byContradiction (fun tmp => c325074 m tmp)
  have p4735 : m.v 204 ≤ m.v 132 := Classical.byContradiction (fun tmp => c325071 m tmp)
  have p1391 : m.v 284 ≤ m.v 194 := Classical.byContradiction (fun tmp => c324646 m tmp)
  have p1395 : m.v 203 ≤ m.v 194 := Classical.byContradiction (fun tmp => c324648 m tmp)
  have n1388 : ¬ m.q 1742 = 1 := (fun tmp => c324632 m tmp)
  have n6397 : ¬ m.v 206 = m.v 284 := (fun tmp => c324660 m tmp)
  have n6259 : ¬ m.v 215 = m.v 284 := (fun tmp => c324659 m tmp)
  have n6229 : ¬ m.v 195 = m.v 386 := (fun tmp => c326306 m tmp)
  have n1404 : ¬ m.v 204 ≤ m.v 285 := (fun tmp => c3028 m p1401 tmp)
  have n6482 : ¬ m.v 206 ≤ m.v 285 := (fun tmp => c317189 m tmp n1404)
  have n6489 : ¬ m.v 206 = m.v 285 := (fun tmp => neg_eq_left tmp n6482)
  have n6254 : ¬ m.v 224 ≤ m.v 285 := (fun tmp => c317324 m tmp n1404)
  have n6260 : ¬ m.v 224 = m.v 285 := (fun tmp => neg_eq_left tmp n6254)
  have n1410 : ¬ m.v 195 ≤ m.v 204 := (fun tmp => c3040 m p1401 tmp)
  have p1409 : m.v 204 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_total n1410 tmp)
  have n1406 : ¬ m.v 195 ≤ m.v 285 := (fun tmp => c3032 m p1401 tmp)
  have p1405 : m.v 285 ≤ m.v 195 := Classical.byContradiction (fun tmp => neg_total n1406 tmp)
  have p1149 : 1 < m.q 1752 := Classical.byContradiction (fun tmp => c2466 m p629 tmp)
  have n1150 : ¬ m.v 294 ≤ m.v 132 := (fun tmp => c2471 m p629 tmp)
  have p1164 : 1 < m.q 1753 := Classical.byContradiction (fun tmp => c3120 m p1149 tmp)
  have n1447 : ¬ m.v 294 ≤ m.v 195 := (fun tmp => c3125 m p1149 tmp)
  have n1449 : ¬ m.v 294 ≤ m.v 194 := (fun tmp => c3129 m p1149 tmp)
  have p1151 : m.v 132 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1150)
  have n5549 : ¬ m.v 296 ≤ m.v 132 := (fun tmp => c295874 m tmp n1150)
  have n5457 : ¬ m.v 305 ≤ m.v 132 := (fun tmp => c295957 m tmp n1150)
  have p1194 : 1 < m.q 1762 := Classical.byContradiction (fun tmp => c3152 m p1164 tmp)
  have p1179 : 1 < m.q 1754 := Classical.byContradiction (fun tmp => c3154 m p1164 tmp)
  have p1448 : m.v 195 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1447)
  have n1505 : ¬ m.v 305 ≤ m.v 195 := (fun tmp => c295963 m tmp n1447)
  have p1450 : m.v 194 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1449)
  have n6222 : ¬ m.v 377 ≤ m.v 194 := (fun tmp => c296057 m tmp n1449)
  have p6098 : m.v 204 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_trans p4735 p1151 tmp)
  have p6144 : m.v 203 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_trans p4781 p1151 tmp)
  have n6237 : ¬ m.v 296 ≤ m.v 203 := (fun tmp => neg_trans tmp p4781 n5549)
  have n6239 : ¬ m.v 305 ≤ m.v 204 := (fun tmp => neg_trans tmp p4735 n5457)
  have p1209 : 1 < m.q 1763 := Classical.byContradiction (fun tmp => c3218 m p1194 tmp)
  have n1472 : ¬ m.q 1754 = 1 := (fun tmp => c3181 m p1179 tmp)
  have n1483 : ¬ m.v 197 ≤ m.v 194 := (fun tmp => c3207 m p1179 tmp)
  have p6083 : m.v 195 ≤ m.v 375 := Classical.byContradiction (fun tmp => c316401 m tmp p1448)
  have n1500 : ¬ m.q 1763 = 1 := (fun tmp => c3262 m tmp n1505)
  have p6129 : m.v 194 ≤ m.v 375 := Classical.byContradiction (fun tmp => c316058 m tmp p1450)
  have n6228 : ¬ m.v 194 = m.v 377 := (fun tmp => neg_eq_right tmp n6222)
  have n6107 : ¬ m.v 206 = m.v 296 := (fun tmp => c16978 m tmp p6098)
  have n6153 : ¬ m.v 206 = m.v 305 := (fun tmp => c17118 m tmp p6144)
  have n6243 : ¬ m.v 203 = m.v 296 := (fun tmp => neg_eq_right tmp n6237)
  have n6244 : ¬ m.v 204 = m.v 305 := (fun tmp => neg_eq_right tmp n6239)
  have n1511 : ¬ m.v 197 ≤ m.v 195 := (fun tmp => c3271 m p1209 tmp)
  have p1484 : m.v 194 ≤ m.v 197 := Classical.byContradiction (fun tmp => neg_total tmp n1483)
  have n6666 : ¬ m.v 197 ≤ m.v 284 := (fun tmp => neg_trans tmp p1391 n1483)
  have n7126 : ¬ m.v 197 ≤ m.v 203 := (fun tmp => neg_trans tmp p1395 n1483)
  have n6092 : ¬ m.v 197 = m.v 377 := (fun tmp => c16938 m tmp p6083)
  have n6138 : ¬ m.v 197 = m.v 386 := (fun tmp => c17078 m tmp p6129)
  have p1512 : m.v 195 ≤ m.v 197 := Classical.byContradiction (fun tmp => neg_total tmp n1511)
  have n6758 : ¬ m.v 197 ≤ m.v 285 := (fun tmp => neg_trans tmp p1405 n1511)
  have n7218 : ¬ m.v 197 ≤ m.v 204 := (fun tmp => neg_trans tmp p1409 n1511)
  have n6673 : ¬ m.v 197 = m.v 284 := (fun tmp => neg_eq_left tmp n6666)
  have n7133 : ¬ m.v 197 = m.v 203 := (fun tmp => neg_eq_left tmp n7126)
  have n6765 : ¬ m.v 197 = m.v 285 := (fun tmp => neg_eq_left tmp n6758)
  have n7225 : ¬ m.v 197 = m.v 204 := (fun tmp => neg_eq_left tmp n7218)
  have n1132 : ¬ m.q 1016 < 1 := (fun tmp => c326364 m tmp p629)
  have p1134 : 1 < m.q 1745 := Classical.byContradiction (fun tmp => c2433 m n1132 tmp)
  have n1430 : ¬ m.q 1745 = 1 := (fun tmp => c3085 m p1134 tmp)
  have n1431 : ¬ m.v 287 ≤ m.v 206 := (fun tmp => c3089 m p1134 tmp)
  have n1433 : ¬ m.v 287 ≤ m.v 197 := (fun tmp => c3093 m p1134 tmp)
  have n1435 : ¬ m.v 287 ≤ m.v 193 := (fun tmp => c3097 m p1134 tmp)
  have n1437 : ¬ m.v 206 ≤ m.v 197 := (fun tmp => c3101 m p1134 tmp)
  have n1439 : ¬ m.v 206 ≤ m.v 193 := (fun tmp => c3105 m p1134 tmp)
  have n6467 : ¬ m.v 287 ≤ m.v 204 := (fun tmp => c321443 m tmp n1431)
  have n6375 : ¬ m.v 287 ≤ m.v 203 := (fun tmp => c321436 m tmp n1431)
  have n6743 : ¬ m.v 287 ≤ m.v 195 := (fun tmp => neg_trans tmp p1512 n1433)
  have n6651 : ¬ m.v 287 ≤ m.v 194 := (fun tmp => neg_trans tmp p1484 n1433)
  have n6636 : ¬ m.v 296 ≤ m.v 193 := (fun tmp => c295355 m tmp n1435)
  have n6728 : ¬ m.v 305 ≤ m.v 193 := (fun tmp => c295401 m tmp n1435)
  have n6360 : ¬ m.v 377 ≤ m.v 193 := (fun tmp => c295488 m tmp n1435)
  have n6452 : ¬ m.v 386 ≤ m.v 193 := (fun tmp => c295529 m tmp n1435)
  have n7203 : ¬ m.v 206 ≤ m.v 195 := (fun tmp => neg_trans tmp p1512 n1437)
  have n7111 : ¬ m.v 206 ≤ m.v 194 := (fun tmp => neg_trans tmp p1484 n1437)
  have n7188 : ¬ m.v 224 ≤ m.v 193 := (fun tmp => c318223 m n1439 tmp)
  have n7096 : ¬ m.v 215 ≤ m.v 193 := (fun tmp => c318183 m tmp n1439)
  have n6473 : ¬ m.v 204 = m.v 287 := (fun tmp => neg_eq_right tmp n6467)
  have n6381 : ¬ m.v 203 = m.v 287 := (fun tmp => neg_eq_right tmp n6375)
  have n6749 : ¬ m.v 195 = m.v 287 := (fun tmp => neg_eq_right tmp n6743)
  have n6657 : ¬ m.v 194 = m.v 287 := (fun tmp => neg_eq_right tmp n6651)
  have n6642 : ¬ m.v 193 = m.v 296 := (fun tmp => neg_eq_right tmp n6636)
  have n6734 : ¬ m.v 193 = m.v 305 := (fun tmp => neg_eq_right tmp n6728)
  have n6366 : ¬ m.v 193 = m.v 377 := (fun tmp => neg_eq_right tmp n6360)
  have n6458 : ¬ m.v 193 = m.v 386 := (fun tmp => neg_eq_right tmp n6452)
  have n7209 : ¬ m.v 195 = m.v 206 := (fun tmp => neg_eq_right tmp n7203)
  have n7117 : ¬ m.v 194 = m.v 206 := (fun tmp => neg_eq_right tmp n7111)
  have n7194 : ¬ m.v 193 = m.v 224 := (fun tmp => neg_eq_right tmp n7188)
  have n7102 : ¬ m.v 193 = m.v 215 := (fun tmp => neg_eq_right tmp n7096)
  have p6123 : m.v 215 = m.v 287 := Classical.byContradiction (fun tmp => c305420 m n6381 n7117 n1472 n1430 n6092 n6107 n6228 n6243 n6259 tmp n7102 n6397 n6366 n6657 n1388 n6642 n7133 n6673)
  have p6169 : m.v 224 = m.v 287 := Classical.byContradiction (fun tmp => c305422 m n6473 n6749 n6489 n1500 n6153 n6138 n6229 n6244 n6260 n6765 tmp n7194 n1430 n6458 n6734 n7209 n7225)
  have p6119 : m.v 287 ≤ m.v 215 := Classical.byContradiction (fun tmp => neg_eq_right p6123 tmp)
  have p6164 : m.v 224 ≤ m.v 287 := Classical.byContradiction (fun tmp => neg_eq_left p6169 tmp)
  exact c320570 m p6164 p6119

theorem c326366 (m : Model) : ¬ m.q 1016 < 1 → m.v 285 ≤ m.v 193 → False := by
  intro n1132 p1407
  have p1399 : m.v 194 ≤ m.v 193 := Classical.byContradiction (fun tmp => c324650 m tmp)
  have p1393 : m.v 284 ≤ m.v 193 := Classical.byContradiction (fun tmp => c324647 m tmp)
  have p1397 : m.v 203 ≤ m.v 193 := Classical.byContradiction (fun tmp => c324649 m tmp)
  have p4873 : m.v 203 ≤ m.v 134 := Classical.byContradiction (fun tmp => c325263 m tmp)
  have n1388 : ¬ m.q 1742 = 1 := (fun tmp => c324632 m tmp)
  have n6397 : ¬ m.v 206 = m.v 284 := (fun tmp => c324660 m tmp)
  have n6259 : ¬ m.v 215 = m.v 284 := (fun tmp => c324659 m tmp)
  have n6229 : ¬ m.v 195 = m.v 386 := (fun tmp => c326306 m tmp)
  have n1104 : ¬ 1 < m.q 1743 := (fun tmp => c3035 m tmp p1407)
  have p1401 : m.q 1743 < 1 := Classical.byContradiction (fun tmp => c305326 m n1104 tmp)
  have n1404 : ¬ m.v 204 ≤ m.v 285 := (fun tmp => c3028 m p1401 tmp)
  have n6482 : ¬ m.v 206 ≤ m.v 285 := (fun tmp => c317189 m tmp n1404)
  have n6489 : ¬ m.v 206 = m.v 285 := (fun tmp => neg_eq_left tmp n6482)
  have n6254 : ¬ m.v 224 ≤ m.v 285 := (fun tmp => c317324 m tmp n1404)
  have n6260 : ¬ m.v 224 = m.v 285 := (fun tmp => neg_eq_left tmp n6254)
  have n1414 : ¬ m.v 193 ≤ m.v 195 := (fun tmp => c3048 m p1401 tmp)
  have p1413 : m.v 195 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_total n1414 tmp)
  have n1412 : ¬ m.v 193 ≤ m.v 204 := (fun tmp => c3044 m p1401 tmp)
  have p1411 : m.v 204 ≤ m.v 193 := Classical.byContradiction (fun tmp => neg_total n1412 tmp)
  have p1134 : 1 < m.q 1745 := Classical.byContradiction (fun tmp => c2433 m n1132 tmp)
  have p661 : 1 < m.q 1025 := Classical.byContradiction (fun tmp => c2435 m n1132 tmp)
  have n1430 : ¬ m.q 1745 = 1 := (fun tmp => c3085 m p1134 tmp)
  have p1179 : 1 < m.q 1754 := Classical.byContradiction (fun tmp => c3088 m p1134 tmp)
  have n1431 : ¬ m.v 287 ≤ m.v 206 := (fun tmp => c3089 m p1134 tmp)
  have n1433 : ¬ m.v 287 ≤ m.v 197 := (fun tmp => c3093 m p1134 tmp)
  have n1435 : ¬ m.v 287 ≤ m.v 193 := (fun tmp => c3097 m p1134 tmp)
  have n1439 : ¬ m.v 206 ≤ m.v 193 := (fun tmp => c3105 m p1134 tmp)
  have n1441 : ¬ m.v 197 ≤ m.v 193 := (fun tmp => c3109 m p1134 tmp)
  have n1180 : ¬ m.v 296 ≤ m.v 134 := (fun tmp => c2541 m p661 tmp)
  have n1472 : ¬ m.q 1754 = 1 := (fun tmp => c3181 m p1179 tmp)
  have p1209 : 1 < m.q 1763 := Classical.byContradiction (fun tmp => c3186 m p1179 tmp)
  have n1477 : ¬ m.v 296 ≤ m.v 194 := (fun tmp => c3195 m p1179 tmp)
  have n6103 : ¬ m.v 296 ≤ m.v 206 := (fun tmp => c295361 m tmp n1431)
  have n6149 : ¬ m.v 305 ≤ m.v 206 := (fun tmp => c295407 m tmp n1431)
  have n6467 : ¬ m.v 287 ≤ m.v 204 := (fun tmp => c321443 m tmp n1431)
  have n6375 : ¬ m.v 287 ≤ m.v 203 := (fun tmp => c321436 m tmp n1431)
  have n6088 : ¬ m.v 377 ≤ m.v 197 := (fun tmp => c295490 m tmp n1433)
  have n6134 : ¬ m.v 386 ≤ m.v 197 := (fun tmp => c295531 m tmp n1433)
  have n6636 : ¬ m.v 296 ≤ m.v 193 := (fun tmp => c295355 m tmp n1435)
  have n6728 : ¬ m.v 305 ≤ m.v 193 := (fun tmp => c295401 m tmp n1435)
  have n6360 : ¬ m.v 377 ≤ m.v 193 := (fun tmp => c295488 m tmp n1435)
  have n6452 : ¬ m.v 386 ≤ m.v 193 := (fun tmp => c295529 m tmp n1435)
  have n6743 : ¬ m.v 287 ≤ m.v 195 := (fun tmp => neg_trans tmp p1413 n1435)
  have n6651 : ¬ m.v 287 ≤ m.v 194 := (fun tmp => neg_trans tmp p1399 n1435)
  have n7188 : ¬ m.v 224 ≤ m.v 193 := (fun tmp => c318223 m n1439 tmp)
  have n7096 : ¬ m.v 215 ≤ m.v 193 := (fun tmp => c318183 m tmp n1439)
  have n7203 : ¬ m.v 206 ≤ m.v 195 := (fun tmp => neg_trans tmp p1413 n1439)
  have n7111 : ¬ m.v 206 ≤ m.v 194 := (fun tmp => neg_trans tmp p1399 n1439)
  have n6758 : ¬ m.v 197 ≤ m.v 285 := (fun tmp => neg_trans tmp p1407 n1441)
  have n7218 : ¬ m.v 197 ≤ m.v 204 := (fun tmp => neg_trans tmp p1411 n1441)
  have n6666 : ¬ m.v 197 ≤ m.v 284 := (fun tmp => neg_trans tmp p1393 n1441)
  have n7126 : ¬ m.v 197 ≤ m.v 203 := (fun tmp => neg_trans tmp p1397 n1441)
  have n6237 : ¬ m.v 296 ≤ m.v 203 := (fun tmp => neg_trans tmp p4873 n1180)
  have n1500 : ¬ m.q 1763 = 1 := (fun tmp => c3245 m p1209 tmp)
  have n6222 : ¬ m.v 377 ≤ m.v 194 := (fun tmp => c297295 m tmp n1477)
  have n6107 : ¬ m.v 206 = m.v 296 := (fun tmp => neg_eq_right tmp n6103)
  have n6153 : ¬ m.v 206 = m.v 305 := (fun tmp => neg_eq_right tmp n6149)
  have n6239 : ¬ m.v 305 ≤ m.v 204 := (fun tmp => c321789 m tmp n6149)
  have n6473 : ¬ m.v 204 = m.v 287 := (fun tmp => neg_eq_right tmp n6467)
  have n6381 : ¬ m.v 203 = m.v 287 := (fun tmp => neg_eq_right tmp n6375)
  have n6092 : ¬ m.v 197 = m.v 377 := (fun tmp => neg_eq_right tmp n6088)
  have n6138 : ¬ m.v 197 = m.v 386 := (fun tmp => neg_eq_right tmp n6134)
  have n6642 : ¬ m.v 193 = m.v 296 := (fun tmp => neg_eq_right tmp n6636)
  have n6734 : ¬ m.v 193 = m.v 305 := (fun tmp => neg_eq_right tmp n6728)
  have n6366 : ¬ m.v 193 = m.v 377 := (fun tmp => neg_eq_right tmp n6360)
  have n6458 : ¬ m.v 193 = m.v 386 := (fun tmp => neg_eq_right tmp n6452)
  have n6749 : ¬ m.v 195 = m.v 287 := (fun tmp => neg_eq_right tmp n6743)
  have n6657 : ¬ m.v 194 = m.v 287 := (fun tmp => neg_eq_right tmp n6651)
  have n7194 : ¬ m.v 193 = m.v 224 := (fun tmp => neg_eq_right tmp n7188)
  have n7102 : ¬ m.v 193 = m.v 215 := (fun tmp => neg_eq_right tmp n7096)
  have n7209 : ¬ m.v 195 = m.v 206 := (fun tmp => neg_eq_right tmp n7203)
  have n7117 : ¬ m.v 194 = m.v 206 := (fun tmp => neg_eq_right tmp n7111)
  have n6765 : ¬ m.v 197 = m.v 285 := (fun tmp => neg_eq_left tmp n6758)
  have n7225 : ¬ m.v 197 = m.v 204 := (fun tmp => neg_eq_left tmp n7218)
  have n6673 : ¬ m.v 197 = m.v 284 := (fun tmp => neg_eq_left tmp n6666)
  have n7133 : ¬ m.v 197 = m.v 203 := (fun tmp => neg_eq_left tmp n7126)
  have n6243 : ¬ m.v 203 = m.v 296 := (fun tmp => neg_eq_right tmp n6237)
  have n6228 : ¬ m.v 194 = m.v 377 := (fun tmp => neg_eq_right tmp n6222)
  have n6244 : ¬ m.v 204 = m.v 305 := (fun tmp => neg_eq_right tmp n6239)
  have p6123 : m.v 215 = m.v 287 := Classical.byContradiction (fun tmp => c305420 m n6381 n7117 n1472 n1430 n6092 n6107 n6228 n6243 n6259 tmp n7102 n6397 n6366 n6657 n1388 n6642 n7133 n6673)
  have p6169 : m.v 224 = m.v 287 := Classical.byContradiction (fun tmp => c305422 m n6473 n6749 n6489 n1500 n6153 n6138 n6229 n6244 n6260 n6765 tmp n7194 n1430 n6458 n6734 n7209 n7225)
  have p6119 : m.v 287 ≤ m.v 215 := Classical.byContradiction (fun tmp => neg_eq_right p6123 tmp)
  have p6164 : m.v 224 ≤ m.v 287 := Classical.byContradiction (fun tmp => neg_eq_left p6169 tmp)
  exact c320570 m p6164 p6119


end RectangularCircumradii.Signed.Nine
