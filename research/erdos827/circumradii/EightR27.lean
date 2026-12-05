import EightR26

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c107228 (m : Model) : m.v 83 ≤ m.v 15 → ¬ m.hi 1263 → False := by
  intro p1604 n649
  have n1239 : ¬ m.v 93 ≤ m.v 47 := (fun tmp => c107224 m tmp n649)
  have n1243 : ¬ m.v 47 = m.v 93 := (fun tmp => neg_eq_right tmp n1239)
  have n2750 : ¬ m.v 15 ≤ m.v 29 := (fun tmp => c107218 m tmp n649)
  have n2749 : ¬ m.v 15 = m.v 29 := (fun tmp => neg_eq_left tmp n2750)
  have n396 : ¬ m.hi 751 := (fun tmp => c697 m tmp n649)
  have n316 : ¬ m.hi 239 := (fun tmp => c417 m tmp n396)
  have n180 : ¬ m.hi 175 := (fun tmp => c331 m tmp n316)
  have n328 : ¬ m.v 21 ≤ m.v 23 := (fun tmp => c344 m n180 tmp)
  have p2971 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c107217 m tmp n649)
  have p2972 : m.v 21 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_left p2971 tmp)
  have n3047 : ¬ m.v 28 ≤ m.v 23 := (fun tmp => neg_trans p2972 tmp n328)
  have n3045 : ¬ m.v 23 = m.v 28 := (fun tmp => neg_eq_right tmp n3047)
  have p1606 : m.v 39 ≤ m.v 156 := Classical.byContradiction (fun tmp => c107112 m tmp n3045 n649)
  have n315 : ¬ m.hi 687 := (fun tmp => c612 m tmp n396)
  have n287 : ¬ m.hi 679 := (fun tmp => c585 m tmp n315)
  have n246 : ¬ m.hi 671 := (fun tmp => c542 m tmp n287)
  have n233 : ¬ m.hi 670 := (fun tmp => c529 m tmp n246)
  have n220 : ¬ m.hi 669 := (fun tmp => c515 m tmp n233)
  have n496 : ¬ m.v 85 ≤ m.v 93 := (fun tmp => c523 m n220 tmp)
  have n273 : ¬ m.hi 678 := (fun tmp => c571 m tmp n287)
  have n259 : ¬ m.hi 677 := (fun tmp => c556 m tmp n273)
  have n536 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c568 m n259 tmp)
  have p535 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n536 tmp)
  have n2962 : ¬ m.v 84 ≤ m.v 93 := (fun tmp => neg_trans p535 tmp n496)
  have p1715 : m.v 84 ≤ m.v 15 := Classical.byContradiction (fun tmp => c107177 m tmp n649)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => neg_trans p1715 tmp n2962)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n409 : ¬ m.v 29 ≤ m.v 31 := (fun tmp => c431 m n316 tmp)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c102967 m tmp n409)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have n405 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c427 m n316 tmp)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c103343 m tmp n405)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have n661 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c711 m n396 tmp)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c104796 m tmp n661)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n1408 : ¬ m.v 29 ≤ m.v 95 := (fun tmp => c104869 m tmp n661)
  have n1414 : ¬ m.v 29 = m.v 95 := (fun tmp => neg_eq_left tmp n1408)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n1225 : ¬ m.v 29 ≤ m.v 111 := (fun tmp => c104872 m tmp n659)
  have n1230 : ¬ m.v 29 = m.v 111 := (fun tmp => neg_eq_left tmp n1225)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c105075 m tmp n657)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n1153 : ¬ m.v 31 ≤ m.v 111 := (fun tmp => c105175 m tmp n657)
  have n1157 : ¬ m.v 31 = m.v 111 := (fun tmp => neg_eq_left tmp n1153)
  have n780 : ¬ m.v 157 ≤ m.v 239 := (fun tmp => c842 m n649 tmp)
  have n1213 : ¬ m.v 13 ≤ m.v 239 := (fun tmp => c105793 m n780 tmp)
  have n1218 : ¬ m.v 13 = m.v 239 := (fun tmp => neg_eq_left tmp n1213)
  have n778 : ¬ m.v 159 ≤ m.v 239 := (fun tmp => c840 m n649 tmp)
  have n1141 : ¬ m.v 15 ≤ m.v 239 := (fun tmp => c106088 m tmp n778)
  have n1145 : ¬ m.v 15 = m.v 239 := (fun tmp => neg_eq_left tmp n1141)
  have n1396 : ¬ m.v 11 ≤ m.v 239 := (fun tmp => c106063 m tmp n778)
  have n1402 : ¬ m.v 11 = m.v 239 := (fun tmp => neg_eq_left tmp n1396)
  have n1170 : ¬ m.v 47 = m.v 95 := (fun tmp => c107225 m tmp p1604 n649)
  have p1427 : m.v 31 = m.v 93 := Classical.byContradiction (fun tmp => c7295 m n1145 n1157 n1170 n1218 n1230 n1243 n1402 n1414 tmp n1985 n1997 n2009 n2725 n2737 n2749)
  have p2528 : m.v 15 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107226 m tmp p1427 n649)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c101549 m tmp p2528)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have p1602 : m.v 15 = m.v 83 := Classical.byContradiction (fun tmp => c107196 m n2342 tmp n649)
  have p1605 : m.outer 159 := Classical.byContradiction (fun tmp => c107227 m tmp p1604 n649)
  exact c2655 m p1602 p1605 p1606

theorem c107229 (m : Model) : ¬ m.hi 1263 → False := by
  intro n649
  have n1604 : ¬ m.v 83 ≤ m.v 15 := (fun tmp => c107228 m tmp n649)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have p2342 : m.v 15 = m.v 19 := Classical.byContradiction (fun tmp => c107196 m tmp n1602 n649)
  exact neg_eq_right p2342 n2344

theorem c107230 (m : Model) : ¬ m.hi 1327 → False := by
  intro n688
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c835 m p649 n688

theorem c107231 (m : Model) : ¬ m.hi 1271 → False := by
  intro n662
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c836 m p649 n662

theorem c107232 (m : Model) : m.v 239 ≤ m.v 175 → False := by
  intro p775
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c837 m p649 p775

theorem c107233 (m : Model) : m.v 239 ≤ m.v 159 → False := by
  intro p777
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c839 m p649 p777

theorem c107234 (m : Model) : m.v 239 ≤ m.v 157 → False := by
  intro p779
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c841 m p649 p779

theorem c107235 (m : Model) : m.v 175 ≤ m.v 159 → False := by
  intro p781
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c843 m p649 p781

theorem c107236 (m : Model) : m.v 175 ≤ m.v 157 → False := by
  intro p783
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c845 m p649 p783

theorem c107237 (m : Model) : m.v 159 ≤ m.v 157 → False := by
  intro p785
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c107229 m tmp)
  exact c847 m p649 p785

theorem c107238 (m : Model) : ¬ m.hi 1839 → False := by
  intro n812
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c876 m p688 n812

theorem c107239 (m : Model) : ¬ m.hi 1335 → False := by
  intro n701
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c877 m p688 n701

theorem c107240 (m : Model) : m.v 303 ≤ m.v 175 → False := by
  intro p813
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c878 m p688 p813

theorem c107241 (m : Model) : m.v 303 ≤ m.v 167 → False := by
  intro p815
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c880 m p688 p815

theorem c107243 (m : Model) : m.v 175 ≤ m.v 167 → False := by
  intro p819
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c884 m p688 p819

theorem c107244 (m : Model) : m.v 175 ≤ m.v 165 → False := by
  intro p821
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c886 m p688 p821

theorem c107245 (m : Model) : m.v 167 ≤ m.v 165 → False := by
  intro p823
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c107230 m tmp)
  exact c888 m p688 p823

theorem c107246 (m : Model) : m.v 247 ≤ m.v 183 → False := by
  intro p787
  have p662 : m.hi 1271 := Classical.byContradiction (fun tmp => c107231 m tmp)
  exact c850 m p662 p787

theorem c107247 (m : Model) : m.v 247 ≤ m.v 159 → False := by
  intro p789
  have p662 : m.hi 1271 := Classical.byContradiction (fun tmp => c107231 m tmp)
  exact c852 m p662 p789

theorem c107249 (m : Model) : m.v 183 ≤ m.v 159 → False := by
  intro p793
  have p662 : m.hi 1271 := Classical.byContradiction (fun tmp => c107231 m tmp)
  exact c856 m p662 p793

theorem c107251 (m : Model) : m.v 159 ≤ m.v 158 → False := by
  intro p797
  have p662 : m.hi 1271 := Classical.byContradiction (fun tmp => c107231 m tmp)
  exact c860 m p662 p797

theorem c107252 (m : Model) : ¬ m.v 175 ≤ m.v 239 → False := by
  intro n776
  have n775 : ¬ m.v 239 ≤ m.v 175 := (fun tmp => c107232 m tmp)
  exact neg_total n776 n775

theorem c107253 (m : Model) : ¬ m.v 159 ≤ m.v 239 → False := by
  intro n778
  have n777 : ¬ m.v 239 ≤ m.v 159 := (fun tmp => c107233 m tmp)
  exact neg_total n778 n777

theorem c107254 (m : Model) : ¬ m.v 157 ≤ m.v 239 → False := by
  intro n780
  have n779 : ¬ m.v 239 ≤ m.v 157 := (fun tmp => c107234 m tmp)
  exact neg_total n780 n779

theorem c107255 (m : Model) : ¬ m.v 159 ≤ m.v 175 → False := by
  intro n782
  have n781 : ¬ m.v 175 ≤ m.v 159 := (fun tmp => c107235 m tmp)
  exact neg_total n782 n781

theorem c107256 (m : Model) : ¬ m.v 157 ≤ m.v 175 → False := by
  intro n784
  have n783 : ¬ m.v 175 ≤ m.v 157 := (fun tmp => c107236 m tmp)
  exact neg_total n784 n783

theorem c107257 (m : Model) : ¬ m.v 157 ≤ m.v 159 → False := by
  intro n786
  have n785 : ¬ m.v 159 ≤ m.v 157 := (fun tmp => c107237 m tmp)
  exact neg_total n786 n785

theorem c107258 (m : Model) : m.v 31 ≤ m.v 157 → False := by
  intro p1791
  have n785 : ¬ m.v 159 ≤ m.v 157 := (fun tmp => c107237 m tmp)
  exact c106160 m p1791 n785

theorem c107259 (m : Model) : m.v 23 ≤ m.v 157 → False := by
  intro p2013
  have n785 : ¬ m.v 159 ≤ m.v 157 := (fun tmp => c107237 m tmp)
  exact c106125 m p2013 n785

theorem c107260 (m : Model) : ¬ m.hi 1847 → False := by
  intro n825
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c930 m p812 n825

theorem c107261 (m : Model) : m.v 303 ≤ m.v 239 → False := by
  intro p863
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c931 m p812 p863

theorem c107262 (m : Model) : m.v 303 ≤ m.v 231 → False := by
  intro p865
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c933 m p812 p865

theorem c107263 (m : Model) : m.v 303 ≤ m.v 229 → False := by
  intro p867
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c935 m p812 p867

theorem c107264 (m : Model) : m.v 239 ≤ m.v 231 → False := by
  intro p869
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c937 m p812 p869

theorem c107265 (m : Model) : m.v 239 ≤ m.v 229 → False := by
  intro p871
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c939 m p812 p871

theorem c107266 (m : Model) : m.v 231 ≤ m.v 229 → False := by
  intro p873
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c107238 m tmp)
  exact c941 m p812 p873

theorem c107267 (m : Model) : ¬ m.hi 1399 → False := by
  intro n714
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c107239 m tmp)
  exact c891 m p701 n714

theorem c107268 (m : Model) : m.v 311 ≤ m.v 183 → False := by
  intro p826
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c107239 m tmp)
  exact c892 m p701 p826

theorem c107270 (m : Model) : m.v 311 ≤ m.v 166 → False := by
  intro p830
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c107239 m tmp)
  exact c896 m p701 p830

theorem c107271 (m : Model) : m.v 183 ≤ m.v 167 → False := by
  intro p832
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c107239 m tmp)
  exact c898 m p701 p832

theorem c107272 (m : Model) : m.v 183 ≤ m.v 166 → False := by
  intro p834
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c107239 m tmp)
  exact c900 m p701 p834

theorem c107273 (m : Model) : m.v 167 ≤ m.v 166 → False := by
  intro p836
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c107239 m tmp)
  exact c902 m p701 p836

theorem c107274 (m : Model) : ¬ m.v 175 ≤ m.v 303 → False := by
  intro n814
  have n813 : ¬ m.v 303 ≤ m.v 175 := (fun tmp => c107240 m tmp)
  exact neg_total n814 n813

theorem c107275 (m : Model) : ¬ m.v 167 ≤ m.v 303 → False := by
  intro n816
  have n815 : ¬ m.v 303 ≤ m.v 167 := (fun tmp => c107241 m tmp)
  exact neg_total n816 n815

theorem c107277 (m : Model) : ¬ m.v 167 ≤ m.v 175 → False := by
  intro n820
  have n819 : ¬ m.v 175 ≤ m.v 167 := (fun tmp => c107243 m tmp)
  exact neg_total n820 n819

theorem c107278 (m : Model) : ¬ m.v 165 ≤ m.v 175 → False := by
  intro n822
  have n821 : ¬ m.v 175 ≤ m.v 165 := (fun tmp => c107244 m tmp)
  exact neg_total n822 n821

theorem c107279 (m : Model) : ¬ m.v 165 ≤ m.v 167 → False := by
  intro n824
  have n823 : ¬ m.v 167 ≤ m.v 165 := (fun tmp => c107245 m tmp)
  exact neg_total n824 n823

theorem c107280 (m : Model) : ¬ m.v 183 ≤ m.v 247 → False := by
  intro n788
  have n787 : ¬ m.v 247 ≤ m.v 183 := (fun tmp => c107246 m tmp)
  exact neg_total n788 n787

theorem c107281 (m : Model) : ¬ m.v 159 ≤ m.v 247 → False := by
  intro n790
  have n789 : ¬ m.v 247 ≤ m.v 159 := (fun tmp => c107247 m tmp)
  exact neg_total n790 n789

theorem c107283 (m : Model) : ¬ m.v 159 ≤ m.v 183 → False := by
  intro n794
  have n793 : ¬ m.v 183 ≤ m.v 159 := (fun tmp => c107249 m tmp)
  exact neg_total n794 n793

theorem c107285 (m : Model) : ¬ m.v 158 ≤ m.v 159 → False := by
  intro n798
  have n797 : ¬ m.v 159 ≤ m.v 158 := (fun tmp => c107251 m tmp)
  exact neg_total n798 n797

theorem c107287 (m : Model) : m.v 23 ≤ m.v 158 → False := by
  intro p2050
  have n797 : ¬ m.v 159 ≤ m.v 158 := (fun tmp => c107251 m tmp)
  exact c106126 m p2050 n797

theorem c107288 (m : Model) : m.v 239 ≤ m.v 165 → False := by
  intro p3039
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have n821 : ¬ m.v 175 ≤ m.v 165 := (fun tmp => c107244 m tmp)
  exact neg_trans p776 p3039 n821

theorem c107289 (m : Model) : m.v 239 ≤ m.v 167 → False := by
  intro p2967
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have n819 : ¬ m.v 175 ≤ m.v 167 := (fun tmp => c107243 m tmp)
  exact neg_trans p776 p2967 n819

theorem c107291 (m : Model) : ¬ m.v 165 ≤ m.v 239 → False := by
  intro n3038
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have p822 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107278 m tmp)
  exact neg_trans p822 p776 n3038

theorem c107292 (m : Model) : m.v 239 ≤ m.v 158 → False := by
  intro p3298
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have n797 : ¬ m.v 159 ≤ m.v 158 := (fun tmp => c107251 m tmp)
  exact neg_trans p778 p3298 n797

theorem c107293 (m : Model) : m.v 303 ≤ m.v 159 → False := by
  intro p2955
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have n863 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c107261 m tmp)
  exact neg_trans p2955 p778 n863

theorem c107294 (m : Model) : ¬ m.v 158 ≤ m.v 239 → False := by
  intro n3297
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have p798 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107285 m tmp)
  exact neg_trans p798 p778 n3297

theorem c107295 (m : Model) : m.v 303 ≤ m.v 157 → False := by
  intro p3027
  have p780 : m.v 157 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107254 m tmp)
  have n863 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c107261 m tmp)
  exact neg_trans p3027 p780 n863

theorem c107296 (m : Model) : m.v 175 ≤ m.v 158 → False := by
  intro p3446
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107255 m tmp)
  have n797 : ¬ m.v 159 ≤ m.v 158 := (fun tmp => c107251 m tmp)
  exact neg_trans p782 p3446 n797

theorem c107297 (m : Model) : ¬ m.v 158 ≤ m.v 175 → False := by
  intro n3445
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107255 m tmp)
  have p798 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107285 m tmp)
  exact neg_trans p798 p782 n3445

theorem c107298 (m : Model) : ¬ m.v 157 ≤ m.v 303 → False := by
  intro n3026
  have p784 : m.v 157 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107256 m tmp)
  have p814 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107274 m tmp)
  exact neg_trans p784 p814 n3026

theorem c107299 (m : Model) : ¬ m.v 157 ≤ m.v 31 → False := by
  intro n1792
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  exact c105892 m n1792 p786

theorem c107300 (m : Model) : ¬ m.v 157 ≤ m.v 23 → False := by
  intro n2014
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  exact c105891 m n2014 p786

theorem c107301 (m : Model) : m.v 183 ≤ m.v 157 → False := by
  intro p3434
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have n793 : ¬ m.v 183 ≤ m.v 159 := (fun tmp => c107249 m tmp)
  exact neg_trans p3434 p786 n793

theorem c107302 (m : Model) : m.v 247 ≤ m.v 157 → False := by
  intro p3286
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have n789 : ¬ m.v 247 ≤ m.v 159 := (fun tmp => c107247 m tmp)
  exact neg_trans p3286 p786 n789

theorem c107303 (m : Model) : ¬ m.v 157 ≤ m.v 183 → False := by
  intro n3433
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p794 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107283 m tmp)
  exact neg_trans p786 p794 n3433

theorem c107304 (m : Model) : ¬ m.v 157 ≤ m.v 247 → False := by
  intro n3285
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p790 : m.v 159 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107281 m tmp)
  exact neg_trans p786 p790 n3285

theorem c107305 (m : Model) : m.v 31 = m.v 157 → False := by
  intro p1797
  have n1791 : ¬ m.v 31 ≤ m.v 157 := (fun tmp => c107258 m tmp)
  exact neg_eq_left p1797 n1791

theorem c107306 (m : Model) : m.v 23 = m.v 157 → False := by
  intro p2019
  have n2013 : ¬ m.v 23 ≤ m.v 157 := (fun tmp => c107259 m tmp)
  exact neg_eq_left p2019 n2013

theorem c107307 (m : Model) : ¬ m.hi 1911 → False := by
  intro n838
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact c943 m p825 n838

theorem c107308 (m : Model) : m.v 311 ≤ m.v 247 → False := by
  intro p875
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact c944 m p825 p875

theorem c107309 (m : Model) : m.v 311 ≤ m.v 231 → False := by
  intro p877
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact c946 m p825 p877

theorem c107311 (m : Model) : m.v 247 ≤ m.v 231 → False := by
  intro p881
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact c950 m p825 p881

theorem c107312 (m : Model) : m.v 247 ≤ m.v 230 → False := by
  intro p883
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact c952 m p825 p883

theorem c107313 (m : Model) : m.v 231 ≤ m.v 230 → False := by
  intro p885
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact c954 m p825 p885

theorem c107314 (m : Model) : ¬ m.v 239 ≤ m.v 303 → False := by
  intro n864
  have n863 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c107261 m tmp)
  exact neg_total n864 n863

theorem c107315 (m : Model) : ¬ m.v 231 ≤ m.v 303 → False := by
  intro n866
  have n865 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c107262 m tmp)
  exact neg_total n866 n865

theorem c107316 (m : Model) : ¬ m.v 229 ≤ m.v 303 → False := by
  intro n868
  have n867 : ¬ m.v 303 ≤ m.v 229 := (fun tmp => c107263 m tmp)
  exact neg_total n868 n867

theorem c107317 (m : Model) : ¬ m.v 231 ≤ m.v 239 → False := by
  intro n870
  have n869 : ¬ m.v 239 ≤ m.v 231 := (fun tmp => c107264 m tmp)
  exact neg_total n870 n869

theorem c107318 (m : Model) : ¬ m.v 229 ≤ m.v 239 → False := by
  intro n872
  have n871 : ¬ m.v 239 ≤ m.v 229 := (fun tmp => c107265 m tmp)
  exact neg_total n872 n871

theorem c107319 (m : Model) : ¬ m.v 229 ≤ m.v 231 → False := by
  intro n874
  have n873 : ¬ m.v 231 ≤ m.v 229 := (fun tmp => c107266 m tmp)
  exact neg_total n874 n873

theorem c107320 (m : Model) : m.v 375 ≤ m.v 183 → False := by
  intro p839
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c107267 m tmp)
  exact c905 m p714 p839

theorem c107321 (m : Model) : m.v 375 ≤ m.v 175 → False := by
  intro p841
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c107267 m tmp)
  exact c907 m p714 p841

theorem c107323 (m : Model) : m.v 183 ≤ m.v 175 → False := by
  intro p845
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c107267 m tmp)
  exact c911 m p714 p845

theorem c107324 (m : Model) : m.v 183 ≤ m.v 174 → False := by
  intro p847
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c107267 m tmp)
  exact c913 m p714 p847

theorem c107325 (m : Model) : m.v 175 ≤ m.v 174 → False := by
  intro p849
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c107267 m tmp)
  exact c915 m p714 p849

theorem c107326 (m : Model) : ¬ m.v 183 ≤ m.v 311 → False := by
  intro n827
  have n826 : ¬ m.v 311 ≤ m.v 183 := (fun tmp => c107268 m tmp)
  exact neg_total n827 n826

theorem c107329 (m : Model) : ¬ m.v 166 ≤ m.v 311 → False := by
  intro n831
  have n830 : ¬ m.v 311 ≤ m.v 166 := (fun tmp => c107270 m tmp)
  exact neg_total n831 n830

theorem c107330 (m : Model) : ¬ m.v 167 ≤ m.v 183 → False := by
  intro n833
  have n832 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c107271 m tmp)
  exact neg_total n833 n832

theorem c107331 (m : Model) : m.v 183 ≤ m.v 165 → False := by
  intro p3471
  have n832 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c107271 m tmp)
  have p824 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107279 m tmp)
  exact neg_trans p3471 p824 n832

theorem c107332 (m : Model) : ¬ m.v 166 ≤ m.v 183 → False := by
  intro n835
  have n834 : ¬ m.v 183 ≤ m.v 166 := (fun tmp => c107272 m tmp)
  exact neg_total n835 n834

theorem c107333 (m : Model) : ¬ m.v 166 ≤ m.v 167 → False := by
  intro n837
  have n836 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107273 m tmp)
  exact neg_total n837 n836

theorem c107334 (m : Model) : ¬ m.v 159 ≤ m.v 303 → False := by
  intro n2954
  have p814 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107274 m tmp)
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107255 m tmp)
  exact neg_trans p782 p814 n2954

theorem c107336 (m : Model) : m.v 175 ≤ m.v 166 → False := by
  intro p3483
  have p820 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107277 m tmp)
  have n836 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107273 m tmp)
  exact neg_trans p820 p3483 n836

theorem c107338 (m : Model) : m.v 247 ≤ m.v 167 → False := by
  intro p3004
  have p788 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107280 m tmp)
  have n832 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c107271 m tmp)
  exact neg_trans p788 p3004 n832

theorem c107339 (m : Model) : m.v 247 ≤ m.v 174 → False := by
  intro p3115
  have p788 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107280 m tmp)
  have n847 : ¬ m.v 183 ≤ m.v 174 := (fun tmp => c107324 m tmp)
  exact neg_trans p788 p3115 n847

theorem c107340 (m : Model) : m.v 247 ≤ m.v 175 → False := by
  intro p3078
  have p788 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107280 m tmp)
  have n845 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107323 m tmp)
  exact neg_trans p788 p3078 n845

theorem c107343 (m : Model) : m.v 311 ≤ m.v 159 → False := by
  intro p2992
  have p790 : m.v 159 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107281 m tmp)
  have n875 : ¬ m.v 311 ≤ m.v 247 := (fun tmp => c107308 m tmp)
  exact neg_trans p2992 p790 n875

theorem c107345 (m : Model) : ¬ m.v 158 ≤ m.v 31 → False := by
  intro n1829
  have p798 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107285 m tmp)
  exact c106040 m n1829 p798

theorem c107346 (m : Model) : ¬ m.v 158 ≤ m.v 23 → False := by
  intro n2051
  have p798 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107285 m tmp)
  exact c106039 m n2051 p798

theorem c107349 (m : Model) : m.v 165 = m.v 239 → False := by
  intro p3043
  have n3039 : ¬ m.v 239 ≤ m.v 165 := (fun tmp => c107288 m tmp)
  exact neg_eq_right p3043 n3039

theorem c107350 (m : Model) : m.v 167 = m.v 239 → False := by
  intro p2970
  have n2967 : ¬ m.v 239 ≤ m.v 167 := (fun tmp => c107289 m tmp)
  exact neg_eq_right p2970 n2967

theorem c107351 (m : Model) : m.v 166 = m.v 247 → False := by
  intro p3044
  have p3038 : m.v 165 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107291 m tmp)
  exact c6156 m p3044 p3038

theorem c107352 (m : Model) : m.v 158 = m.v 239 → False := by
  intro p3302
  have n3298 : ¬ m.v 239 ≤ m.v 158 := (fun tmp => c107292 m tmp)
  exact neg_eq_right p3302 n3298

theorem c107353 (m : Model) : m.v 159 = m.v 303 → False := by
  intro p2958
  have n2955 : ¬ m.v 303 ≤ m.v 159 := (fun tmp => c107293 m tmp)
  exact neg_eq_right p2958 n2955

theorem c107354 (m : Model) : m.v 166 = m.v 303 → False := by
  intro p3303
  have p3297 : m.v 158 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107294 m tmp)
  exact c6786 m p3303 p3297

theorem c107355 (m : Model) : m.v 157 = m.v 303 → False := by
  intro p3031
  have n3027 : ¬ m.v 303 ≤ m.v 157 := (fun tmp => c107295 m tmp)
  exact neg_eq_right p3031 n3027

theorem c107356 (m : Model) : m.v 158 = m.v 175 → False := by
  intro p3450
  have n3446 : ¬ m.v 175 ≤ m.v 158 := (fun tmp => c107296 m tmp)
  exact neg_eq_right p3450 n3446

theorem c107357 (m : Model) : m.v 230 = m.v 303 → False := by
  intro p3451
  have p3445 : m.v 158 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107297 m tmp)
  exact c7146 m p3451 p3445

theorem c107358 (m : Model) : m.v 375 ≤ m.v 158 → False := by
  intro p3103
  have p3445 : m.v 158 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107297 m tmp)
  have n841 : ¬ m.v 375 ≤ m.v 175 := (fun tmp => c107321 m tmp)
  exact neg_trans p3103 p3445 n841

theorem c107359 (m : Model) : m.v 158 = m.v 311 → False := by
  intro p3032
  have p3026 : m.v 157 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107298 m tmp)
  exact c6130 m p3032 p3026

theorem c107360 (m : Model) : m.v 157 = m.v 183 → False := by
  intro p3438
  have n3434 : ¬ m.v 183 ≤ m.v 157 := (fun tmp => c107301 m tmp)
  exact neg_eq_right p3438 n3434

theorem c107361 (m : Model) : m.v 157 = m.v 247 → False := by
  intro p3290
  have n3286 : ¬ m.v 247 ≤ m.v 157 := (fun tmp => c107302 m tmp)
  exact neg_eq_right p3290 n3286

theorem c107362 (m : Model) : m.v 229 = m.v 311 → False := by
  intro p3439
  have p3433 : m.v 157 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107303 m tmp)
  exact c7120 m p3439 p3433

theorem c107363 (m : Model) : m.v 165 = m.v 311 → False := by
  intro p3291
  have p3285 : m.v 157 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107304 m tmp)
  exact c6760 m p3291 p3285

theorem c107364 (m : Model) : ¬ m.hi 2423 → False := by
  intro n887
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c107307 m tmp)
  exact c956 m p838 n887

theorem c107365 (m : Model) : m.v 375 ≤ m.v 247 → False := by
  intro p888
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c107307 m tmp)
  exact c957 m p838 p888

theorem c107366 (m : Model) : m.v 375 ≤ m.v 239 → False := by
  intro p890
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c107307 m tmp)
  exact c959 m p838 p890

theorem c107368 (m : Model) : m.v 247 ≤ m.v 239 → False := by
  intro p894
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c107307 m tmp)
  exact c963 m p838 p894

theorem c107369 (m : Model) : m.v 247 ≤ m.v 238 → False := by
  intro p896
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c107307 m tmp)
  exact c965 m p838 p896

theorem c107370 (m : Model) : m.v 239 ≤ m.v 238 → False := by
  intro p898
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c107307 m tmp)
  exact c967 m p838 p898

theorem c107371 (m : Model) : ¬ m.v 247 ≤ m.v 311 → False := by
  intro n876
  have n875 : ¬ m.v 311 ≤ m.v 247 := (fun tmp => c107308 m tmp)
  exact neg_total n876 n875

theorem c107372 (m : Model) : ¬ m.v 231 ≤ m.v 311 → False := by
  intro n878
  have n877 : ¬ m.v 311 ≤ m.v 231 := (fun tmp => c107309 m tmp)
  exact neg_total n878 n877

theorem c107374 (m : Model) : ¬ m.v 231 ≤ m.v 247 → False := by
  intro n882
  have n881 : ¬ m.v 247 ≤ m.v 231 := (fun tmp => c107311 m tmp)
  exact neg_total n882 n881

theorem c107375 (m : Model) : ¬ m.v 230 ≤ m.v 247 → False := by
  intro n884
  have n883 : ¬ m.v 247 ≤ m.v 230 := (fun tmp => c107312 m tmp)
  exact neg_total n884 n883

theorem c107376 (m : Model) : ¬ m.v 230 ≤ m.v 231 → False := by
  intro n886
  have n885 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c107313 m tmp)
  exact neg_total n886 n885

theorem c107377 (m : Model) : m.v 239 ≤ m.v 230 → False := by
  intro p3485
  have n885 : ¬ m.v 231 ≤ m.v 230 := (fun tmp => c107313 m tmp)
  have p870 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107317 m tmp)
  exact neg_trans p870 p3485 n885

theorem c107379 (m : Model) : m.v 247 ≤ m.v 229 → False := by
  intro p3473
  have p872 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107318 m tmp)
  have n894 : ¬ m.v 247 ≤ m.v 239 := (fun tmp => c107368 m tmp)
  exact neg_trans p3473 p872 n894

theorem c107381 (m : Model) : ¬ m.v 229 ≤ m.v 311 → False := by
  intro n3435
  have p874 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c107319 m tmp)
  have p878 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107372 m tmp)
  exact neg_trans p874 p878 n3435

theorem c107382 (m : Model) : ¬ m.v 183 ≤ m.v 375 → False := by
  intro n840
  have n839 : ¬ m.v 375 ≤ m.v 183 := (fun tmp => c107320 m tmp)
  exact neg_total n840 n839

theorem c107383 (m : Model) : m.v 375 ≤ m.v 159 → False := by
  intro p3066
  have n839 : ¬ m.v 375 ≤ m.v 183 := (fun tmp => c107320 m tmp)
  have p794 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107283 m tmp)
  exact neg_trans p3066 p794 n839

theorem c107384 (m : Model) : m.v 375 ≤ m.v 166 → False := by
  intro p3214
  have n839 : ¬ m.v 375 ≤ m.v 183 := (fun tmp => c107320 m tmp)
  have p835 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107332 m tmp)
  exact neg_trans p3214 p835 n839

theorem c107385 (m : Model) : m.v 375 ≤ m.v 167 → False := by
  intro p3177
  have n839 : ¬ m.v 375 ≤ m.v 183 := (fun tmp => c107320 m tmp)
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107330 m tmp)
  exact neg_trans p3177 p833 n839

theorem c107386 (m : Model) : m.v 375 ≤ m.v 157 → False := by
  intro p3140
  have n839 : ¬ m.v 375 ≤ m.v 183 := (fun tmp => c107320 m tmp)
  have p3433 : m.v 157 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107303 m tmp)
  exact neg_trans p3140 p3433 n839

theorem c107388 (m : Model) : m.v 375 ≤ m.v 165 → False := by
  intro p3251
  have n841 : ¬ m.v 375 ≤ m.v 175 := (fun tmp => c107321 m tmp)
  have p822 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107278 m tmp)
  exact neg_trans p3251 p822 n841

theorem c107390 (m : Model) : ¬ m.v 175 ≤ m.v 183 → False := by
  intro n846
  have n845 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107323 m tmp)
  exact neg_total n846 n845

theorem c107391 (m : Model) : ¬ m.v 174 ≤ m.v 183 → False := by
  intro n848
  have n847 : ¬ m.v 183 ≤ m.v 174 := (fun tmp => c107324 m tmp)
  exact neg_total n848 n847

theorem c107393 (m : Model) : m.v 303 ≤ m.v 174 → False := by
  intro p3263
  have n849 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c107325 m tmp)
  have p814 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107274 m tmp)
  exact neg_trans p814 p3263 n849

theorem c107394 (m : Model) : m.v 239 ≤ m.v 174 → False := by
  intro p3152
  have n849 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c107325 m tmp)
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  exact neg_trans p776 p3152 n849

theorem c107395 (m : Model) : m.v 311 ≤ m.v 174 → False := by
  intro p3226
  have p827 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107326 m tmp)
  have n847 : ¬ m.v 183 ≤ m.v 174 := (fun tmp => c107324 m tmp)
  exact neg_trans p827 p3226 n847

theorem c107396 (m : Model) : m.v 311 ≤ m.v 175 → False := by
  intro p3189
  have p827 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107326 m tmp)
  have n845 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107323 m tmp)
  exact neg_trans p827 p3189 n845

theorem c107402 (m : Model) : ¬ m.v 165 ≤ m.v 183 → False := by
  intro n3470
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107330 m tmp)
  have p824 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107279 m tmp)
  exact neg_trans p824 p833 n3470

theorem c107403 (m : Model) : m.v 165 = m.v 183 → False := by
  intro p3475
  have n3471 : ¬ m.v 183 ≤ m.v 165 := (fun tmp => c107331 m tmp)
  exact neg_eq_right p3475 n3471

theorem c107406 (m : Model) : m.v 166 = m.v 175 → False := by
  intro p3487
  have n3483 : ¬ m.v 175 ≤ m.v 166 := (fun tmp => c107336 m tmp)
  exact neg_eq_right p3487 n3483

theorem c107407 (m : Model) : m.v 167 = m.v 247 → False := by
  intro p3007
  have n3004 : ¬ m.v 247 ≤ m.v 167 := (fun tmp => c107338 m tmp)
  exact neg_eq_right p3007 n3004

theorem c107408 (m : Model) : m.v 174 = m.v 247 → False := by
  intro p3118
  have n3115 : ¬ m.v 247 ≤ m.v 174 := (fun tmp => c107339 m tmp)
  exact neg_eq_right p3118 n3115

theorem c107410 (m : Model) : m.v 175 = m.v 247 → False := by
  intro p3081
  have n3078 : ¬ m.v 247 ≤ m.v 175 := (fun tmp => c107340 m tmp)
  exact neg_eq_right p3081 n3078

theorem c107412 (m : Model) : m.v 159 = m.v 311 → False := by
  intro p2995
  have n2992 : ¬ m.v 311 ≤ m.v 159 := (fun tmp => c107343 m tmp)
  exact neg_eq_right p2995 n2992

theorem c107413 (m : Model) : m.v 158 = m.v 375 → False := by
  intro p3106
  have n3103 : ¬ m.v 375 ≤ m.v 158 := (fun tmp => c107358 m tmp)
  exact neg_eq_right p3106 n3103

theorem c107415 (m : Model) : m.v 375 ≤ m.v 311 → False := by
  intro p900
  have p887 : m.hi 2423 := Classical.byContradiction (fun tmp => c107364 m tmp)
  exact c969 m p887 p900

theorem c107416 (m : Model) : m.v 375 ≤ m.v 303 → False := by
  intro p902
  have p887 : m.hi 2423 := Classical.byContradiction (fun tmp => c107364 m tmp)
  exact c971 m p887 p902

theorem c107418 (m : Model) : m.v 311 ≤ m.v 303 → False := by
  intro p906
  have p887 : m.hi 2423 := Classical.byContradiction (fun tmp => c107364 m tmp)
  exact c975 m p887 p906

theorem c107420 (m : Model) : m.v 303 ≤ m.v 302 → False := by
  intro p910
  have p887 : m.hi 2423 := Classical.byContradiction (fun tmp => c107364 m tmp)
  exact c979 m p887 p910

theorem c107421 (m : Model) : ¬ m.v 247 ≤ m.v 375 → False := by
  intro n889
  have n888 : ¬ m.v 375 ≤ m.v 247 := (fun tmp => c107365 m tmp)
  exact neg_total n889 n888

theorem c107422 (m : Model) : m.v 375 ≤ m.v 230 → False := by
  intro p3362
  have n888 : ¬ m.v 375 ≤ m.v 247 := (fun tmp => c107365 m tmp)
  have p884 : m.v 230 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107375 m tmp)
  exact neg_trans p3362 p884 n888

theorem c107423 (m : Model) : ¬ m.v 239 ≤ m.v 375 → False := by
  intro n891
  have n890 : ¬ m.v 375 ≤ m.v 239 := (fun tmp => c107366 m tmp)
  exact neg_total n891 n890

theorem c107424 (m : Model) : m.v 375 ≤ m.v 231 → False := by
  intro p3325
  have n890 : ¬ m.v 375 ≤ m.v 239 := (fun tmp => c107366 m tmp)
  have p870 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107317 m tmp)
  exact neg_trans p3325 p870 n890

theorem c107425 (m : Model) : m.v 375 ≤ m.v 229 → False := by
  intro p3399
  have n890 : ¬ m.v 375 ≤ m.v 239 := (fun tmp => c107366 m tmp)
  have p872 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107318 m tmp)
  exact neg_trans p3399 p872 n890

theorem c107427 (m : Model) : ¬ m.v 239 ≤ m.v 247 → False := by
  intro n895
  have n894 : ¬ m.v 247 ≤ m.v 239 := (fun tmp => c107368 m tmp)
  exact neg_total n895 n894

theorem c107429 (m : Model) : ¬ m.v 238 ≤ m.v 239 → False := by
  intro n899
  have n898 : ¬ m.v 239 ≤ m.v 238 := (fun tmp => c107370 m tmp)
  exact neg_total n899 n898

theorem c107430 (m : Model) : m.v 303 ≤ m.v 238 → False := by
  intro p3411
  have n898 : ¬ m.v 239 ≤ m.v 238 := (fun tmp => c107370 m tmp)
  have p864 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p864 p3411 n898

theorem c107431 (m : Model) : m.v 311 ≤ m.v 238 → False := by
  intro p3374
  have p876 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107371 m tmp)
  have n896 : ¬ m.v 247 ≤ m.v 238 := (fun tmp => c107369 m tmp)
  exact neg_trans p876 p3374 n896

theorem c107432 (m : Model) : m.v 311 ≤ m.v 239 → False := by
  intro p3337
  have p876 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107371 m tmp)
  have n894 : ¬ m.v 247 ≤ m.v 239 := (fun tmp => c107368 m tmp)
  exact neg_trans p876 p3337 n894

theorem c107434 (m : Model) : ¬ m.v 239 ≤ m.v 311 → False := by
  intro n3336
  have p876 : m.v 247 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107371 m tmp)
  have p895 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107427 m tmp)
  exact neg_trans p895 p876 n3336

theorem c107435 (m : Model) : ¬ m.v 229 ≤ m.v 247 → False := by
  intro n3472
  have p882 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107374 m tmp)
  have p874 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p874 p882 n3472

theorem c107436 (m : Model) : ¬ m.v 230 ≤ m.v 239 → False := by
  intro n3484
  have p886 : m.v 230 ≤ m.v 231 := Classical.byContradiction (fun tmp => c107376 m tmp)
  have p870 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107317 m tmp)
  exact neg_trans p886 p870 n3484

theorem c107438 (m : Model) : m.v 230 = m.v 239 → False := by
  intro p3488
  have n3485 : ¬ m.v 239 ≤ m.v 230 := (fun tmp => c107377 m tmp)
  exact neg_eq_right p3488 n3485

theorem c107439 (m : Model) : m.v 229 = m.v 247 → False := by
  intro p3476
  have n3473 : ¬ m.v 247 ≤ m.v 229 := (fun tmp => c107379 m tmp)
  exact neg_eq_right p3476 n3473

theorem c107445 (m : Model) : m.v 159 = m.v 375 → False := by
  intro p3069
  have n3066 : ¬ m.v 375 ≤ m.v 159 := (fun tmp => c107383 m tmp)
  exact neg_eq_right p3069 n3066

theorem c107446 (m : Model) : m.v 166 = m.v 375 → False := by
  intro p3217
  have n3214 : ¬ m.v 375 ≤ m.v 166 := (fun tmp => c107384 m tmp)
  exact neg_eq_right p3217 n3214

theorem c107447 (m : Model) : m.v 167 = m.v 375 → False := by
  intro p3180
  have n3177 : ¬ m.v 375 ≤ m.v 167 := (fun tmp => c107385 m tmp)
  exact neg_eq_right p3180 n3177

theorem c107448 (m : Model) : m.v 157 = m.v 375 → False := by
  intro p3143
  have n3140 : ¬ m.v 375 ≤ m.v 157 := (fun tmp => c107386 m tmp)
  exact neg_eq_right p3143 n3140

theorem c107449 (m : Model) : m.v 165 = m.v 375 → False := by
  intro p3254
  have n3251 : ¬ m.v 375 ≤ m.v 165 := (fun tmp => c107388 m tmp)
  exact neg_eq_right p3254 n3251

theorem c107452 (m : Model) : m.v 174 = m.v 303 → False := by
  intro p3266
  have n3263 : ¬ m.v 303 ≤ m.v 174 := (fun tmp => c107393 m tmp)
  exact neg_eq_right p3266 n3263

theorem c107453 (m : Model) : m.v 174 = m.v 239 → False := by
  intro p3155
  have n3152 : ¬ m.v 239 ≤ m.v 174 := (fun tmp => c107394 m tmp)
  exact neg_eq_right p3155 n3152

theorem c107454 (m : Model) : m.v 174 = m.v 311 → False := by
  intro p3229
  have n3226 : ¬ m.v 311 ≤ m.v 174 := (fun tmp => c107395 m tmp)
  exact neg_eq_right p3229 n3226

theorem c107455 (m : Model) : m.v 175 = m.v 311 → False := by
  intro p3192
  have n3189 : ¬ m.v 311 ≤ m.v 175 := (fun tmp => c107396 m tmp)
  exact neg_eq_right p3192 n3189

theorem c107456 (m : Model) : ¬ m.v 311 ≤ m.v 375 → False := by
  intro n901
  have n900 : ¬ m.v 375 ≤ m.v 311 := (fun tmp => c107415 m tmp)
  exact neg_total n901 n900

theorem c107457 (m : Model) : ¬ m.v 303 ≤ m.v 375 → False := by
  intro n903
  have n902 : ¬ m.v 375 ≤ m.v 303 := (fun tmp => c107416 m tmp)
  exact neg_total n903 n902

theorem c107459 (m : Model) : ¬ m.v 303 ≤ m.v 311 → False := by
  intro n907
  have n906 : ¬ m.v 311 ≤ m.v 303 := (fun tmp => c107418 m tmp)
  exact neg_total n907 n906

theorem c107461 (m : Model) : ¬ m.v 302 ≤ m.v 303 → False := by
  intro n911
  have n910 : ¬ m.v 303 ≤ m.v 302 := (fun tmp => c107420 m tmp)
  exact neg_total n911 n910

theorem c107463 (m : Model) : ¬ m.v 231 ≤ m.v 375 → False := by
  intro n3324
  have p889 : m.v 247 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107421 m tmp)
  have p882 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107374 m tmp)
  exact neg_trans p882 p889 n3324

theorem c107465 (m : Model) : m.v 230 = m.v 375 → False := by
  intro p3365
  have n3362 : ¬ m.v 375 ≤ m.v 230 := (fun tmp => c107422 m tmp)
  exact neg_eq_right p3365 n3362

theorem c107466 (m : Model) : m.v 231 = m.v 375 → False := by
  intro p3328
  have n3325 : ¬ m.v 375 ≤ m.v 231 := (fun tmp => c107424 m tmp)
  exact neg_eq_right p3328 n3325

theorem c107467 (m : Model) : m.v 229 = m.v 375 → False := by
  intro p3402
  have n3399 : ¬ m.v 375 ≤ m.v 229 := (fun tmp => c107425 m tmp)
  exact neg_eq_right p3402 n3399

theorem c107468 (m : Model) : ¬ m.v 238 ≤ m.v 303 → False := by
  intro n3410
  have p899 : m.v 238 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107429 m tmp)
  have p864 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p899 p864 n3410

theorem c107469 (m : Model) : m.v 238 = m.v 303 → False := by
  intro p3414
  have n3411 : ¬ m.v 303 ≤ m.v 238 := (fun tmp => c107430 m tmp)
  exact neg_eq_right p3414 n3411

theorem c107470 (m : Model) : m.v 238 = m.v 311 → False := by
  intro p3377
  have n3374 : ¬ m.v 311 ≤ m.v 238 := (fun tmp => c107431 m tmp)
  exact neg_eq_right p3377 n3374

theorem c107471 (m : Model) : m.v 239 = m.v 311 → False := by
  intro p3340
  have n3337 : ¬ m.v 311 ≤ m.v 239 := (fun tmp => c107432 m tmp)
  exact neg_eq_right p3340 n3337

theorem c107472 (m : Model) : m.v 31 ≤ m.v 93 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p1421 n1604
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have p780 : m.v 157 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107254 m tmp)
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have n2019 : ¬ m.v 23 = m.v 157 := (fun tmp => c107306 m tmp)
  have n1797 : ¬ m.v 31 = m.v 157 := (fun tmp => c107305 m tmp)
  have p1603 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total tmp n1604)
  have p517 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => c106074 m p1603 tmp)
  have p493 : m.v 157 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p786 p517 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c520 m tmp p493)
  have n496 : ¬ m.v 85 ≤ m.v 93 := (fun tmp => c523 m n220 tmp)
  have p495 : m.v 93 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n496 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c547 m tmp p517)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2753 : ¬ m.v 87 ≤ m.v 157 := (fun tmp => neg_trans tmp p786 n516)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => neg_eq_left tmp n2753)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have n2531 : ¬ m.v 95 ≤ m.v 157 := (fun tmp => neg_trans tmp p786 n514)
  have n2537 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_left tmp n2531)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => c104054 m tmp n1604)
  have n1232 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1234)
  have n1086 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => c104061 m tmp n1604)
  have n1084 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1086)
  have p948 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c99887 m n1602 n1232 tmp n1084 n2342)
  have p944 : m.v 31 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p948 tmp)
  have p1233 : m.v 23 ≤ m.v 83 := Classical.byContradiction (fun tmp => c102563 m tmp p1603)
  have p1085 : m.v 31 ≤ m.v 83 := Classical.byContradiction (fun tmp => c103372 m tmp p1603)
  have p521 : m.v 95 ≤ m.v 83 := Classical.byContradiction (fun tmp => c105092 m p1603 tmp)
  have n3108 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => c102180 m p1421 tmp)
  have n409 : ¬ m.v 29 ≤ m.v 31 := (fun tmp => c103057 m p1421 tmp)
  have p3109 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c103471 m p1421 tmp)
  have p408 : m.v 31 ≤ m.v 29 := Classical.byContradiction (fun tmp => c103472 m p1421 tmp)
  have n661 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c103473 m p1421 tmp)
  have n2518 : ¬ m.v 93 ≤ m.v 159 := (fun tmp => c103474 m p1421 tmp)
  have p660 : m.v 95 ≤ m.v 93 := Classical.byContradiction (fun tmp => c105172 m p1421 tmp)
  have n3107 : ¬ m.v 21 = m.v 31 := (fun tmp => neg_eq_left tmp n3108)
  have n2000 : ¬ m.v 21 ≤ m.v 159 := (fun tmp => c102245 m tmp n3108)
  have n1778 : ¬ m.v 29 ≤ m.v 159 := (fun tmp => c103102 m tmp n409)
  have n316 : ¬ m.hi 239 := (fun tmp => c430 m tmp p408)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p495 tmp n661)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => neg_eq_left tmp n2518)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p495 tmp n2518)
  have n396 : ¬ m.hi 751 := (fun tmp => c710 m tmp p660)
  have p3111 : m.v 95 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p660 p495 tmp)
  have n2006 : ¬ m.v 21 = m.v 159 := (fun tmp => neg_eq_left tmp n2000)
  have n1784 : ¬ m.v 29 = m.v 159 := (fun tmp => neg_eq_left tmp n1778)
  have n180 : ¬ m.hi 175 := (fun tmp => c331 m tmp n316)
  have n399 : ¬ m.v 47 ≤ m.v 239 := (fun tmp => c421 m n316 tmp)
  have n401 : ¬ m.v 31 ≤ m.v 239 := (fun tmp => c423 m n316 tmp)
  have n403 : ¬ m.v 29 ≤ m.v 239 := (fun tmp => c425 m n316 tmp)
  have n405 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c427 m n316 tmp)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have n653 : ¬ m.v 95 ≤ m.v 239 := (fun tmp => c703 m n396 tmp)
  have n655 : ¬ m.v 93 ≤ m.v 239 := (fun tmp => c705 m n396 tmp)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans p3111 tmp n653)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n1536 : ¬ m.v 47 ≤ m.v 159 := (fun tmp => neg_trans tmp p778 n399)
  have n1608 : ¬ m.v 47 ≤ m.v 157 := (fun tmp => neg_trans tmp p780 n399)
  have n1766 : ¬ m.v 19 ≤ m.v 239 := (fun tmp => c103404 m tmp n401)
  have n1511 : ¬ m.v 23 ≤ m.v 239 := (fun tmp => c103438 m tmp n401)
  have n1583 : ¬ m.v 21 ≤ m.v 239 := (fun tmp => neg_trans p3109 tmp n401)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p944 tmp n401)
  have n1523 : ¬ m.v 31 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n401)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p1085 tmp n401)
  have n1595 : ¬ m.v 29 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n403)
  have n3096 : ¬ m.v 19 ≤ m.v 47 := (fun tmp => c103395 m tmp n405)
  have n2276 : ¬ m.v 111 ≤ m.v 159 := (fun tmp => neg_trans tmp p778 n651)
  have n2348 : ¬ m.v 111 ≤ m.v 157 := (fun tmp => neg_trans tmp p780 n651)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n653)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n655)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p521 tmp n657)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n1988 : ¬ m.v 19 ≤ m.v 175 := (fun tmp => c102592 m tmp n320)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p1233 tmp n320)
  have n1540 : ¬ m.v 47 = m.v 159 := (fun tmp => neg_eq_left tmp n1536)
  have n1613 : ¬ m.v 47 = m.v 157 := (fun tmp => neg_eq_left tmp n1608)
  have n1772 : ¬ m.v 19 = m.v 239 := (fun tmp => neg_eq_left tmp n1766)
  have n1515 : ¬ m.v 23 = m.v 239 := (fun tmp => neg_eq_left tmp n1511)
  have n1588 : ¬ m.v 21 = m.v 239 := (fun tmp => neg_eq_left tmp n1583)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have n1527 : ¬ m.v 31 = m.v 175 := (fun tmp => neg_eq_left tmp n1523)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n1600 : ¬ m.v 29 = m.v 175 := (fun tmp => neg_eq_left tmp n1595)
  have n3095 : ¬ m.v 19 = m.v 47 := (fun tmp => neg_eq_left tmp n3096)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_left tmp n2276)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_left tmp n2348)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n1994 : ¬ m.v 19 = m.v 175 := (fun tmp => neg_eq_left tmp n1988)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have p3119 : m.v 23 = m.v 29 := Classical.byContradiction (fun tmp => c7305 m n1515 n1527 n1540 n1588 n1600 n1613 n1772 n1784 n1797 n1994 n2006 n2019 n3095 n3107 tmp)
  have p3129 : m.v 87 = m.v 93 := Classical.byContradiction (fun tmp => c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 n2537 n2734 n2746 n2759 n3104 n3116 tmp)
  exact c6375 m p3119 p3129

theorem c107473 (m : Model) : m.v 23 = m.v 29 → ¬ m.v 47 = m.v 93 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p3119 n1243 n1604
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p784 : m.v 157 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107256 m tmp)
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107255 m tmp)
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => c104054 m tmp n1604)
  have n1232 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1234)
  have n1086 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => c104061 m tmp n1604)
  have n1084 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1086)
  have p948 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c99887 m n1602 n1232 tmp n1084 n2342)
  have p944 : m.v 31 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p948 tmp)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c107472 m tmp n1604)
  have n3123 : ¬ m.v 87 ≤ m.v 93 := (fun tmp => neg_trans p944 tmp n1421)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_left tmp n3123)
  have n2010 : ¬ m.v 15 ≤ m.v 93 := (fun tmp => c103374 m tmp n1421)
  have n2009 : ¬ m.v 15 = m.v 93 := (fun tmp => neg_eq_left tmp n2010)
  have n1427 : ¬ m.v 31 = m.v 93 := (fun tmp => neg_eq_left tmp n1421)
  have p1603 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total tmp n1604)
  have p517 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => c106074 m p1603 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c547 m tmp p517)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2753 : ¬ m.v 87 ≤ m.v 157 := (fun tmp => neg_trans tmp p786 n516)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => neg_eq_left tmp n2753)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have n2531 : ¬ m.v 95 ≤ m.v 157 := (fun tmp => neg_trans tmp p786 n514)
  have n2537 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_left tmp n2531)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have p1233 : m.v 23 ≤ m.v 83 := Classical.byContradiction (fun tmp => c102563 m tmp p1603)
  have p1085 : m.v 31 ≤ m.v 83 := Classical.byContradiction (fun tmp => c103372 m tmp p1603)
  have p3120 : m.v 23 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_eq_left p3119 tmp)
  have p3121 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_eq_right p3119 tmp)
  have n2516 : ¬ m.v 13 ≤ m.v 23 := (fun tmp => c100885 m p3120 tmp)
  have p2517 : m.v 23 ≤ m.v 13 := Classical.byContradiction (fun tmp => c102614 m p3120 tmp)
  have p327 : m.v 23 ≤ m.v 21 := Classical.byContradiction (fun tmp => c102615 m p3120 tmp)
  have n1408 : ¬ m.v 29 ≤ m.v 95 := (fun tmp => c102617 m p3120 tmp)
  have p408 : m.v 31 ≤ m.v 29 := Classical.byContradiction (fun tmp => c103419 m p3120 tmp)
  have n2750 : ¬ m.v 15 ≤ m.v 29 := (fun tmp => c101336 m p3121 tmp)
  have n2738 : ¬ m.v 13 ≤ m.v 31 := (fun tmp => c100905 m tmp n2516)
  have n1998 : ¬ m.v 13 ≤ m.v 95 := (fun tmp => c100975 m tmp n2516)
  have p2739 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => c103413 m p2517 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c343 m tmp p327)
  have n1414 : ¬ m.v 29 = m.v 95 := (fun tmp => neg_eq_left tmp n1408)
  have n316 : ¬ m.hi 239 := (fun tmp => c430 m tmp p408)
  have n2749 : ¬ m.v 15 = m.v 29 := (fun tmp => neg_eq_left tmp n2750)
  have n2737 : ¬ m.v 13 = m.v 31 := (fun tmp => neg_eq_left tmp n2738)
  have n1997 : ¬ m.v 13 = m.v 95 := (fun tmp => neg_eq_left tmp n1998)
  have n154 : ¬ m.hi 111 := (fun tmp => c184 m tmp n180)
  have n318 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c334 m n180 tmp)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n324 : ¬ m.v 23 ≤ m.v 47 := (fun tmp => c340 m n180 tmp)
  have n401 : ¬ m.v 31 ≤ m.v 239 := (fun tmp => c423 m n316 tmp)
  have n405 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c427 m n316 tmp)
  have n407 : ¬ m.v 29 ≤ m.v 47 := (fun tmp => c429 m n316 tmp)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p1233 tmp n320)
  have n2726 : ¬ m.v 11 ≤ m.v 47 := (fun tmp => c102531 m tmp n324)
  have p400 : m.v 239 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n401 tmp)
  have n1396 : ¬ m.v 11 ≤ m.v 239 := (fun tmp => c103352 m tmp n401)
  have n1141 : ¬ m.v 15 ≤ m.v 239 := (fun tmp => c103383 m tmp n401)
  have n1213 : ¬ m.v 13 ≤ m.v 239 := (fun tmp => neg_trans p2739 tmp n401)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p944 tmp n401)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p1085 tmp n401)
  have p404 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n405 tmp)
  have p406 : m.v 47 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n407 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n1986 : ¬ m.v 11 ≤ m.v 111 := (fun tmp => c101291 m tmp n185)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p1603 tmp n185)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have n2725 : ¬ m.v 11 = m.v 47 := (fun tmp => neg_eq_left tmp n2726)
  have p2252 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p400 p944 tmp)
  have n1402 : ¬ m.v 11 = m.v 239 := (fun tmp => neg_eq_left tmp n1396)
  have n1145 : ¬ m.v 15 = m.v 239 := (fun tmp => neg_eq_left tmp n1141)
  have n1218 : ¬ m.v 13 = m.v 239 := (fun tmp => neg_eq_left tmp n1213)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n1153 : ¬ m.v 31 ≤ m.v 111 := (fun tmp => neg_trans p404 tmp n183)
  have n1225 : ¬ m.v 29 ≤ m.v 111 := (fun tmp => neg_trans p406 tmp n183)
  have n1985 : ¬ m.v 11 = m.v 111 := (fun tmp => neg_eq_left tmp n1986)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have p575 : m.v 175 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p776 p2252 tmp)
  have n1157 : ¬ m.v 31 = m.v 111 := (fun tmp => neg_eq_left tmp n1153)
  have n1230 : ¬ m.v 29 = m.v 111 := (fun tmp => neg_eq_left tmp n1225)
  have n315 : ¬ m.hi 687 := (fun tmp => c616 m tmp p575)
  have p1170 : m.v 47 = m.v 95 := Classical.byContradiction (fun tmp => c7295 m n1145 n1157 tmp n1218 n1230 n1243 n1402 n1414 n1427 n1985 n1997 n2009 n2725 n2737 n2749)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have n578 : ¬ m.v 85 ≤ m.v 175 := (fun tmp => c619 m n315 tmp)
  have n584 : ¬ m.v 85 ≤ m.v 87 := (fun tmp => c625 m n315 tmp)
  have p1166 : m.v 47 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_eq_left p1170 tmp)
  have n2276 : ¬ m.v 111 ≤ m.v 159 := (fun tmp => neg_trans tmp p782 n574)
  have n2348 : ¬ m.v 111 ≤ m.v 157 := (fun tmp => neg_trans tmp p784 n574)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans tmp p782 n578)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans tmp p519 n584)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans tmp p2252 n584)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans p1166 tmp n318)
  have p656 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p182 p1166 tmp)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_left tmp n2276)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_left tmp n2348)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n396 : ¬ m.hi 751 := (fun tmp => c706 m tmp p656)
  have n655 : ¬ m.v 93 ≤ m.v 239 := (fun tmp => c705 m n396 tmp)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n655)
  have n2518 : ¬ m.v 93 ≤ m.v 159 := (fun tmp => neg_trans tmp p778 n655)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => neg_eq_left tmp n2518)
  exact c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 n2537 n2734 n2746 n2759 n3104 n3116 n3129

theorem c107474 (m : Model) : ¬ m.v 31 ≤ m.v 47 → ¬ m.v 47 = m.v 159 → ¬ m.v 23 = m.v 29 → False := by
  intro n405 n1540 n3119
  have p780 : m.v 157 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107254 m tmp)
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107255 m tmp)
  have n2019 : ¬ m.v 23 = m.v 157 := (fun tmp => c107306 m tmp)
  have n1797 : ¬ m.v 31 = m.v 157 := (fun tmp => c107305 m tmp)
  have p404 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n405 tmp)
  have n3096 : ¬ m.v 19 ≤ m.v 47 := (fun tmp => c103395 m tmp n405)
  have n316 : ¬ m.hi 239 := (fun tmp => c426 m tmp p404)
  have p323 : m.v 47 ≤ m.v 23 := Classical.byContradiction (fun tmp => c103895 m p404 tmp)
  have p3097 : m.v 47 ≤ m.v 19 := Classical.byContradiction (fun tmp => c103894 m tmp p404)
  have n3095 : ¬ m.v 19 = m.v 47 := (fun tmp => neg_eq_left tmp n3096)
  have n180 : ¬ m.hi 175 := (fun tmp => c331 m tmp n316)
  have n399 : ¬ m.v 47 ≤ m.v 239 := (fun tmp => c421 m n316 tmp)
  have n401 : ¬ m.v 31 ≤ m.v 239 := (fun tmp => c423 m n316 tmp)
  have n403 : ¬ m.v 29 ≤ m.v 239 := (fun tmp => c425 m n316 tmp)
  have n409 : ¬ m.v 29 ≤ m.v 31 := (fun tmp => c431 m n316 tmp)
  have n1511 : ¬ m.v 23 ≤ m.v 239 := (fun tmp => neg_trans p323 tmp n399)
  have n1766 : ¬ m.v 19 ≤ m.v 239 := (fun tmp => neg_trans p3097 tmp n399)
  have n322 : ¬ m.v 21 ≤ m.v 175 := (fun tmp => c338 m n180 tmp)
  have n1608 : ¬ m.v 47 ≤ m.v 157 := (fun tmp => neg_trans tmp p780 n399)
  have n1523 : ¬ m.v 31 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n401)
  have n1583 : ¬ m.v 21 ≤ m.v 239 := (fun tmp => c103039 m tmp n403)
  have n1595 : ¬ m.v 29 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n403)
  have n1778 : ¬ m.v 29 ≤ m.v 159 := (fun tmp => neg_trans tmp p778 n403)
  have n3108 : ¬ m.v 21 ≤ m.v 31 := (fun tmp => c103020 m tmp n409)
  have n1515 : ¬ m.v 23 = m.v 239 := (fun tmp => neg_eq_left tmp n1511)
  have n1772 : ¬ m.v 19 = m.v 239 := (fun tmp => neg_eq_left tmp n1766)
  have n1988 : ¬ m.v 19 ≤ m.v 175 := (fun tmp => neg_trans tmp p776 n1766)
  have n2000 : ¬ m.v 21 ≤ m.v 159 := (fun tmp => neg_trans tmp p782 n322)
  have n1613 : ¬ m.v 47 = m.v 157 := (fun tmp => neg_eq_left tmp n1608)
  have n1527 : ¬ m.v 31 = m.v 175 := (fun tmp => neg_eq_left tmp n1523)
  have n1588 : ¬ m.v 21 = m.v 239 := (fun tmp => neg_eq_left tmp n1583)
  have n1600 : ¬ m.v 29 = m.v 175 := (fun tmp => neg_eq_left tmp n1595)
  have n1784 : ¬ m.v 29 = m.v 159 := (fun tmp => neg_eq_left tmp n1778)
  have n3107 : ¬ m.v 21 = m.v 31 := (fun tmp => neg_eq_left tmp n3108)
  have n1994 : ¬ m.v 19 = m.v 175 := (fun tmp => neg_eq_left tmp n1988)
  have n2006 : ¬ m.v 21 = m.v 159 := (fun tmp => neg_eq_left tmp n2000)
  exact c7305 m n1515 n1527 n1540 n1588 n1600 n1613 n1772 n1784 n1797 n1994 n2006 n2019 n3095 n3107 n3119

theorem c107475 (m : Model) : m.v 31 ≤ m.v 47 → m.v 39 ≤ m.v 156 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p405 p1606 n1604
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p163 : m.v 39 ≤ m.v 12 := Classical.byContradiction (fun tmp => c103758 m p1606 tmp)
  have n113 : ¬ m.hi 103 := (fun tmp => c166 m tmp p163)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p2346 : m.v 103 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p155 p1606 tmp)
  have p1603 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total tmp n1604)
  have p517 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => c106074 m p1603 tmp)
  have p493 : m.v 157 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p786 p517 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c520 m tmp p493)
  have n207 : ¬ m.hi 668 := (fun tmp => c501 m tmp n220)
  have n478 : ¬ m.v 92 ≤ m.v 156 := (fun tmp => c503 m n207 tmp)
  have p477 : m.v 156 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n478 tmp)
  have p1236 : m.v 39 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p1606 p477 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c547 m tmp p517)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => c104054 m tmp n1604)
  have n1232 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1234)
  have n1086 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => c104061 m tmp n1604)
  have n1084 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1086)
  have p948 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c99887 m n1602 n1232 tmp n1084 n2342)
  have n946 : ¬ m.v 29 = m.v 85 := (fun tmp => c1069 m tmp p948)
  have p1085 : m.v 31 ≤ m.v 83 := Classical.byContradiction (fun tmp => c103372 m tmp p1603)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c427 m tmp p405)
  have p1537 : m.v 159 ≤ m.v 47 := Classical.byContradiction (fun tmp => c106149 m tmp p405)
  have p1167 : m.v 95 ≤ m.v 47 := Classical.byContradiction (fun tmp => c105167 m tmp p405)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c417 m p316 tmp)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have n408 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c430 m p316 tmp)
  have p437 : m.hi 815 := Classical.byContradiction (fun tmp => c698 m p396 tmp)
  have n656 : ¬ m.v 111 ≤ m.v 95 := (fun tmp => c706 m p396 tmp)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have n1012 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans p1085 tmp n408)
  have n699 : ¬ m.v 103 ≤ m.v 101 := (fun tmp => c752 m p437 tmp)
  have p657 : m.v 95 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n656)
  have p449 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n448)
  have n1010 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1012)
  have p700 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n699)
  have p2277 : m.v 159 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p513 p657 tmp)
  have p1162 : m.v 37 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p449 p1236 tmp)
  have p1532 : m.v 37 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p449 p1606 tmp)
  have p2272 : m.v 101 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p700 p2346 tmp)
  have n1528 : ¬ m.v 13 = m.v 83 := (fun tmp => c99436 m tmp p1532 p1537)
  have n2268 : ¬ m.v 13 = m.v 19 := (fun tmp => c107118 m tmp p2272 p2277)
  have p1158 : m.v 21 = m.v 83 := Classical.byContradiction (fun tmp => c99885 m n1010 n946 tmp n2268 n1528)
  have n1161 : ¬ m.outer 93 := (fun tmp => c1575 m p1158 tmp p1162)
  exact c1580 m p1158 n1161 p1167

theorem c107476 (m : Model) : ¬ m.v 31 ≤ m.v 47 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro n405 n1604
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p778 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107253 m tmp)
  have p784 : m.v 157 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107256 m tmp)
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107255 m tmp)
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107252 m tmp)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => c104054 m tmp n1604)
  have n1232 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1234)
  have n1086 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => c104061 m tmp n1604)
  have n1084 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1086)
  have p948 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c99887 m n1602 n1232 tmp n1084 n2342)
  have p944 : m.v 31 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_left p948 tmp)
  have n1421 : ¬ m.v 31 ≤ m.v 93 := (fun tmp => c107472 m tmp n1604)
  have n3123 : ¬ m.v 87 ≤ m.v 93 := (fun tmp => neg_trans p944 tmp n1421)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_left tmp n3123)
  have p1603 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total tmp n1604)
  have p517 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => c106074 m p1603 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c547 m tmp p517)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2753 : ¬ m.v 87 ≤ m.v 157 := (fun tmp => neg_trans tmp p786 n516)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => neg_eq_left tmp n2753)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have n2531 : ¬ m.v 95 ≤ m.v 157 := (fun tmp => neg_trans tmp p786 n514)
  have n2537 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_left tmp n2531)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have p1233 : m.v 23 ≤ m.v 83 := Classical.byContradiction (fun tmp => c102563 m tmp p1603)
  have p1085 : m.v 31 ≤ m.v 83 := Classical.byContradiction (fun tmp => c103372 m tmp p1603)
  have p404 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n405 tmp)
  have n316 : ¬ m.hi 239 := (fun tmp => c426 m tmp p404)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => c103893 m tmp p404)
  have p1018 : m.v 47 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p404 p944 tmp)
  have n180 : ¬ m.hi 175 := (fun tmp => c331 m tmp n316)
  have n399 : ¬ m.v 47 ≤ m.v 239 := (fun tmp => c421 m n316 tmp)
  have n401 : ¬ m.v 31 ≤ m.v 239 := (fun tmp => c423 m n316 tmp)
  have n154 : ¬ m.hi 111 := (fun tmp => c192 m tmp p188)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p1018 tmp n399)
  have n1536 : ¬ m.v 47 ≤ m.v 159 := (fun tmp => neg_trans tmp p778 n399)
  have n318 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c334 m n180 tmp)
  have n320 : ¬ m.v 23 ≤ m.v 175 := (fun tmp => c336 m n180 tmp)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p1085 tmp n401)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have p2252 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n2251 tmp)
  have n1540 : ¬ m.v 47 = m.v 159 := (fun tmp => neg_eq_left tmp n1536)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p1233 tmp n320)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p1603 tmp n185)
  have p575 : m.v 175 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p776 p2252 tmp)
  have p3119 : m.v 23 = m.v 29 := Classical.byContradiction (fun tmp => c107474 m n405 n1540 tmp)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n315 : ¬ m.hi 687 := (fun tmp => c616 m tmp p575)
  have p1243 : m.v 47 = m.v 93 := Classical.byContradiction (fun tmp => c107473 m p3119 tmp n1604)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have n578 : ¬ m.v 85 ≤ m.v 175 := (fun tmp => c619 m n315 tmp)
  have n584 : ¬ m.v 85 ≤ m.v 87 := (fun tmp => c625 m n315 tmp)
  have p1238 : m.v 47 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_eq_left p1243 tmp)
  have n2276 : ¬ m.v 111 ≤ m.v 159 := (fun tmp => neg_trans tmp p782 n574)
  have n2348 : ¬ m.v 111 ≤ m.v 157 := (fun tmp => neg_trans tmp p784 n574)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans tmp p782 n578)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans tmp p519 n584)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans tmp p2252 n584)
  have n2518 : ¬ m.v 93 ≤ m.v 159 := (fun tmp => neg_trans p1238 tmp n1536)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans p1238 tmp n318)
  have p658 : m.v 111 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_trans p182 p1238 tmp)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_left tmp n2276)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_left tmp n2348)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => neg_eq_left tmp n2518)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n396 : ¬ m.hi 751 := (fun tmp => c708 m tmp p658)
  have p2267 : m.v 95 = m.v 175 := Classical.byContradiction (fun tmp => c7320 m n2255 tmp n2280 n2328 n2340 n2353 n2512 n2524 n2537 n2734 n2746 n2759 n3104 n3116 n3129)
  have n653 : ¬ m.v 95 ≤ m.v 239 := (fun tmp => c703 m n396 tmp)
  have p2263 : m.v 95 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_eq_left p2267 tmp)
  exact neg_trans p2263 p776 n653

theorem c107477 (m : Model) : m.v 21 = m.v 83 → m.v 37 ≤ m.v 92 → m.v 95 ≤ m.v 47 → False := by
  intro p1158 p1162 p1167
  have n1161 : ¬ m.outer 93 := (fun tmp => c1575 m p1158 tmp p1162)
  exact c1580 m p1158 n1161 p1167

theorem c107480 (m : Model) : m.v 37 ≤ m.v 93 → m.v 92 ≤ m.v 37 → m.v 101 ≤ m.v 37 → False := by
  intro p1125 p1163 p127
  have p609 : m.v 92 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_trans p1163 p1125 tmp)
  have p604 : m.v 101 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_trans p127 p1125 tmp)
  have p343 : m.hi 741 := Classical.byContradiction (fun tmp => c652 m tmp p609)
  exact c647 m p343 p604

theorem c107485 (m : Model) : m.v 37 = m.v 93 → ¬ m.hi 175 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p1131 n180 n1604
  have p2014 : m.v 157 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107300 m tmp)
  have p820 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107277 m tmp)
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p822 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107278 m tmp)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n1258 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => c101981 m tmp n272)
  have n1257 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1258)
  have n262 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c273 m n126 tmp)
  have p261 : m.v 165 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n262 tmp)
  have p405 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107476 m tmp n1604)
  have n1606 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c107475 m p405 tmp n1604)
  have p1607 : m.v 156 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n1606 tmp)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c427 m tmp p405)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have p445 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n444)
  have n326 : ¬ m.v 21 ≤ m.v 47 := (fun tmp => c342 m n180 tmp)
  have n3219 : ¬ m.v 21 ≤ m.v 39 := (fun tmp => neg_trans tmp p445 n326)
  have n1865 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => neg_trans tmp p1607 n3219)
  have n1871 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n1865)
  have p1603 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total tmp n1604)
  have p2343 : m.v 15 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101368 m tmp p1603)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => c104054 m tmp n1604)
  have n1232 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1234)
  have n1086 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => c104061 m tmp n1604)
  have n1084 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1086)
  have p948 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c99887 m n1602 n1232 tmp n1084 n2342)
  have n947 : ¬ m.v 30 = m.v 86 := (fun tmp => c1070 m tmp p948)
  have p1233 : m.v 23 ≤ m.v 83 := Classical.byContradiction (fun tmp => c102563 m tmp p1603)
  have p1085 : m.v 31 ≤ m.v 83 := Classical.byContradiction (fun tmp => c103372 m tmp p1603)
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c419 m p316 tmp)
  have n422 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c444 m p330 tmp)
  have n1049 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1085 tmp n422)
  have n1047 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1049)
  have n181 : ¬ m.hi 119 := (fun tmp => c107080 m n947 p1603 p1233 p2343 n1047 tmp)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have p3097 : m.v 47 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p188 p2343 tmp)
  have n318 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c334 m n180 tmp)
  have n1719 : ¬ m.v 47 ≤ m.v 165 := (fun tmp => neg_trans tmp p822 n318)
  have n1840 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => neg_trans p3097 tmp n1719)
  have n1846 : ¬ m.v 19 = m.v 165 := (fun tmp => neg_eq_left tmp n1840)
  have p2505 : m.v 47 ≤ m.v 10 := Classical.byContradiction (fun tmp => c103856 m tmp p188)
  have n1246 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => neg_trans p2505 tmp n1719)
  have n1245 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1246)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n952 : ¬ m.v 13 ≤ m.v 165 := (fun tmp => neg_trans p190 tmp n1719)
  have n958 : ¬ m.v 13 = m.v 165 := (fun tmp => neg_eq_left tmp n952)
  have p517 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => c106074 m p1603 tmp)
  have p493 : m.v 157 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p786 p517 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c520 m tmp p493)
  have n207 : ¬ m.hi 668 := (fun tmp => c501 m tmp n220)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have p487 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n488 tmp)
  have n140 : ¬ m.hi 110 := (fun tmp => c171 m tmp n154)
  have n179 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c183 m n140 tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n422)
  have p3441 : m.v 30 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p423 p405 tmp)
  have n2701 : ¬ m.v 13 ≤ m.v 30 := (fun tmp => neg_trans tmp p3441 n191)
  have n2479 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c100876 m tmp n179)
  have n1529 : ¬ m.v 13 ≤ m.v 83 := (fun tmp => c107087 m tmp n947 n2479 n2701 n179)
  have p1530 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n1529 tmp)
  have p1641 : m.v 84 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p487 p1530 tmp)
  have p317 : m.v 175 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n318 tmp)
  have p1648 : m.v 167 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p820 p317 tmp)
  have n1649 : ¬ m.v 29 = m.v 156 := (fun tmp => c107173 m tmp p1648 p1641)
  have p994 : m.v 175 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p317 p188 tmp)
  have n995 : ¬ m.v 12 = m.v 165 := (fun tmp => c1170 m tmp p994)
  have n408 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c430 m p316 tmp)
  have p409 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n408)
  have p3121 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => c103056 m tmp p409)
  have n300 : ¬ m.v 20 ≤ m.v 23 := (fun tmp => c314 m n153 tmp)
  have n2960 : ¬ m.v 20 ≤ m.v 29 := (fun tmp => neg_trans tmp p3121 n300)
  have n2959 : ¬ m.v 20 = m.v 29 := (fun tmp => neg_eq_left tmp n2960)
  have n1852 : ¬ m.v 20 ≤ m.v 157 := (fun tmp => neg_trans tmp p2014 n300)
  have n1858 : ¬ m.v 20 = m.v 157 := (fun tmp => neg_eq_left tmp n1852)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c417 m p316 tmp)
  have p437 : m.hi 815 := Classical.byContradiction (fun tmp => c698 m p396 tmp)
  have n699 : ¬ m.v 103 ≤ m.v 101 := (fun tmp => c752 m p437 tmp)
  have p700 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n699)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p1424 : m.v 101 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p700 p155 tmp)
  have n298 : ¬ m.v 20 ≤ m.v 39 := (fun tmp => c312 m n153 tmp)
  have n1001 : ¬ m.v 20 ≤ m.v 101 := (fun tmp => neg_trans tmp p1424 n298)
  have n1007 : ¬ m.v 20 = m.v 101 := (fun tmp => neg_eq_left tmp n1001)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have p449 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n448)
  have p297 : m.v 39 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n298 tmp)
  have p269 : m.v 37 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_trans p449 p297 tmp)
  have n697 : ¬ m.v 111 ≤ m.v 101 := (fun tmp => c750 m p437 tmp)
  have p698 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n697)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have p1350 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p698 p182 tmp)
  have n964 : ¬ m.v 21 ≤ m.v 101 := (fun tmp => neg_trans tmp p1350 n326)
  have n970 : ¬ m.v 21 = m.v 101 := (fun tmp => neg_eq_left tmp n964)
  have n446 : ¬ m.v 47 ≤ m.v 37 := (fun tmp => c470 m p397 tmp)
  have p447 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n446)
  have p325 : m.v 47 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n326 tmp)
  have p267 : m.v 37 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p447 p325 tmp)
  have n1640 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans tmp p487 n1529)
  have n1639 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1640)
  have n99 : ¬ m.hi 102 := (fun tmp => c143 m tmp n113)
  have n85 : ¬ m.hi 101 := (fun tmp => c128 m tmp n99)
  have n138 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c140 m n85 tmp)
  have p137 : m.v 13 ≤ m.v 12 := Classical.byContradiction (fun tmp => neg_total n138 tmp)
  have n1492 : ¬ m.v 12 ≤ m.v 83 := (fun tmp => neg_trans p137 tmp n1529)
  have n1491 : ¬ m.v 12 = m.v 83 := (fun tmp => neg_eq_left tmp n1492)
  have n2368 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c100651 m tmp n138)
  have n2367 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2368)
  have n1628 : ¬ m.v 12 ≤ m.v 85 := (fun tmp => c100717 m tmp n138)
  have n1627 : ¬ m.v 12 = m.v 85 := (fun tmp => neg_eq_left tmp n1628)
  have n1528 : ¬ m.v 13 = m.v 83 := (fun tmp => neg_eq_left tmp n1529)
  have n128 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c130 m n85 tmp)
  have p127 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n128 tmp)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c482 m p411 tmp)
  have p459 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n458)
  have p3466 : m.v 37 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p449 p459 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 55 := (fun tmp => c206 m n181 tmp)
  have n3133 : ¬ m.v 19 ≤ m.v 55 := (fun tmp => neg_trans p2343 tmp n202)
  have n2948 : ¬ m.v 19 ≤ m.v 37 := (fun tmp => neg_trans tmp p3466 n3133)
  have n2947 : ¬ m.v 19 = m.v 37 := (fun tmp => neg_eq_left tmp n2948)
  have n2541 : ¬ m.v 10 ≤ m.v 55 := (fun tmp => c101271 m tmp n202)
  have n2356 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => neg_trans tmp p3466 n2541)
  have n2355 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2356)
  have p201 : m.v 55 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n202 tmp)
  have p3134 : m.v 55 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p201 p2343 tmp)
  have p2949 : m.v 37 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p3466 p3134 tmp)
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c741 m p437 tmp)
  have n708 : ¬ m.v 119 ≤ m.v 103 := (fun tmp => c762 m p450 tmp)
  have p709 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n708)
  have p3468 : m.v 101 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p700 p709 tmp)
  have n198 : ¬ m.v 15 ≤ m.v 119 := (fun tmp => c202 m n181 tmp)
  have n1801 : ¬ m.v 10 ≤ m.v 119 := (fun tmp => c101277 m tmp n198)
  have n1616 : ¬ m.v 10 ≤ m.v 101 := (fun tmp => neg_trans tmp p3468 n1801)
  have n1615 : ¬ m.v 10 = m.v 101 := (fun tmp => neg_eq_left tmp n1616)
  have n246 : ¬ m.hi 671 := (fun tmp => c547 m tmp p517)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have n656 : ¬ m.v 111 ≤ m.v 95 := (fun tmp => c706 m p396 tmp)
  have p657 : m.v 95 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n656)
  have p2277 : m.v 159 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p513 p657 tmp)
  have n1012 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans p1085 tmp n408)
  have n1010 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1012)
  have p1167 : m.v 95 ≤ m.v 47 := Classical.byContradiction (fun tmp => c105167 m tmp p405)
  have n484 : ¬ m.v 84 ≤ m.v 92 := (fun tmp => c509 m n207 tmp)
  have p483 : m.v 92 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n484 tmp)
  have n490 : ¬ m.v 93 ≤ m.v 157 := (fun tmp => c517 m n220 tmp)
  have p489 : m.v 157 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n490 tmp)
  have n496 : ¬ m.v 85 ≤ m.v 93 := (fun tmp => c523 m n220 tmp)
  have n946 : ¬ m.v 29 = m.v 85 := (fun tmp => c1069 m tmp p948)
  have n936 : ¬ m.v 28 = m.v 84 := (fun tmp => c1067 m tmp p948)
  have p1125 : m.v 37 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_eq_left p1131 tmp)
  have p1126 : m.v 93 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_right p1131 tmp)
  have n1121 : ¬ m.v 20 = m.v 83 := (fun tmp => c1515 m tmp p1131)
  have n351 : ¬ m.v 29 ≤ m.v 37 := (fun tmp => c103059 m p1125 tmp)
  have p350 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => c103593 m p1125 tmp)
  have n978 : ¬ m.v 85 ≤ m.v 37 := (fun tmp => neg_trans tmp p1125 n496)
  have n1163 : ¬ m.v 92 ≤ m.v 37 := (fun tmp => c107480 m p1125 tmp p127)
  have n1495 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans p1126 tmp n490)
  have p1496 : m.v 157 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p489 p1126 tmp)
  have n1482 : ¬ m.v 29 ≤ m.v 165 := (fun tmp => neg_trans tmp p261 n351)
  have n260 : ¬ m.hi 229 := (fun tmp => c367 m tmp p350)
  have n983 : ¬ m.v 37 = m.v 85 := (fun tmp => neg_eq_right tmp n978)
  have p1162 : m.v 37 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total tmp n1163)
  have n353 : ¬ m.v 28 ≤ m.v 37 := (fun tmp => c104710 m n1163 tmp)
  have n1015 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans p483 tmp n1163)
  have n1501 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1495)
  have n1630 : ¬ m.v 28 ≤ m.v 157 := (fun tmp => neg_trans tmp p1496 n353)
  have n1488 : ¬ m.v 29 = m.v 165 := (fun tmp => neg_eq_left tmp n1482)
  have n345 : ¬ m.v 37 ≤ m.v 229 := (fun tmp => c362 m n260 tmp)
  have n1158 : ¬ m.v 21 = m.v 83 := (fun tmp => c107477 m tmp p1162 p1167)
  have n1519 : ¬ m.v 28 ≤ m.v 165 := (fun tmp => neg_trans tmp p261 n353)
  have n1020 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1015)
  have n1636 : ¬ m.v 28 = m.v 157 := (fun tmp => neg_eq_left tmp n1630)
  have n1618 : ¬ m.v 19 ≤ m.v 229 := (fun tmp => neg_trans p2949 tmp n345)
  have n1470 : ¬ m.v 21 ≤ m.v 229 := (fun tmp => neg_trans p267 tmp n345)
  have n1507 : ¬ m.v 20 ≤ m.v 229 := (fun tmp => neg_trans p269 tmp n345)
  have p2268 : m.v 13 = m.v 19 := Classical.byContradiction (fun tmp => c99885 m n1010 n946 n1158 tmp n1528)
  have n1525 : ¬ m.v 28 = m.v 165 := (fun tmp => neg_eq_left tmp n1519)
  have n1624 : ¬ m.v 19 = m.v 229 := (fun tmp => neg_eq_left tmp n1618)
  have n1476 : ¬ m.v 21 = m.v 229 := (fun tmp => neg_eq_left tmp n1470)
  have n1513 : ¬ m.v 20 = m.v 229 := (fun tmp => neg_eq_left tmp n1507)
  have p2270 : m.v 19 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_eq_right p2268 tmp)
  have n2272 : ¬ m.v 101 ≤ m.v 156 := (fun tmp => c107118 m p2268 tmp p2277)
  have n2380 : ¬ m.v 13 ≤ m.v 20 := (fun tmp => c101522 m p2270 tmp)
  have n2232 : ¬ m.v 12 ≤ m.v 19 := (fun tmp => neg_trans tmp p2270 n138)
  have n1532 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => neg_trans p127 tmp n2272)
  have n2379 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_left tmp n2380)
  have n2231 : ¬ m.v 12 = m.v 19 := (fun tmp => neg_eq_left tmp n2232)
  have n1538 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1532)
  have p1269 : m.v 21 = m.v 84 := Classical.byContradiction (fun tmp => c7285 m n958 n970 n983 n995 n1007 n1020 n1245 n1257 tmp n1615 n1627 n1639 n2355 n2367 n2379)
  have p973 : m.v 28 = m.v 83 := Classical.byContradiction (fun tmp => c99884 m n936 tmp n1121 n2231 n1491)
  have p2971 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c7301 m n1476 n1488 n1501 n1513 n1525 n1538 n1624 n1636 n1649 n1846 n1858 n1871 n2947 n2959 tmp)
  have p1270 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_eq_left p1269 tmp)
  have p975 : m.v 83 ≤ m.v 28 := Classical.byContradiction (fun tmp => neg_eq_right p973 tmp)
  have p2973 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p2971 tmp)
  have p937 : m.v 28 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p2973 p1270 tmp)
  exact neg_trans p975 p937 n488

theorem c107486 (m : Model) : m.v 29 = m.v 92 → m.v 37 ≤ m.v 92 → ¬ m.hi 175 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p1279 p1162 n180 n1604
  have p2014 : m.v 157 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107300 m tmp)
  have p820 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107277 m tmp)
  have p822 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107278 m tmp)
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p1603 : m.v 15 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total tmp n1604)
  have n2344 : ¬ m.v 19 ≤ m.v 15 := (fun tmp => c104038 m tmp n1604)
  have n2342 : ¬ m.v 15 = m.v 19 := (fun tmp => neg_eq_right tmp n2344)
  have n1602 : ¬ m.v 15 = m.v 83 := (fun tmp => neg_eq_right tmp n1604)
  have n1234 : ¬ m.v 83 ≤ m.v 23 := (fun tmp => c104054 m tmp n1604)
  have n1232 : ¬ m.v 23 = m.v 83 := (fun tmp => neg_eq_right tmp n1234)
  have n1086 : ¬ m.v 83 ≤ m.v 31 := (fun tmp => c104061 m tmp n1604)
  have n1084 : ¬ m.v 31 = m.v 83 := (fun tmp => neg_eq_right tmp n1086)
  have p948 : m.v 31 = m.v 87 := Classical.byContradiction (fun tmp => c99887 m n1602 n1232 tmp n1084 n2342)
  have n947 : ¬ m.v 30 = m.v 86 := (fun tmp => c1070 m tmp p948)
  have p2343 : m.v 15 ≤ m.v 19 := Classical.byContradiction (fun tmp => c101368 m tmp p1603)
  have p1233 : m.v 23 ≤ m.v 83 := Classical.byContradiction (fun tmp => c102563 m tmp p1603)
  have p1085 : m.v 31 ≤ m.v 83 := Classical.byContradiction (fun tmp => c103372 m tmp p1603)
  have p405 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107476 m tmp n1604)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c427 m tmp p405)
  have p330 : m.hi 247 := Classical.byContradiction (fun tmp => c419 m p316 tmp)
  have n422 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c444 m p330 tmp)
  have n1049 : ¬ m.v 83 ≤ m.v 30 := (fun tmp => neg_trans p1085 tmp n422)
  have n1047 : ¬ m.v 30 = m.v 83 := (fun tmp => neg_eq_right tmp n1049)
  have n181 : ¬ m.hi 119 := (fun tmp => c107080 m n947 p1603 p1233 p2343 n1047 tmp)
  have n154 : ¬ m.hi 111 := (fun tmp => c185 m tmp n181)
  have n113 : ¬ m.hi 103 := (fun tmp => c157 m tmp n154)
  have n99 : ¬ m.hi 102 := (fun tmp => c143 m tmp n113)
  have n85 : ¬ m.hi 101 := (fun tmp => c128 m tmp n99)
  have n128 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c130 m n85 tmp)
  have p127 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n128 tmp)
  have p517 : m.v 159 ≤ m.v 83 := Classical.byContradiction (fun tmp => c106074 m p1603 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c547 m tmp p517)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c417 m p316 tmp)
  have n656 : ¬ m.v 111 ≤ m.v 95 := (fun tmp => c706 m p396 tmp)
  have p657 : m.v 95 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n656)
  have p2277 : m.v 159 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p513 p657 tmp)
  have n946 : ¬ m.v 29 = m.v 85 := (fun tmp => c1069 m tmp p948)
  have n140 : ¬ m.hi 110 := (fun tmp => c171 m tmp n154)
  have n179 : ¬ m.v 13 ≤ m.v 14 := (fun tmp => c183 m n140 tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n422)
  have p3441 : m.v 30 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p423 p405 tmp)
  have n191 : ¬ m.v 13 ≤ m.v 47 := (fun tmp => c195 m n154 tmp)
  have n2701 : ¬ m.v 13 ≤ m.v 30 := (fun tmp => neg_trans tmp p3441 n191)
  have n2479 : ¬ m.v 13 ≤ m.v 22 := (fun tmp => c100876 m tmp n179)
  have n1529 : ¬ m.v 13 ≤ m.v 83 := (fun tmp => c107087 m tmp n947 n2479 n2701 n179)
  have n1528 : ¬ m.v 13 = m.v 83 := (fun tmp => neg_eq_left tmp n1529)
  have n408 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c430 m p316 tmp)
  have n1012 : ¬ m.v 83 ≤ m.v 29 := (fun tmp => neg_trans p1085 tmp n408)
  have n1010 : ¬ m.v 29 = m.v 83 := (fun tmp => neg_eq_right tmp n1012)
  have p1167 : m.v 95 ≤ m.v 47 := Classical.byContradiction (fun tmp => c105167 m tmp p405)
  have n1158 : ¬ m.v 21 = m.v 83 := (fun tmp => c107477 m tmp p1162 p1167)
  have p2268 : m.v 13 = m.v 19 := Classical.byContradiction (fun tmp => c99885 m n1010 n946 n1158 tmp n1528)
  have n2272 : ¬ m.v 101 ≤ m.v 156 := (fun tmp => c107118 m p2268 tmp p2277)
  have n1532 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => neg_trans p127 tmp n2272)
  have n1538 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1532)
  have p2270 : m.v 19 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_eq_right p2268 tmp)
  have n2380 : ¬ m.v 13 ≤ m.v 20 := (fun tmp => c101522 m p2270 tmp)
  have n2379 : ¬ m.v 13 = m.v 20 := (fun tmp => neg_eq_left tmp n2380)
  have p352 : m.v 37 ≤ m.v 28 := Classical.byContradiction (fun tmp => c103587 m p1162 tmp)
  have n260 : ¬ m.hi 229 := (fun tmp => c369 m tmp p352)
  have n355 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c372 m n260 tmp)
  have n1630 : ¬ m.v 28 ≤ m.v 157 := (fun tmp => c102894 m tmp n355)
  have n1636 : ¬ m.v 28 = m.v 157 := (fun tmp => neg_eq_left tmp n1630)
  have n153 : ¬ m.hi 167 := (fun tmp => c302 m tmp n180)
  have n139 : ¬ m.hi 166 := (fun tmp => c287 m tmp n153)
  have n126 : ¬ m.hi 165 := (fun tmp => c271 m tmp n139)
  have n262 : ¬ m.v 37 ≤ m.v 165 := (fun tmp => c273 m n126 tmp)
  have p261 : m.v 165 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n262 tmp)
  have n351 : ¬ m.v 29 ≤ m.v 37 := (fun tmp => c368 m n260 tmp)
  have n1482 : ¬ m.v 29 ≤ m.v 165 := (fun tmp => neg_trans tmp p261 n351)
  have n1488 : ¬ m.v 29 = m.v 165 := (fun tmp => neg_eq_left tmp n1482)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have p449 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n448)
  have n298 : ¬ m.v 20 ≤ m.v 39 := (fun tmp => c312 m n153 tmp)
  have p297 : m.v 39 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_total n298 tmp)
  have p269 : m.v 37 ≤ m.v 20 := Classical.byContradiction (fun tmp => neg_trans p449 p297 tmp)
  have n345 : ¬ m.v 37 ≤ m.v 229 := (fun tmp => c362 m n260 tmp)
  have n1507 : ¬ m.v 20 ≤ m.v 229 := (fun tmp => neg_trans p269 tmp n345)
  have n1513 : ¬ m.v 20 = m.v 229 := (fun tmp => neg_eq_left tmp n1507)
  have n446 : ¬ m.v 47 ≤ m.v 37 := (fun tmp => c470 m p397 tmp)
  have p447 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n446)
  have n326 : ¬ m.v 21 ≤ m.v 47 := (fun tmp => c342 m n180 tmp)
  have p325 : m.v 47 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_total n326 tmp)
  have p267 : m.v 37 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_trans p447 p325 tmp)
  have n1470 : ¬ m.v 21 ≤ m.v 229 := (fun tmp => neg_trans p267 tmp n345)
  have n1476 : ¬ m.v 21 = m.v 229 := (fun tmp => neg_eq_left tmp n1470)
  have p411 : m.hi 311 := Classical.byContradiction (fun tmp => c461 m p397 tmp)
  have n458 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c482 m p411 tmp)
  have p459 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_total tmp n458)
  have p3466 : m.v 37 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p449 p459 tmp)
  have n202 : ¬ m.v 15 ≤ m.v 55 := (fun tmp => c206 m n181 tmp)
  have p201 : m.v 55 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n202 tmp)
  have p3134 : m.v 55 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p201 p2343 tmp)
  have p2949 : m.v 37 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p3466 p3134 tmp)
  have n1618 : ¬ m.v 19 ≤ m.v 229 := (fun tmp => neg_trans p2949 tmp n345)
  have n1624 : ¬ m.v 19 = m.v 229 := (fun tmp => neg_eq_left tmp n1618)
  have p350 : m.v 37 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total n351 tmp)
  have n353 : ¬ m.v 28 ≤ m.v 37 := (fun tmp => c102861 m p1162 tmp)
  have n1519 : ¬ m.v 28 ≤ m.v 165 := (fun tmp => neg_trans tmp p261 n353)
  have n1525 : ¬ m.v 28 = m.v 165 := (fun tmp => neg_eq_left tmp n1519)
  have p493 : m.v 157 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p786 p517 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c520 m tmp p493)
  have n207 : ¬ m.hi 668 := (fun tmp => c501 m tmp n220)
  have n484 : ¬ m.v 84 ≤ m.v 92 := (fun tmp => c509 m n207 tmp)
  have n1015 : ¬ m.v 84 ≤ m.v 37 := (fun tmp => neg_trans tmp p1162 n484)
  have n1020 : ¬ m.v 37 = m.v 84 := (fun tmp => neg_eq_right tmp n1015)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n1258 : ¬ m.v 20 ≤ m.v 85 := (fun tmp => c101981 m tmp n272)
  have n1257 : ¬ m.v 20 = m.v 85 := (fun tmp => neg_eq_left tmp n1258)
  have n1606 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c107475 m p405 tmp n1604)
  have p1607 : m.v 156 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n1606 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have p445 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n444)
  have n3219 : ¬ m.v 21 ≤ m.v 39 := (fun tmp => neg_trans tmp p445 n326)
  have n1865 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => neg_trans tmp p1607 n3219)
  have n1871 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n1865)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c193 m n154 tmp)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have p3097 : m.v 47 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p188 p2343 tmp)
  have n318 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c334 m n180 tmp)
  have n1719 : ¬ m.v 47 ≤ m.v 165 := (fun tmp => neg_trans tmp p822 n318)
  have n1840 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => neg_trans p3097 tmp n1719)
  have n1846 : ¬ m.v 19 = m.v 165 := (fun tmp => neg_eq_left tmp n1840)
  have p2505 : m.v 47 ≤ m.v 10 := Classical.byContradiction (fun tmp => c103856 m tmp p188)
  have n1246 : ¬ m.v 10 ≤ m.v 165 := (fun tmp => neg_trans p2505 tmp n1719)
  have n1245 : ¬ m.v 10 = m.v 165 := (fun tmp => neg_eq_left tmp n1246)
  have p190 : m.v 47 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n191 tmp)
  have n952 : ¬ m.v 13 ≤ m.v 165 := (fun tmp => neg_trans p190 tmp n1719)
  have n958 : ¬ m.v 13 = m.v 165 := (fun tmp => neg_eq_left tmp n952)
  have n488 : ¬ m.v 83 ≤ m.v 84 := (fun tmp => c513 m n207 tmp)
  have p487 : m.v 84 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n488 tmp)
  have p1530 : m.v 83 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_total n1529 tmp)
  have p1641 : m.v 84 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p487 p1530 tmp)
  have p317 : m.v 175 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n318 tmp)
  have p1648 : m.v 167 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p820 p317 tmp)
  have n1649 : ¬ m.v 29 = m.v 156 := (fun tmp => c107173 m tmp p1648 p1641)
  have p994 : m.v 175 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p317 p188 tmp)
  have n995 : ¬ m.v 12 = m.v 165 := (fun tmp => c1170 m tmp p994)
  have p409 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n408)
  have p3121 : m.v 29 ≤ m.v 23 := Classical.byContradiction (fun tmp => c103056 m tmp p409)
  have n300 : ¬ m.v 20 ≤ m.v 23 := (fun tmp => c314 m n153 tmp)
  have n2960 : ¬ m.v 20 ≤ m.v 29 := (fun tmp => neg_trans tmp p3121 n300)
  have n2959 : ¬ m.v 20 = m.v 29 := (fun tmp => neg_eq_left tmp n2960)
  have n1852 : ¬ m.v 20 ≤ m.v 157 := (fun tmp => neg_trans tmp p2014 n300)
  have n1858 : ¬ m.v 20 = m.v 157 := (fun tmp => neg_eq_left tmp n1852)
  have p437 : m.hi 815 := Classical.byContradiction (fun tmp => c698 m p396 tmp)
  have n699 : ¬ m.v 103 ≤ m.v 101 := (fun tmp => c752 m p437 tmp)
  have p700 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n699)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have p1424 : m.v 101 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p700 p155 tmp)
  have n1001 : ¬ m.v 20 ≤ m.v 101 := (fun tmp => neg_trans tmp p1424 n298)
  have n1007 : ¬ m.v 20 = m.v 101 := (fun tmp => neg_eq_left tmp n1001)
  have n697 : ¬ m.v 111 ≤ m.v 101 := (fun tmp => c750 m p437 tmp)
  have p698 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n697)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have p1350 : m.v 101 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p698 p182 tmp)
  have n964 : ¬ m.v 21 ≤ m.v 101 := (fun tmp => neg_trans tmp p1350 n326)
  have n970 : ¬ m.v 21 = m.v 101 := (fun tmp => neg_eq_left tmp n964)
  have n1640 : ¬ m.v 13 ≤ m.v 84 := (fun tmp => neg_trans tmp p487 n1529)
  have n1639 : ¬ m.v 13 = m.v 84 := (fun tmp => neg_eq_left tmp n1640)
  have n138 : ¬ m.v 12 ≤ m.v 13 := (fun tmp => c140 m n85 tmp)
  have n2368 : ¬ m.v 12 ≤ m.v 21 := (fun tmp => c100651 m tmp n138)
  have n2367 : ¬ m.v 12 = m.v 21 := (fun tmp => neg_eq_left tmp n2368)
  have n1628 : ¬ m.v 12 ≤ m.v 85 := (fun tmp => c100717 m tmp n138)
  have n1627 : ¬ m.v 12 = m.v 85 := (fun tmp => neg_eq_left tmp n1628)
  have n3133 : ¬ m.v 19 ≤ m.v 55 := (fun tmp => neg_trans p2343 tmp n202)
  have n2948 : ¬ m.v 19 ≤ m.v 37 := (fun tmp => neg_trans tmp p3466 n3133)
  have n2947 : ¬ m.v 19 = m.v 37 := (fun tmp => neg_eq_left tmp n2948)
  have n2541 : ¬ m.v 10 ≤ m.v 55 := (fun tmp => c101271 m tmp n202)
  have n2356 : ¬ m.v 10 ≤ m.v 37 := (fun tmp => neg_trans tmp p3466 n2541)
  have n2355 : ¬ m.v 10 = m.v 37 := (fun tmp => neg_eq_left tmp n2356)
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c741 m p437 tmp)
  have n708 : ¬ m.v 119 ≤ m.v 103 := (fun tmp => c762 m p450 tmp)
  have p709 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n708)
  have p3468 : m.v 101 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p700 p709 tmp)
  have n198 : ¬ m.v 15 ≤ m.v 119 := (fun tmp => c202 m n181 tmp)
  have n1801 : ¬ m.v 10 ≤ m.v 119 := (fun tmp => c101277 m tmp n198)
  have n1616 : ¬ m.v 10 ≤ m.v 101 := (fun tmp => neg_trans tmp p3468 n1801)
  have n1615 : ¬ m.v 10 = m.v 101 := (fun tmp => neg_eq_left tmp n1616)
  have n695 : ¬ m.v 111 ≤ m.v 103 := (fun tmp => c748 m p437 tmp)
  have p696 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n695)
  have p1278 : m.v 103 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p696 p182 tmp)
  have n492 : ¬ m.v 85 ≤ m.v 157 := (fun tmp => c519 m n220 tmp)
  have n1269 : ¬ m.v 21 = m.v 84 := (fun tmp => c1875 m tmp p1279)
  have p1272 : m.outer 101 := Classical.byContradiction (fun tmp => c1858 m p1279 tmp p1278)
  have p983 : m.v 37 = m.v 85 := Classical.byContradiction (fun tmp => c7285 m n958 n970 tmp n995 n1007 n1020 n1245 n1257 n1269 n1615 n1627 n1639 n2355 n2367 n2379)
  have n1271 : ¬ m.v 84 ≤ m.v 21 := (fun tmp => c1853 m p1279 p1272 tmp)
  have p978 : m.v 85 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_right p983 tmp)
  have p1270 : m.v 21 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total tmp n1271)
  have n1495 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans p978 tmp n492)
  have p941 : m.v 85 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_trans p978 p350 tmp)
  have n1501 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1495)
  have n939 : ¬ m.outer 83 := (fun tmp => c1061 m p948 tmp p941)
  have p2971 : m.v 21 = m.v 28 := Classical.byContradiction (fun tmp => c7301 m n1476 n1488 n1501 n1513 n1525 n1538 n1624 n1636 n1649 n1846 n1858 n1871 n2947 n2959 tmp)
  have n937 : ¬ m.v 28 ≤ m.v 84 := (fun tmp => c1060 m p948 n939 tmp)
  have p2973 : m.v 28 ≤ m.v 21 := Classical.byContradiction (fun tmp => neg_eq_right p2971 tmp)
  exact neg_trans p2973 p1270 n937


end RectangularCircumradii.Signed.Eight
