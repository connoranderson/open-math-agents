import EightR15

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c99553 (m : Model) : m.hi 95 → False := by
  intro p58
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c113 m p58 n112

theorem c99554 (m : Model) : m.hi 158 → False := by
  intro p98
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c242 m p98 n112

theorem c99555 (m : Model) : m.v 31 ≤ m.v 159 → False := by
  intro p248
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c258 m n112 p248

theorem c99556 (m : Model) : m.v 23 ≤ m.v 159 → False := by
  intro p250
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c260 m n112 p250

theorem c99557 (m : Model) : m.v 19 ≤ m.v 159 → False := by
  intro p252
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c262 m n112 p252

theorem c99558 (m : Model) : m.v 23 ≤ m.v 31 → False := by
  intro p254
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c264 m n112 p254

theorem c99559 (m : Model) : m.v 19 ≤ m.v 31 → False := by
  intro p256
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c266 m n112 p256

theorem c99560 (m : Model) : m.v 19 ≤ m.v 23 → False := by
  intro p258
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c268 m n112 p258

theorem c99561 (m : Model) : m.v 23 ≤ m.v 95 → False := by
  intro p931
  have n112 : ¬ m.hi 159 := (fun tmp => c99552 m tmp)
  exact c99498 m n112 p931

theorem c99562 (m : Model) : m.hi 87 → False := by
  intro p45
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c56 m p45 n58

theorem c99563 (m : Model) : m.hi 94 → False := by
  intro p44
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c100 m p44 n58

theorem c99564 (m : Model) : m.v 31 ≤ m.v 95 → False := by
  intro p115
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c116 m n58 p115

theorem c99565 (m : Model) : m.v 15 ≤ m.v 95 → False := by
  intro p117
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c118 m n58 p117

theorem c99566 (m : Model) : m.v 11 ≤ m.v 95 → False := by
  intro p119
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c120 m n58 p119

theorem c99567 (m : Model) : m.v 15 ≤ m.v 31 → False := by
  intro p121
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c122 m n58 p121

theorem c99568 (m : Model) : m.v 11 ≤ m.v 31 → False := by
  intro p123
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c124 m n58 p123

theorem c99569 (m : Model) : m.v 11 ≤ m.v 15 → False := by
  intro p125
  have n58 : ¬ m.hi 95 := (fun tmp => c99553 m tmp)
  exact c126 m n58 p125

theorem c99570 (m : Model) : m.hi 157 → False := by
  intro p84
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c227 m p84 n98

theorem c99571 (m : Model) : m.v 30 ≤ m.v 158 → False := by
  intro p235
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c244 m n98 p235

theorem c99572 (m : Model) : m.v 22 ≤ m.v 158 → False := by
  intro p237
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c246 m n98 p237

theorem c99573 (m : Model) : m.v 19 ≤ m.v 158 → False := by
  intro p239
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c248 m n98 p239

theorem c99574 (m : Model) : m.v 22 ≤ m.v 30 → False := by
  intro p241
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c250 m n98 p241

theorem c99575 (m : Model) : m.v 19 ≤ m.v 30 → False := by
  intro p243
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c252 m n98 p243

theorem c99576 (m : Model) : m.v 19 ≤ m.v 22 → False := by
  intro p245
  have n98 : ¬ m.hi 158 := (fun tmp => c99554 m tmp)
  exact c254 m n98 p245

theorem c99577 (m : Model) : ¬ m.v 159 ≤ m.v 31 → False := by
  intro n247
  have n248 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c99555 m tmp)
  exact neg_total n248 n247

theorem c99578 (m : Model) : ¬ m.v 159 ≤ m.v 23 → False := by
  intro n249
  have n250 : ¬ m.v 23 ≤ m.v 159 := (fun tmp => c99556 m tmp)
  exact neg_total n250 n249

theorem c99579 (m : Model) : ¬ m.v 159 ≤ m.v 19 → False := by
  intro n251
  have n252 : ¬ m.v 19 ≤ m.v 159 := (fun tmp => c99557 m tmp)
  exact neg_total n252 n251

theorem c99580 (m : Model) : ¬ m.v 31 ≤ m.v 23 → False := by
  intro n253
  have n254 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c99558 m tmp)
  exact neg_total n254 n253

theorem c99581 (m : Model) : ¬ m.v 31 ≤ m.v 19 → False := by
  intro n255
  have n256 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c99559 m tmp)
  exact neg_total n256 n255

theorem c99582 (m : Model) : ¬ m.v 23 ≤ m.v 19 → False := by
  intro n257
  have n258 : ¬ m.v 19 ≤ m.v 23 := (fun tmp => c99560 m tmp)
  exact neg_total n258 n257

theorem c99583 (m : Model) : m.v 23 = m.v 95 → False := by
  intro p935
  have n931 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c99561 m tmp)
  exact neg_eq_left p935 n931

theorem c99584 (m : Model) : ¬ m.v 95 ≤ m.v 23 → False := by
  intro n932
  have n931 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c99561 m tmp)
  exact neg_total n931 n932

theorem c99585 (m : Model) : m.v 19 ≤ m.v 95 → False := by
  intro p1073
  have n931 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c99561 m tmp)
  have p257 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99582 m tmp)
  exact neg_trans p257 p1073 n931

theorem c99586 (m : Model) : m.hi 86 → False := by
  intro p31
  have n45 : ¬ m.hi 87 := (fun tmp => c99562 m tmp)
  exact c43 m p31 n45

theorem c99587 (m : Model) : m.v 23 ≤ m.v 87 → False := by
  intro p60
  have n45 : ¬ m.hi 87 := (fun tmp => c99562 m tmp)
  exact c58 m n45 p60

theorem c99588 (m : Model) : m.v 15 ≤ m.v 87 → False := by
  intro p62
  have n45 : ¬ m.hi 87 := (fun tmp => c99562 m tmp)
  exact c60 m n45 p62

theorem c99590 (m : Model) : m.v 15 ≤ m.v 23 → False := by
  intro p66
  have n45 : ¬ m.hi 87 := (fun tmp => c99562 m tmp)
  exact c64 m n45 p66

theorem c99591 (m : Model) : m.v 10 ≤ m.v 23 → False := by
  intro p68
  have n45 : ¬ m.hi 87 := (fun tmp => c99562 m tmp)
  exact c66 m n45 p68

theorem c99592 (m : Model) : m.v 10 ≤ m.v 15 → False := by
  intro p70
  have n45 : ¬ m.hi 87 := (fun tmp => c99562 m tmp)
  exact c68 m n45 p70

theorem c99593 (m : Model) : m.hi 93 → False := by
  intro p30
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c85 m p30 n44

theorem c99594 (m : Model) : m.v 30 ≤ m.v 94 → False := by
  intro p101
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c102 m n44 p101

theorem c99595 (m : Model) : m.v 14 ≤ m.v 94 → False := by
  intro p103
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c104 m n44 p103

theorem c99596 (m : Model) : m.v 11 ≤ m.v 94 → False := by
  intro p105
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c106 m n44 p105

theorem c99597 (m : Model) : m.v 14 ≤ m.v 30 → False := by
  intro p107
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c108 m n44 p107

theorem c99598 (m : Model) : m.v 11 ≤ m.v 30 → False := by
  intro p109
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c110 m n44 p109

theorem c99599 (m : Model) : m.v 11 ≤ m.v 14 → False := by
  intro p111
  have n44 : ¬ m.hi 94 := (fun tmp => c99563 m tmp)
  exact c112 m n44 p111

theorem c99600 (m : Model) : ¬ m.v 95 ≤ m.v 31 → False := by
  intro n114
  have n115 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c99564 m tmp)
  exact neg_total n115 n114

theorem c99601 (m : Model) : ¬ m.v 95 ≤ m.v 15 → False := by
  intro n116
  have n117 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c99565 m tmp)
  exact neg_total n117 n116

theorem c99602 (m : Model) : ¬ m.v 95 ≤ m.v 11 → False := by
  intro n118
  have n119 : ¬ m.v 11 ≤ m.v 95 := (fun tmp => c99566 m tmp)
  exact neg_total n119 n118

theorem c99603 (m : Model) : ¬ m.v 31 ≤ m.v 15 → False := by
  intro n120
  have n121 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c99567 m tmp)
  exact neg_total n121 n120

theorem c99604 (m : Model) : ¬ m.v 31 ≤ m.v 11 → False := by
  intro n122
  have n123 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c99568 m tmp)
  exact neg_total n123 n122

theorem c99605 (m : Model) : ¬ m.v 15 ≤ m.v 11 → False := by
  intro n124
  have n125 : ¬ m.v 11 ≤ m.v 15 := (fun tmp => c99569 m tmp)
  exact neg_total n125 n124

theorem c99606 (m : Model) : m.hi 156 → False := by
  intro p71
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c212 m p71 n84

theorem c99607 (m : Model) : m.v 29 ≤ m.v 157 → False := by
  intro p222
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c229 m n84 p222

theorem c99608 (m : Model) : m.v 21 ≤ m.v 157 → False := by
  intro p224
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c231 m n84 p224

theorem c99609 (m : Model) : m.v 19 ≤ m.v 157 → False := by
  intro p226
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c233 m n84 p226

theorem c99610 (m : Model) : m.v 21 ≤ m.v 29 → False := by
  intro p228
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c235 m n84 p228

theorem c99611 (m : Model) : m.v 19 ≤ m.v 29 → False := by
  intro p230
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c237 m n84 p230

theorem c99612 (m : Model) : m.v 19 ≤ m.v 21 → False := by
  intro p232
  have n84 : ¬ m.hi 157 := (fun tmp => c99570 m tmp)
  exact c239 m n84 p232

theorem c99613 (m : Model) : ¬ m.v 158 ≤ m.v 30 → False := by
  intro n234
  have n235 : ¬ m.v 30 ≤ m.v 158 := (fun tmp => c99571 m tmp)
  exact neg_total n235 n234

theorem c99614 (m : Model) : ¬ m.v 158 ≤ m.v 22 → False := by
  intro n236
  have n237 : ¬ m.v 22 ≤ m.v 158 := (fun tmp => c99572 m tmp)
  exact neg_total n237 n236

theorem c99615 (m : Model) : ¬ m.v 158 ≤ m.v 19 → False := by
  intro n238
  have n239 : ¬ m.v 19 ≤ m.v 158 := (fun tmp => c99573 m tmp)
  exact neg_total n239 n238

theorem c99616 (m : Model) : ¬ m.v 30 ≤ m.v 22 → False := by
  intro n240
  have n241 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c99574 m tmp)
  exact neg_total n241 n240

theorem c99617 (m : Model) : ¬ m.v 30 ≤ m.v 19 → False := by
  intro n242
  have n243 : ¬ m.v 19 ≤ m.v 30 := (fun tmp => c99575 m tmp)
  exact neg_total n243 n242

theorem c99618 (m : Model) : ¬ m.v 22 ≤ m.v 19 → False := by
  intro n244
  have n245 : ¬ m.v 19 ≤ m.v 22 := (fun tmp => c99576 m tmp)
  exact neg_total n245 n244

theorem c99619 (m : Model) : m.v 11 ≤ m.v 159 → False := by
  intro p1061
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  have n123 : ¬ m.v 11 ≤ m.v 31 := (fun tmp => c99568 m tmp)
  exact neg_trans p1061 p247 n123

theorem c99620 (m : Model) : m.v 15 ≤ m.v 159 → False := by
  intro p919
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  have n121 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c99567 m tmp)
  exact neg_trans p919 p247 n121

theorem c99621 (m : Model) : ¬ m.v 159 ≤ m.v 11 → False := by
  intro n1062
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  have p122 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99604 m tmp)
  exact neg_trans p247 p122 n1062

theorem c99622 (m : Model) : ¬ m.v 159 ≤ m.v 15 → False := by
  intro n920
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p247 p120 n920

theorem c99623 (m : Model) : m.v 10 ≤ m.v 159 → False := by
  intro p1209
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  have n68 : ¬ m.v 10 ≤ m.v 23 := (fun tmp => c99591 m tmp)
  exact neg_trans p1209 p249 n68

theorem c99624 (m : Model) : m.v 10 ≤ m.v 31 → False := by
  intro p2319
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  have n68 : ¬ m.v 10 ≤ m.v 23 := (fun tmp => c99591 m tmp)
  exact neg_trans p2319 p253 n68

theorem c99625 (m : Model) : ¬ m.v 95 ≤ m.v 19 → False := by
  intro n1074
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p255 n1074

theorem c99626 (m : Model) : m.v 19 ≤ m.v 87 → False := by
  intro p1221
  have p257 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99582 m tmp)
  have n60 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c99587 m tmp)
  exact neg_trans p257 p1221 n60

theorem c99627 (m : Model) : m.v 20 = m.v 92 → False := by
  intro p924
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact c1011 m p924 p932

theorem c99628 (m : Model) : m.v 21 = m.v 93 → False := by
  intro p933
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact c1016 m p933 p932

theorem c99629 (m : Model) : m.v 22 = m.v 94 → False := by
  intro p934
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact c1021 m p934 p932

theorem c99630 (m : Model) : m.v 19 = m.v 95 → False := by
  intro p1072
  have n1073 : ¬ m.v 19 ≤ m.v 95 := (fun tmp => c99585 m tmp)
  exact neg_eq_left p1072 n1073

theorem c99631 (m : Model) : m.hi 85 → False := by
  intro p17
  have n31 : ¬ m.hi 86 := (fun tmp => c99586 m tmp)
  exact c29 m p17 n31

theorem c99632 (m : Model) : m.v 22 ≤ m.v 86 → False := by
  intro p47
  have n31 : ¬ m.hi 86 := (fun tmp => c99586 m tmp)
  exact c45 m n31 p47

theorem c99633 (m : Model) : m.v 14 ≤ m.v 86 → False := by
  intro p49
  have n31 : ¬ m.hi 86 := (fun tmp => c99586 m tmp)
  exact c47 m n31 p49

theorem c99635 (m : Model) : m.v 14 ≤ m.v 22 → False := by
  intro p53
  have n31 : ¬ m.hi 86 := (fun tmp => c99586 m tmp)
  exact c51 m n31 p53

theorem c99636 (m : Model) : m.v 10 ≤ m.v 22 → False := by
  intro p55
  have n31 : ¬ m.hi 86 := (fun tmp => c99586 m tmp)
  exact c53 m n31 p55

theorem c99637 (m : Model) : m.v 10 ≤ m.v 14 → False := by
  intro p57
  have n31 : ¬ m.hi 86 := (fun tmp => c99586 m tmp)
  exact c55 m n31 p57

theorem c99638 (m : Model) : ¬ m.v 87 ≤ m.v 23 → False := by
  intro n59
  have n60 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c99587 m tmp)
  exact neg_total n60 n59

theorem c99639 (m : Model) : ¬ m.v 87 ≤ m.v 15 → False := by
  intro n61
  have n62 : ¬ m.v 15 ≤ m.v 87 := (fun tmp => c99588 m tmp)
  exact neg_total n62 n61

theorem c99640 (m : Model) : m.v 11 ≤ m.v 87 → False := by
  intro p1591
  have n62 : ¬ m.v 15 ≤ m.v 87 := (fun tmp => c99588 m tmp)
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p1591 n62

theorem c99642 (m : Model) : ¬ m.v 23 ≤ m.v 15 → False := by
  intro n65
  have n66 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c99590 m tmp)
  exact neg_total n66 n65

theorem c99643 (m : Model) : m.v 11 ≤ m.v 23 → False := by
  intro p2331
  have n66 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c99590 m tmp)
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p2331 n66

theorem c99644 (m : Model) : ¬ m.v 23 ≤ m.v 10 → False := by
  intro n67
  have n68 : ¬ m.v 10 ≤ m.v 23 := (fun tmp => c99591 m tmp)
  exact neg_total n68 n67

theorem c99645 (m : Model) : m.v 10 ≤ m.v 95 → False := by
  intro p1579
  have n68 : ¬ m.v 10 ≤ m.v 23 := (fun tmp => c99591 m tmp)
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p1579 p932 n68

theorem c99646 (m : Model) : ¬ m.v 15 ≤ m.v 10 → False := by
  intro n69
  have n70 : ¬ m.v 10 ≤ m.v 15 := (fun tmp => c99592 m tmp)
  exact neg_total n70 n69

theorem c99647 (m : Model) : m.hi 92 → False := by
  intro p16
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c70 m p16 n30

theorem c99648 (m : Model) : m.v 29 ≤ m.v 93 → False := by
  intro p87
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c87 m n30 p87

theorem c99649 (m : Model) : m.v 13 ≤ m.v 93 → False := by
  intro p89
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c89 m n30 p89

theorem c99650 (m : Model) : m.v 11 ≤ m.v 93 → False := by
  intro p91
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c91 m n30 p91

theorem c99651 (m : Model) : m.v 13 ≤ m.v 29 → False := by
  intro p93
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c93 m n30 p93

theorem c99652 (m : Model) : m.v 11 ≤ m.v 29 → False := by
  intro p95
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c95 m n30 p95

theorem c99653 (m : Model) : m.v 11 ≤ m.v 13 → False := by
  intro p97
  have n30 : ¬ m.hi 93 := (fun tmp => c99593 m tmp)
  exact c97 m n30 p97

theorem c99654 (m : Model) : ¬ m.v 94 ≤ m.v 30 → False := by
  intro n100
  have n101 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c99594 m tmp)
  exact neg_total n101 n100

theorem c99655 (m : Model) : ¬ m.v 94 ≤ m.v 14 → False := by
  intro n102
  have n103 : ¬ m.v 14 ≤ m.v 94 := (fun tmp => c99595 m tmp)
  exact neg_total n103 n102

theorem c99656 (m : Model) : ¬ m.v 94 ≤ m.v 11 → False := by
  intro n104
  have n105 : ¬ m.v 11 ≤ m.v 94 := (fun tmp => c99596 m tmp)
  exact neg_total n105 n104

theorem c99657 (m : Model) : ¬ m.v 30 ≤ m.v 14 → False := by
  intro n106
  have n107 : ¬ m.v 14 ≤ m.v 30 := (fun tmp => c99597 m tmp)
  exact neg_total n107 n106

theorem c99658 (m : Model) : ¬ m.v 30 ≤ m.v 11 → False := by
  intro n108
  have n109 : ¬ m.v 11 ≤ m.v 30 := (fun tmp => c99598 m tmp)
  exact neg_total n109 n108

theorem c99659 (m : Model) : ¬ m.v 14 ≤ m.v 11 → False := by
  intro n110
  have n111 : ¬ m.v 11 ≤ m.v 14 := (fun tmp => c99599 m tmp)
  exact neg_total n111 n110

theorem c99660 (m : Model) : ¬ m.v 95 ≤ m.v 10 → False := by
  intro n1580
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p116 p69 n1580

theorem c99661 (m : Model) : ¬ m.v 31 ≤ m.v 10 → False := by
  intro n2320
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p120 p69 n2320

theorem c99662 (m : Model) : m.v 28 ≤ m.v 156 → False := by
  intro p209
  have n71 : ¬ m.hi 156 := (fun tmp => c99606 m tmp)
  exact c214 m n71 p209

theorem c99663 (m : Model) : m.v 20 ≤ m.v 156 → False := by
  intro p211
  have n71 : ¬ m.hi 156 := (fun tmp => c99606 m tmp)
  exact c216 m n71 p211

theorem c99665 (m : Model) : m.v 20 ≤ m.v 28 → False := by
  intro p215
  have n71 : ¬ m.hi 156 := (fun tmp => c99606 m tmp)
  exact c220 m n71 p215

theorem c99666 (m : Model) : m.v 19 ≤ m.v 28 → False := by
  intro p217
  have n71 : ¬ m.hi 156 := (fun tmp => c99606 m tmp)
  exact c222 m n71 p217

theorem c99667 (m : Model) : m.v 19 ≤ m.v 20 → False := by
  intro p219
  have n71 : ¬ m.hi 156 := (fun tmp => c99606 m tmp)
  exact c224 m n71 p219

theorem c99668 (m : Model) : ¬ m.v 157 ≤ m.v 29 → False := by
  intro n221
  have n222 : ¬ m.v 29 ≤ m.v 157 := (fun tmp => c99607 m tmp)
  exact neg_total n222 n221

theorem c99669 (m : Model) : ¬ m.v 157 ≤ m.v 21 → False := by
  intro n223
  have n224 : ¬ m.v 21 ≤ m.v 157 := (fun tmp => c99608 m tmp)
  exact neg_total n224 n223

theorem c99670 (m : Model) : ¬ m.v 157 ≤ m.v 19 → False := by
  intro n225
  have n226 : ¬ m.v 19 ≤ m.v 157 := (fun tmp => c99609 m tmp)
  exact neg_total n226 n225

theorem c99671 (m : Model) : ¬ m.v 29 ≤ m.v 21 → False := by
  intro n227
  have n228 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c99610 m tmp)
  exact neg_total n228 n227

theorem c99672 (m : Model) : ¬ m.v 29 ≤ m.v 19 → False := by
  intro n229
  have n230 : ¬ m.v 19 ≤ m.v 29 := (fun tmp => c99611 m tmp)
  exact neg_total n230 n229

theorem c99673 (m : Model) : ¬ m.v 21 ≤ m.v 19 → False := by
  intro n231
  have n232 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c99612 m tmp)
  exact neg_total n232 n231

theorem c99674 (m : Model) : m.v 11 ≤ m.v 158 → False := by
  intro p1024
  have p234 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99613 m tmp)
  have n109 : ¬ m.v 11 ≤ m.v 30 := (fun tmp => c99598 m tmp)
  exact neg_trans p1024 p234 n109

theorem c99676 (m : Model) : ¬ m.v 158 ≤ m.v 11 → False := by
  intro n1025
  have p234 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99613 m tmp)
  have p108 : m.v 30 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99658 m tmp)
  exact neg_trans p234 p108 n1025

theorem c99677 (m : Model) : ¬ m.v 158 ≤ m.v 14 → False := by
  intro n918
  have p234 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99613 m tmp)
  have p106 : m.v 30 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99657 m tmp)
  exact neg_trans p234 p106 n918

theorem c99678 (m : Model) : m.v 10 ≤ m.v 158 → False := by
  intro p1172
  have p236 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99614 m tmp)
  have n55 : ¬ m.v 10 ≤ m.v 22 := (fun tmp => c99636 m tmp)
  exact neg_trans p1172 p236 n55

theorem c99679 (m : Model) : m.v 10 ≤ m.v 30 → False := by
  intro p2282
  have p240 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99616 m tmp)
  have n55 : ¬ m.v 10 ≤ m.v 22 := (fun tmp => c99636 m tmp)
  exact neg_trans p2282 p240 n55

theorem c99681 (m : Model) : m.v 19 ≤ m.v 94 → False := by
  intro p1036
  have p242 : m.v 30 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99617 m tmp)
  have n101 : ¬ m.v 30 ≤ m.v 94 := (fun tmp => c99594 m tmp)
  exact neg_trans p242 p1036 n101

theorem c99682 (m : Model) : m.v 19 ≤ m.v 86 → False := by
  intro p1184
  have p244 : m.v 22 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99618 m tmp)
  have n47 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c99632 m tmp)
  exact neg_trans p244 p1184 n47

theorem c99683 (m : Model) : m.v 11 = m.v 159 → False := by
  intro p1060
  have n1061 : ¬ m.v 11 ≤ m.v 159 := (fun tmp => c99619 m tmp)
  exact neg_eq_left p1060 n1061

theorem c99684 (m : Model) : m.v 15 = m.v 159 → False := by
  intro p923
  have n919 : ¬ m.v 15 ≤ m.v 159 := (fun tmp => c99620 m tmp)
  exact neg_eq_left p923 n919

theorem c99685 (m : Model) : m.v 12 = m.v 156 → False := by
  intro p912
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact c985 m p912 p920

theorem c99686 (m : Model) : m.v 13 = m.v 157 → False := by
  intro p921
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact c990 m p921 p920

theorem c99687 (m : Model) : m.v 14 = m.v 158 → False := by
  intro p922
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact c995 m p922 p920

theorem c99688 (m : Model) : m.v 10 = m.v 159 → False := by
  intro p1208
  have n1209 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c99623 m tmp)
  exact neg_eq_left p1208 n1209

theorem c99689 (m : Model) : ¬ m.v 159 ≤ m.v 10 → False := by
  intro n1210
  have n1209 : ¬ m.v 10 ≤ m.v 159 := (fun tmp => c99623 m tmp)
  exact neg_total n1209 n1210

theorem c99690 (m : Model) : m.v 10 = m.v 31 → False := by
  intro p2318
  have n2319 : ¬ m.v 10 ≤ m.v 31 := (fun tmp => c99624 m tmp)
  exact neg_eq_left p2318 n2319

theorem c99691 (m : Model) : m.v 19 = m.v 87 → False := by
  intro p1220
  have n1221 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c99626 m tmp)
  exact neg_eq_left p1220 n1221

theorem c99692 (m : Model) : ¬ m.v 87 ≤ m.v 19 → False := by
  intro n1222
  have n1221 : ¬ m.v 19 ≤ m.v 87 := (fun tmp => c99626 m tmp)
  exact neg_total n1221 n1222

theorem c99693 (m : Model) : m.hi 84 → False := by
  intro p3
  have n17 : ¬ m.hi 85 := (fun tmp => c99631 m tmp)
  exact c15 m p3 n17

theorem c99694 (m : Model) : m.v 21 ≤ m.v 85 → False := by
  intro p33
  have n17 : ¬ m.hi 85 := (fun tmp => c99631 m tmp)
  exact c31 m n17 p33

theorem c99695 (m : Model) : m.v 13 ≤ m.v 85 → False := by
  intro p35
  have n17 : ¬ m.hi 85 := (fun tmp => c99631 m tmp)
  exact c33 m n17 p35

theorem c99697 (m : Model) : m.v 13 ≤ m.v 21 → False := by
  intro p39
  have n17 : ¬ m.hi 85 := (fun tmp => c99631 m tmp)
  exact c37 m n17 p39

theorem c99698 (m : Model) : m.v 10 ≤ m.v 21 → False := by
  intro p41
  have n17 : ¬ m.hi 85 := (fun tmp => c99631 m tmp)
  exact c39 m n17 p41

theorem c99699 (m : Model) : m.v 10 ≤ m.v 13 → False := by
  intro p43
  have n17 : ¬ m.hi 85 := (fun tmp => c99631 m tmp)
  exact c41 m n17 p43

theorem c99700 (m : Model) : ¬ m.v 86 ≤ m.v 22 → False := by
  intro n46
  have n47 : ¬ m.v 22 ≤ m.v 86 := (fun tmp => c99632 m tmp)
  exact neg_total n47 n46

theorem c99701 (m : Model) : ¬ m.v 86 ≤ m.v 14 → False := by
  intro n48
  have n49 : ¬ m.v 14 ≤ m.v 86 := (fun tmp => c99633 m tmp)
  exact neg_total n49 n48

theorem c99703 (m : Model) : ¬ m.v 22 ≤ m.v 14 → False := by
  intro n52
  have n53 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c99635 m tmp)
  exact neg_total n53 n52

theorem c99704 (m : Model) : ¬ m.v 22 ≤ m.v 10 → False := by
  intro n54
  have n55 : ¬ m.v 10 ≤ m.v 22 := (fun tmp => c99636 m tmp)
  exact neg_total n55 n54

theorem c99705 (m : Model) : ¬ m.v 14 ≤ m.v 10 → False := by
  intro n56
  have n57 : ¬ m.v 10 ≤ m.v 14 := (fun tmp => c99637 m tmp)
  exact neg_total n57 n56

theorem c99707 (m : Model) : m.v 11 = m.v 87 → False := by
  intro p1590
  have n1591 : ¬ m.v 11 ≤ m.v 87 := (fun tmp => c99640 m tmp)
  exact neg_eq_left p1590 n1591

theorem c99708 (m : Model) : ¬ m.v 23 ≤ m.v 11 → False := by
  intro n2332
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p65 p124 n2332

theorem c99709 (m : Model) : m.v 11 = m.v 23 → False := by
  intro p2330
  have n2331 : ¬ m.v 11 ≤ m.v 23 := (fun tmp => c99643 m tmp)
  exact neg_eq_left p2330 n2331

theorem c99710 (m : Model) : m.v 10 = m.v 95 → False := by
  intro p1578
  have n1579 : ¬ m.v 10 ≤ m.v 95 := (fun tmp => c99645 m tmp)
  exact neg_eq_left p1578 n1579

theorem c99711 (m : Model) : m.v 28 ≤ m.v 92 → False := by
  intro p73
  have n16 : ¬ m.hi 92 := (fun tmp => c99647 m tmp)
  exact c72 m n16 p73

theorem c99712 (m : Model) : m.v 12 ≤ m.v 92 → False := by
  intro p75
  have n16 : ¬ m.hi 92 := (fun tmp => c99647 m tmp)
  exact c74 m n16 p75

theorem c99714 (m : Model) : m.v 12 ≤ m.v 28 → False := by
  intro p79
  have n16 : ¬ m.hi 92 := (fun tmp => c99647 m tmp)
  exact c78 m n16 p79

theorem c99715 (m : Model) : m.v 11 ≤ m.v 28 → False := by
  intro p81
  have n16 : ¬ m.hi 92 := (fun tmp => c99647 m tmp)
  exact c80 m n16 p81

theorem c99716 (m : Model) : m.v 11 ≤ m.v 12 → False := by
  intro p83
  have n16 : ¬ m.hi 92 := (fun tmp => c99647 m tmp)
  exact c82 m n16 p83

theorem c99717 (m : Model) : ¬ m.v 93 ≤ m.v 29 → False := by
  intro n86
  have n87 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c99648 m tmp)
  exact neg_total n87 n86

theorem c99718 (m : Model) : ¬ m.v 93 ≤ m.v 13 → False := by
  intro n88
  have n89 : ¬ m.v 13 ≤ m.v 93 := (fun tmp => c99649 m tmp)
  exact neg_total n89 n88

theorem c99719 (m : Model) : ¬ m.v 93 ≤ m.v 11 → False := by
  intro n90
  have n91 : ¬ m.v 11 ≤ m.v 93 := (fun tmp => c99650 m tmp)
  exact neg_total n91 n90

theorem c99720 (m : Model) : ¬ m.v 29 ≤ m.v 13 → False := by
  intro n92
  have n93 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c99651 m tmp)
  exact neg_total n93 n92

theorem c99721 (m : Model) : ¬ m.v 29 ≤ m.v 11 → False := by
  intro n94
  have n95 : ¬ m.v 11 ≤ m.v 29 := (fun tmp => c99652 m tmp)
  exact neg_total n95 n94

theorem c99722 (m : Model) : ¬ m.v 13 ≤ m.v 11 → False := by
  intro n96
  have n97 : ¬ m.v 11 ≤ m.v 13 := (fun tmp => c99653 m tmp)
  exact neg_total n97 n96

theorem c99723 (m : Model) : ¬ m.v 94 ≤ m.v 22 → False := by
  intro n930
  have p100 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99654 m tmp)
  have p240 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99616 m tmp)
  exact neg_trans p100 p240 n930

theorem c99725 (m : Model) : m.v 10 ≤ m.v 94 → False := by
  intro p1542
  have p102 : m.v 94 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99655 m tmp)
  have n57 : ¬ m.v 10 ≤ m.v 14 := (fun tmp => c99637 m tmp)
  exact neg_trans p1542 p102 n57

theorem c99726 (m : Model) : ¬ m.v 94 ≤ m.v 10 → False := by
  intro n1543
  have p102 : m.v 94 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99655 m tmp)
  have p56 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99705 m tmp)
  exact neg_trans p102 p56 n1543

theorem c99727 (m : Model) : ¬ m.v 30 ≤ m.v 10 → False := by
  intro n2283
  have p106 : m.v 30 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99657 m tmp)
  have p56 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99705 m tmp)
  exact neg_trans p106 p56 n2283

theorem c99728 (m : Model) : m.v 11 ≤ m.v 22 → False := by
  intro p2294
  have p110 : m.v 14 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99659 m tmp)
  have n53 : ¬ m.v 14 ≤ m.v 22 := (fun tmp => c99635 m tmp)
  exact neg_trans p110 p2294 n53

theorem c99729 (m : Model) : m.v 11 ≤ m.v 86 → False := by
  intro p1554
  have p110 : m.v 14 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99659 m tmp)
  have n49 : ¬ m.v 14 ≤ m.v 86 := (fun tmp => c99633 m tmp)
  exact neg_trans p110 p1554 n49

theorem c99732 (m : Model) : ¬ m.v 156 ≤ m.v 28 → False := by
  intro n208
  have n209 : ¬ m.v 28 ≤ m.v 156 := (fun tmp => c99662 m tmp)
  exact neg_total n209 n208

theorem c99733 (m : Model) : ¬ m.v 156 ≤ m.v 20 → False := by
  intro n210
  have n211 : ¬ m.v 20 ≤ m.v 156 := (fun tmp => c99663 m tmp)
  exact neg_total n211 n210

theorem c99735 (m : Model) : ¬ m.v 28 ≤ m.v 20 → False := by
  intro n214
  have n215 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c99665 m tmp)
  exact neg_total n215 n214

theorem c99736 (m : Model) : ¬ m.v 28 ≤ m.v 19 → False := by
  intro n216
  have n217 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c99666 m tmp)
  exact neg_total n217 n216

theorem c99737 (m : Model) : ¬ m.v 20 ≤ m.v 19 → False := by
  intro n218
  have n219 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c99667 m tmp)
  exact neg_total n219 n218

theorem c99738 (m : Model) : m.v 11 ≤ m.v 157 → False := by
  intro p987
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  have n95 : ¬ m.v 11 ≤ m.v 29 := (fun tmp => c99652 m tmp)
  exact neg_trans p987 p221 n95

theorem c99739 (m : Model) : m.v 13 ≤ m.v 157 → False := by
  intro p915
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  have n93 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c99651 m tmp)
  exact neg_trans p915 p221 n93

theorem c99740 (m : Model) : m.v 10 ≤ m.v 157 → False := by
  intro p1135
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  have n41 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c99698 m tmp)
  exact neg_trans p1135 p223 n41

theorem c99741 (m : Model) : m.v 10 ≤ m.v 29 → False := by
  intro p2245
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  have n41 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c99698 m tmp)
  exact neg_trans p2245 p227 n41

theorem c99742 (m : Model) : m.v 21 ≤ m.v 93 → False := by
  intro p927
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  have n87 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c99648 m tmp)
  exact neg_trans p227 p927 n87

theorem c99743 (m : Model) : ¬ m.v 93 ≤ m.v 21 → False := by
  intro n928
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p227 n928

theorem c99744 (m : Model) : m.v 19 ≤ m.v 93 → False := by
  intro p999
  have p229 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99672 m tmp)
  have n87 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c99648 m tmp)
  exact neg_trans p229 p999 n87

theorem c99746 (m : Model) : m.v 19 ≤ m.v 85 → False := by
  intro p1147
  have p231 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99673 m tmp)
  have n33 : ¬ m.v 21 ≤ m.v 85 := (fun tmp => c99694 m tmp)
  exact neg_trans p231 p1147 n33

theorem c99747 (m : Model) : m.v 11 = m.v 158 → False := by
  intro p1023
  have n1024 : ¬ m.v 11 ≤ m.v 158 := (fun tmp => c99674 m tmp)
  exact neg_eq_left p1023 n1024

theorem c99748 (m : Model) : m.v 10 = m.v 158 → False := by
  intro p1171
  have n1172 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => c99678 m tmp)
  exact neg_eq_left p1171 n1172

theorem c99749 (m : Model) : ¬ m.v 158 ≤ m.v 10 → False := by
  intro n1173
  have n1172 : ¬ m.v 10 ≤ m.v 158 := (fun tmp => c99678 m tmp)
  exact neg_total n1172 n1173

theorem c99750 (m : Model) : m.v 10 = m.v 30 → False := by
  intro p2281
  have n2282 : ¬ m.v 10 ≤ m.v 30 := (fun tmp => c99679 m tmp)
  exact neg_eq_left p2281 n2282

theorem c99751 (m : Model) : m.v 19 = m.v 94 → False := by
  intro p1035
  have n1036 : ¬ m.v 19 ≤ m.v 94 := (fun tmp => c99681 m tmp)
  exact neg_eq_left p1035 n1036

theorem c99752 (m : Model) : m.v 19 = m.v 86 → False := by
  intro p1183
  have n1184 : ¬ m.v 19 ≤ m.v 86 := (fun tmp => c99682 m tmp)
  exact neg_eq_left p1183 n1184

theorem c99754 (m : Model) : m.hi 83 → False := by
  intro p2
  have n3 : ¬ m.hi 84 := (fun tmp => c99693 m tmp)
  exact c1 m p2 n3

theorem c99755 (m : Model) : m.v 20 ≤ m.v 84 → False := by
  intro p19
  have n3 : ¬ m.hi 84 := (fun tmp => c99693 m tmp)
  exact c17 m n3 p19

theorem c99756 (m : Model) : m.v 12 ≤ m.v 84 → False := by
  intro p21
  have n3 : ¬ m.hi 84 := (fun tmp => c99693 m tmp)
  exact c19 m n3 p21

theorem c99758 (m : Model) : m.v 12 ≤ m.v 20 → False := by
  intro p25
  have n3 : ¬ m.hi 84 := (fun tmp => c99693 m tmp)
  exact c23 m n3 p25

theorem c99759 (m : Model) : m.v 10 ≤ m.v 20 → False := by
  intro p27
  have n3 : ¬ m.hi 84 := (fun tmp => c99693 m tmp)
  exact c25 m n3 p27

theorem c99761 (m : Model) : ¬ m.v 85 ≤ m.v 21 → False := by
  intro n32
  have n33 : ¬ m.v 21 ≤ m.v 85 := (fun tmp => c99694 m tmp)
  exact neg_total n33 n32

theorem c99762 (m : Model) : ¬ m.v 85 ≤ m.v 13 → False := by
  intro n34
  have n35 : ¬ m.v 13 ≤ m.v 85 := (fun tmp => c99695 m tmp)
  exact neg_total n35 n34

theorem c99764 (m : Model) : ¬ m.v 21 ≤ m.v 13 → False := by
  intro n38
  have n39 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c99697 m tmp)
  exact neg_total n39 n38

theorem c99765 (m : Model) : ¬ m.v 21 ≤ m.v 10 → False := by
  intro n40
  have n41 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c99698 m tmp)
  exact neg_total n41 n40

theorem c99766 (m : Model) : m.v 10 ≤ m.v 93 → False := by
  intro p1505
  have n41 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c99698 m tmp)
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p1505 p928 n41

theorem c99767 (m : Model) : ¬ m.v 13 ≤ m.v 10 → False := by
  intro n42
  have n43 : ¬ m.v 10 ≤ m.v 13 := (fun tmp => c99699 m tmp)
  exact neg_total n43 n42

theorem c99768 (m : Model) : ¬ m.v 92 ≤ m.v 28 → False := by
  intro n72
  have n73 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c99711 m tmp)
  exact neg_total n73 n72

theorem c99769 (m : Model) : ¬ m.v 92 ≤ m.v 12 → False := by
  intro n74
  have n75 : ¬ m.v 12 ≤ m.v 92 := (fun tmp => c99712 m tmp)
  exact neg_total n75 n74

theorem c99771 (m : Model) : ¬ m.v 28 ≤ m.v 12 → False := by
  intro n78
  have n79 : ¬ m.v 12 ≤ m.v 28 := (fun tmp => c99714 m tmp)
  exact neg_total n79 n78

theorem c99773 (m : Model) : ¬ m.v 12 ≤ m.v 11 → False := by
  intro n82
  have n83 : ¬ m.v 11 ≤ m.v 12 := (fun tmp => c99716 m tmp)
  exact neg_total n83 n82

theorem c99774 (m : Model) : ¬ m.v 93 ≤ m.v 10 → False := by
  intro n1506
  have p88 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99718 m tmp)
  have p42 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99767 m tmp)
  exact neg_trans p88 p42 n1506

theorem c99775 (m : Model) : ¬ m.v 29 ≤ m.v 10 → False := by
  intro n2246
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  have p42 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99767 m tmp)
  exact neg_trans p92 p42 n2246

theorem c99776 (m : Model) : ¬ m.v 157 ≤ m.v 13 → False := by
  intro n916
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p92 n916

theorem c99777 (m : Model) : ¬ m.v 157 ≤ m.v 11 → False := by
  intro n988
  have p94 : m.v 29 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99721 m tmp)
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p94 n988

theorem c99778 (m : Model) : m.v 11 ≤ m.v 21 → False := by
  intro p2257
  have p96 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99722 m tmp)
  have n39 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c99697 m tmp)
  exact neg_trans p96 p2257 n39

theorem c99779 (m : Model) : m.v 11 ≤ m.v 85 → False := by
  intro p1517
  have p96 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99722 m tmp)
  have n35 : ¬ m.v 13 ≤ m.v 85 := (fun tmp => c99695 m tmp)
  exact neg_trans p96 p1517 n35

theorem c99781 (m : Model) : m.v 10 = m.v 94 → False := by
  intro p1541
  have n1542 : ¬ m.v 10 ≤ m.v 94 := (fun tmp => c99725 m tmp)
  exact neg_eq_left p1541 n1542

theorem c99782 (m : Model) : m.v 11 = m.v 22 → False := by
  intro p2293
  have n2294 : ¬ m.v 11 ≤ m.v 22 := (fun tmp => c99728 m tmp)
  exact neg_eq_left p2293 n2294

theorem c99783 (m : Model) : m.v 11 = m.v 86 → False := by
  intro p1553
  have n1554 : ¬ m.v 11 ≤ m.v 86 := (fun tmp => c99729 m tmp)
  exact neg_eq_left p1553 n1554

theorem c99784 (m : Model) : m.v 11 ≤ m.v 156 → False := by
  intro p950
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  have n81 : ¬ m.v 11 ≤ m.v 28 := (fun tmp => c99715 m tmp)
  exact neg_trans p950 p208 n81

theorem c99786 (m : Model) : m.v 10 ≤ m.v 156 → False := by
  intro p1098
  have p210 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99733 m tmp)
  have n27 : ¬ m.v 10 ≤ m.v 20 := (fun tmp => c99759 m tmp)
  exact neg_trans p1098 p210 n27

theorem c99787 (m : Model) : m.v 10 ≤ m.v 28 → False := by
  intro p2208
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  have n27 : ¬ m.v 10 ≤ m.v 20 := (fun tmp => c99759 m tmp)
  exact neg_trans p2208 p214 n27

theorem c99788 (m : Model) : m.v 20 ≤ m.v 92 → False := by
  intro p925
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  have n73 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c99711 m tmp)
  exact neg_trans p214 p925 n73

theorem c99789 (m : Model) : ¬ m.v 92 ≤ m.v 20 → False := by
  intro n926
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p214 n926

theorem c99790 (m : Model) : m.v 19 ≤ m.v 92 → False := by
  intro p962
  have p216 : m.v 28 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99736 m tmp)
  have n73 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c99711 m tmp)
  exact neg_trans p216 p962 n73

theorem c99792 (m : Model) : m.v 19 ≤ m.v 84 → False := by
  intro p1110
  have p218 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99737 m tmp)
  have n19 : ¬ m.v 20 ≤ m.v 84 := (fun tmp => c99755 m tmp)
  exact neg_trans p218 p1110 n19

theorem c99793 (m : Model) : m.v 11 = m.v 157 → False := by
  intro p986
  have n987 : ¬ m.v 11 ≤ m.v 157 := (fun tmp => c99738 m tmp)
  exact neg_eq_left p986 n987

theorem c99794 (m : Model) : m.v 10 = m.v 157 → False := by
  intro p1134
  have n1135 : ¬ m.v 10 ≤ m.v 157 := (fun tmp => c99740 m tmp)
  exact neg_eq_left p1134 n1135

theorem c99795 (m : Model) : ¬ m.v 157 ≤ m.v 10 → False := by
  intro n1136
  have n1135 : ¬ m.v 10 ≤ m.v 157 := (fun tmp => c99740 m tmp)
  exact neg_total n1135 n1136

theorem c99796 (m : Model) : m.v 10 = m.v 29 → False := by
  intro p2244
  have n2245 : ¬ m.v 10 ≤ m.v 29 := (fun tmp => c99741 m tmp)
  exact neg_eq_left p2244 n2245

theorem c99797 (m : Model) : m.v 19 = m.v 93 → False := by
  intro p998
  have n999 : ¬ m.v 19 ≤ m.v 93 := (fun tmp => c99744 m tmp)
  exact neg_eq_left p998 n999

theorem c99798 (m : Model) : m.v 19 = m.v 85 → False := by
  intro p1146
  have n1147 : ¬ m.v 19 ≤ m.v 85 := (fun tmp => c99746 m tmp)
  exact neg_eq_left p1146 n1147

theorem c99799 (m : Model) : ¬ m.v 85 ≤ m.v 19 → False := by
  intro n1148
  have n1147 : ¬ m.v 19 ≤ m.v 85 := (fun tmp => c99746 m tmp)
  exact neg_total n1147 n1148

theorem c99800 (m : Model) : m.v 19 ≤ m.v 83 → False := by
  intro p5
  have n2 : ¬ m.hi 83 := (fun tmp => c99754 m tmp)
  exact c3 m n2 p5

theorem c99806 (m : Model) : ¬ m.v 84 ≤ m.v 20 → False := by
  intro n18
  have n19 : ¬ m.v 20 ≤ m.v 84 := (fun tmp => c99755 m tmp)
  exact neg_total n19 n18

theorem c99807 (m : Model) : ¬ m.v 84 ≤ m.v 12 → False := by
  intro n20
  have n21 : ¬ m.v 12 ≤ m.v 84 := (fun tmp => c99756 m tmp)
  exact neg_total n21 n20

theorem c99809 (m : Model) : ¬ m.v 20 ≤ m.v 12 → False := by
  intro n24
  have n25 : ¬ m.v 12 ≤ m.v 20 := (fun tmp => c99758 m tmp)
  exact neg_total n25 n24

theorem c99811 (m : Model) : m.v 10 ≤ m.v 92 → False := by
  intro p1468
  have n27 : ¬ m.v 10 ≤ m.v 20 := (fun tmp => c99759 m tmp)
  have p926 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99789 m tmp)
  exact neg_trans p1468 p926 n27

theorem c99813 (m : Model) : ¬ m.v 21 ≤ m.v 11 → False := by
  intro n2258
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  have p96 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99722 m tmp)
  exact neg_trans p38 p96 n2258

theorem c99814 (m : Model) : m.v 10 = m.v 93 → False := by
  intro p1504
  have n1505 : ¬ m.v 10 ≤ m.v 93 := (fun tmp => c99766 m tmp)
  exact neg_eq_left p1504 n1505

theorem c99817 (m : Model) : ¬ m.v 156 ≤ m.v 12 → False := by
  intro n914
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p78 n914

theorem c99819 (m : Model) : m.v 11 ≤ m.v 20 → False := by
  intro p2220
  have p82 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99773 m tmp)
  have n25 : ¬ m.v 12 ≤ m.v 20 := (fun tmp => c99758 m tmp)
  exact neg_trans p82 p2220 n25

theorem c99820 (m : Model) : m.v 11 ≤ m.v 84 → False := by
  intro p1480
  have p82 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99773 m tmp)
  have n21 : ¬ m.v 12 ≤ m.v 84 := (fun tmp => c99756 m tmp)
  exact neg_trans p82 p1480 n21

theorem c99822 (m : Model) : ¬ m.v 84 ≤ m.v 11 → False := by
  intro n1481
  have p82 : m.v 12 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99773 m tmp)
  have p20 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99807 m tmp)
  exact neg_trans p20 p82 n1481

theorem c99823 (m : Model) : m.v 11 = m.v 21 → False := by
  intro p2256
  have n2257 : ¬ m.v 11 ≤ m.v 21 := (fun tmp => c99778 m tmp)
  exact neg_eq_left p2256 n2257

theorem c99824 (m : Model) : m.v 11 = m.v 85 → False := by
  intro p1516
  have n1517 : ¬ m.v 11 ≤ m.v 85 := (fun tmp => c99779 m tmp)
  exact neg_eq_left p1516 n1517

theorem c99825 (m : Model) : m.v 11 = m.v 156 → False := by
  intro p949
  have n950 : ¬ m.v 11 ≤ m.v 156 := (fun tmp => c99784 m tmp)
  exact neg_eq_left p949 n950

theorem c99826 (m : Model) : m.v 10 = m.v 156 → False := by
  intro p1097
  have n1098 : ¬ m.v 10 ≤ m.v 156 := (fun tmp => c99786 m tmp)
  exact neg_eq_left p1097 n1098

theorem c99828 (m : Model) : m.v 10 = m.v 28 → False := by
  intro p2207
  have n2208 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c99787 m tmp)
  exact neg_eq_left p2207 n2208

theorem c99829 (m : Model) : m.v 19 = m.v 92 → False := by
  intro p961
  have n962 : ¬ m.v 19 ≤ m.v 92 := (fun tmp => c99790 m tmp)
  exact neg_eq_left p961 n962

theorem c99830 (m : Model) : m.v 19 = m.v 84 → False := by
  intro p1109
  have n1110 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c99792 m tmp)
  exact neg_eq_left p1109 n1110

theorem c99831 (m : Model) : ¬ m.v 84 ≤ m.v 19 → False := by
  intro n1111
  have n1110 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c99792 m tmp)
  exact neg_total n1110 n1111

theorem c99832 (m : Model) : ¬ m.v 83 ≤ m.v 19 → False := by
  intro n4
  have n5 : ¬ m.v 19 ≤ m.v 83 := (fun tmp => c99800 m tmp)
  exact neg_total n5 n4

theorem c99838 (m : Model) : m.v 10 = m.v 92 → False := by
  intro p1467
  have n1468 : ¬ m.v 10 ≤ m.v 92 := (fun tmp => c99811 m tmp)
  exact neg_eq_left p1467 n1468

theorem c99839 (m : Model) : m.v 11 = m.v 20 → False := by
  intro p2219
  have n2220 : ¬ m.v 11 ≤ m.v 20 := (fun tmp => c99819 m tmp)
  exact neg_eq_left p2219 n2220

theorem c99840 (m : Model) : m.v 11 = m.v 84 → False := by
  intro p1479
  have n1480 : ¬ m.v 11 ≤ m.v 84 := (fun tmp => c99820 m tmp)
  exact neg_eq_left p1479 n1480

theorem c99842 (m : Model) : ¬ m.v 302 ≤ m.v 183 → m.v 302 ≤ m.v 303 → m.v 111 ≤ m.v 183 → m.v 175 ≤ m.v 183 → ¬ m.v 166 = m.v 175 → ¬ m.v 102 = m.v 111 → m.v 167 ≤ m.v 183 → ¬ m.v 165 = m.v 183 → ¬ m.v 165 = m.v 375 → m.v 103 ≤ m.v 183 → ¬ m.v 101 = m.v 375 → ¬ m.v 174 = m.v 303 → ¬ m.v 110 = m.v 303 → ¬ m.v 101 = m.v 311 → ¬ m.v 165 = m.v 311 → ¬ m.v 166 = m.v 303 → ¬ m.v 101 = m.v 119 → ¬ m.v 102 = m.v 303 → ¬ m.v 102 = m.v 375 → ¬ m.v 166 = m.v 375 → ¬ m.v 110 = m.v 311 → m.v 119 ≤ m.v 183 → ¬ m.v 103 = m.v 375 → ¬ m.v 174 = m.v 311 → ¬ m.v 167 = m.v 375 → ¬ m.v 175 = m.v 311 → ¬ m.v 111 = m.v 311 → ¬ m.v 183 = m.v 302 → False := by
  intro n3239 p911 p2485 p846 n3487 n3486 p833 n3475 n3254 p2411 n2884 n3266 n2896 n2921 n3291 n3303 n3474 n2933 n2847 n3217 n2859 p586 n2810 n3229 n3180 n3192 n2822 n3242
  have n2869 : ¬ m.v 302 ≤ m.v 119 := (fun tmp => neg_trans tmp p586 n3239)
  have n3313 : ¬ m.v 302 ≤ m.v 167 := (fun tmp => neg_trans tmp p833 n3239)
  have n3276 : ¬ m.v 302 ≤ m.v 175 := (fun tmp => neg_trans tmp p846 n3239)
  have n2906 : ¬ m.v 302 ≤ m.v 111 := (fun tmp => neg_trans tmp p2485 n3239)
  have n3202 : ¬ m.v 303 ≤ m.v 183 := (fun tmp => neg_trans p911 tmp n3239)
  have n2943 : ¬ m.v 302 ≤ m.v 103 := (fun tmp => neg_trans tmp p2411 n3239)
  have n2872 : ¬ m.v 119 = m.v 302 := (fun tmp => neg_eq_right tmp n2869)
  have n2832 : ¬ m.v 303 ≤ m.v 119 := (fun tmp => neg_trans p911 tmp n2869)
  have n3316 : ¬ m.v 167 = m.v 302 := (fun tmp => neg_eq_right tmp n3313)
  have n3279 : ¬ m.v 175 = m.v 302 := (fun tmp => neg_eq_right tmp n3276)
  have n2909 : ¬ m.v 111 = m.v 302 := (fun tmp => neg_eq_right tmp n2906)
  have n3205 : ¬ m.v 183 = m.v 303 := (fun tmp => neg_eq_right tmp n3202)
  have n2946 : ¬ m.v 103 = m.v 302 := (fun tmp => neg_eq_right tmp n2943)
  have n2835 : ¬ m.v 119 = m.v 303 := (fun tmp => neg_eq_right tmp n2832)
  have p3499 : m.v 103 = m.v 110 := Classical.byContradiction (fun tmp => c7330 m n2810 n2822 n2835 n2847 n2859 n2872 n2884 n2896 n2909 n2921 n2933 n2946 n3474 n3486 tmp)
  have p3500 : m.v 167 = m.v 174 := Classical.byContradiction (fun tmp => c7335 m n3180 n3192 n3205 n3217 n3229 n3242 n3254 n3266 n3279 n3291 n3303 n3316 n3475 n3487 tmp)
  exact c7278 m p3499 p3500

theorem c99843 (m : Model) : m.hi 677 → m.v 87 = m.v 101 → False := by
  intro p259 p3240
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  have p251 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99579 m tmp)
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  have p229 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99672 m tmp)
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  have n3242 : ¬ m.v 183 = m.v 302 := (fun tmp => c6649 m p3240 tmp)
  have n3241 : ¬ m.v 159 = m.v 229 := (fun tmp => c6648 m p3240 tmp)
  have p3235 : m.v 101 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p3240 tmp)
  have p343 : m.hi 741 := Classical.byContradiction (fun tmp => c555 m p259 tmp)
  have p273 : m.hi 678 := Classical.byContradiction (fun tmp => c556 m p259 tmp)
  have n531 : ¬ m.v 101 ≤ m.v 85 := (fun tmp => c563 m p259 tmp)
  have n533 : ¬ m.v 101 ≤ m.v 84 := (fun tmp => c565 m p259 tmp)
  have n535 : ¬ m.v 85 ≤ m.v 84 := (fun tmp => c567 m p259 tmp)
  have p597 : m.hi 1253 := Classical.byContradiction (fun tmp => c639 m p343 tmp)
  have p356 : m.hi 742 := Classical.byContradiction (fun tmp => c640 m p343 tmp)
  have n604 : ¬ m.v 101 ≤ m.v 93 := (fun tmp => c647 m p343 tmp)
  have p301 : m.hi 686 := Classical.byContradiction (fun tmp => c570 m p273 tmp)
  have p287 : m.hi 679 := Classical.byContradiction (fun tmp => c571 m p273 tmp)
  have n539 : ¬ m.v 166 ≤ m.v 86 := (fun tmp => c574 m p273 tmp)
  have n543 : ¬ m.v 102 ≤ m.v 86 := (fun tmp => c578 m p273 tmp)
  have n547 : ¬ m.v 86 ≤ m.v 84 := (fun tmp => c582 m p273 tmp)
  have p532 : m.v 85 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_total tmp n531)
  have p534 : m.v 84 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_total tmp n533)
  have p536 : m.v 84 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total tmp n535)
  have p610 : m.hi 1254 := Classical.byContradiction (fun tmp => c781 m p597 tmp)
  have n727 : ¬ m.v 229 ≤ m.v 165 := (fun tmp => c782 m p597 tmp)
  have n729 : ¬ m.v 229 ≤ m.v 157 := (fun tmp => c784 m p597 tmp)
  have n733 : ¬ m.v 165 ≤ m.v 157 := (fun tmp => c788 m p597 tmp)
  have n737 : ¬ m.v 157 ≤ m.v 156 := (fun tmp => c792 m p597 tmp)
  have p382 : m.hi 750 := Classical.byContradiction (fun tmp => c654 m p356 tmp)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c655 m p356 tmp)
  have p605 : m.v 93 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_total tmp n604)
  have p315 : m.hi 687 := Classical.byContradiction (fun tmp => c599 m p301 tmp)
  have n565 : ¬ m.v 174 ≤ m.v 85 := (fun tmp => c604 m p301 tmp)
  have n567 : ¬ m.v 110 ≤ m.v 86 := (fun tmp => c606 m p301 tmp)
  have n571 : ¬ m.v 86 ≤ m.v 85 := (fun tmp => c610 m p301 tmp)
  have n551 : ¬ m.v 167 ≤ m.v 87 := (fun tmp => c588 m p287 tmp)
  have n555 : ¬ m.v 103 ≤ m.v 87 := (fun tmp => c592 m p287 tmp)
  have p540 : m.v 86 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total tmp n539)
  have p544 : m.v 86 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total tmp n543)
  have p548 : m.v 84 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total tmp n547)
  have p584 : m.v 85 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p532 p3235 tmp)
  have p560 : m.v 84 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p534 p3235 tmp)
  have n2803 : ¬ m.v 174 ≤ m.v 84 := (fun tmp => neg_trans tmp p536 n565)
  have p636 : m.hi 1262 := Classical.byContradiction (fun tmp => c794 m p610 tmp)
  have p623 : m.hi 1255 := Classical.byContradiction (fun tmp => c795 m p610 tmp)
  have p728 : m.v 165 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n727)
  have p730 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n729)
  have p734 : m.v 157 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total tmp n733)
  have n1643 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => neg_trans p221 tmp n737)
  have n1865 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => neg_trans p223 tmp n737)
  have p424 : m.hi 814 := Classical.byContradiction (fun tmp => c683 m p382 tmp)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c684 m p382 tmp)
  have n643 : ¬ m.v 110 ≤ m.v 94 := (fun tmp => c691 m p382 tmp)
  have n2782 : ¬ m.v 239 ≤ m.v 110 := (fun tmp => c99348 m p382 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c680 m p369 tmp)
  have p3124 : m.v 93 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p605 p3235 tmp)
  have p329 : m.hi 695 := Classical.byContradiction (fun tmp => c613 m p315 tmp)
  have n575 : ¬ m.v 175 ≤ m.v 87 := (fun tmp => c616 m p315 tmp)
  have n579 : ¬ m.v 111 ≤ m.v 87 := (fun tmp => c620 m p315 tmp)
  have p568 : m.v 86 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n567)
  have p572 : m.v 85 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total tmp n571)
  have p552 : m.v 87 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n551)
  have p556 : m.v 87 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n555)
  have p2814 : m.v 85 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_trans p572 p540 tmp)
  have p3184 : m.v 85 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p572 p544 tmp)
  have p3172 : m.v 84 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p548 p568 tmp)
  have p3221 : m.v 85 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p584 p556 tmp)
  have n3210 : ¬ m.v 111 ≤ m.v 84 := (fun tmp => neg_trans tmp p560 n579)
  have n2840 : ¬ m.v 175 ≤ m.v 84 := (fun tmp => neg_trans tmp p560 n575)
  have p2802 : m.v 84 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n2803)
  have p675 : m.hi 1326 := Classical.byContradiction (fun tmp => c821 m p636 tmp)
  have p649 : m.hi 1263 := Classical.byContradiction (fun tmp => c822 m p636 tmp)
  have n763 : ¬ m.v 238 ≤ m.v 174 := (fun tmp => c823 m p636 tmp)
  have n769 : ¬ m.v 174 ≤ m.v 158 := (fun tmp => c829 m p636 tmp)
  have n751 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c809 m p623 tmp)
  have n757 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c815 m p623 tmp)
  have n759 : ¬ m.v 167 ≤ m.v 156 := (fun tmp => c817 m p623 tmp)
  have n761 : ¬ m.v 159 ≤ m.v 156 := (fun tmp => c819 m p623 tmp)
  have n1649 : ¬ m.v 29 = m.v 156 := (fun tmp => neg_eq_left tmp n1643)
  have n1871 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n1865)
  have p437 : m.hi 815 := Classical.byContradiction (fun tmp => c727 m p424 tmp)
  have p410 : m.hi 759 := Classical.byContradiction (fun tmp => c699 m p396 tmp)
  have n656 : ¬ m.v 111 ≤ m.v 95 := (fun tmp => c706 m p396 tmp)
  have p644 : m.v 94 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total tmp n643)
  have p2781 : m.v 110 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total tmp n2782)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p3369 : m.v 93 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p3124 p556 tmp)
  have n585 : ¬ m.v 183 ≤ m.v 119 := (fun tmp => c627 m p329 tmp)
  have n589 : ¬ m.v 183 ≤ m.v 86 := (fun tmp => c631 m p329 tmp)
  have n591 : ¬ m.v 119 ≤ m.v 87 := (fun tmp => c633 m p329 tmp)
  have n593 : ¬ m.v 119 ≤ m.v 86 := (fun tmp => c635 m p329 tmp)
  have n595 : ¬ m.v 87 ≤ m.v 86 := (fun tmp => c637 m p329 tmp)
  have p580 : m.v 87 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n579)
  have n3284 : ¬ m.v 119 ≤ m.v 85 := (fun tmp => neg_trans tmp p572 n593)
  have n2914 : ¬ m.v 183 ≤ m.v 85 := (fun tmp => neg_trans tmp p572 n589)
  have p2851 : m.v 85 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p584 p552 tmp)
  have n2889 : ¬ m.v 167 ≤ m.v 86 := (fun tmp => neg_trans p552 tmp n595)
  have n3259 : ¬ m.v 103 ≤ m.v 86 := (fun tmp => neg_trans p556 tmp n595)
  have n2822 : ¬ m.v 111 = m.v 311 := (fun tmp => c5615 m tmp p2814)
  have n3192 : ¬ m.v 175 = m.v 311 := (fun tmp => c6515 m tmp p3184)
  have n3180 : ¬ m.v 167 = m.v 375 := (fun tmp => c6489 m tmp p3172)
  have n3228 : ¬ m.v 157 = m.v 231 := (fun tmp => c6600 m tmp p3221)
  have n3229 : ¬ m.v 174 = m.v 311 := (fun tmp => c6605 m tmp p3221)
  have p3209 : m.v 84 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n3210)
  have p2839 : m.v 84 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n2840)
  have n2810 : ¬ m.v 103 = m.v 375 := (fun tmp => c5589 m tmp p2802)
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c862 m p675 tmp)
  have p688 : m.hi 1327 := Classical.byContradiction (fun tmp => c863 m p675 tmp)
  have n800 : ¬ m.v 302 ≤ m.v 174 := (fun tmp => c864 m p675 tmp)
  have n806 : ¬ m.v 174 ≤ m.v 166 := (fun tmp => c870 m p675 tmp)
  have n775 : ¬ m.v 239 ≤ m.v 175 := (fun tmp => c837 m p649 tmp)
  have n781 : ¬ m.v 175 ≤ m.v 159 := (fun tmp => c843 m p649 tmp)
  have n785 : ¬ m.v 159 ≤ m.v 157 := (fun tmp => c847 m p649 tmp)
  have p764 : m.v 174 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n763)
  have p770 : m.v 158 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n769)
  have p752 : m.v 167 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n751)
  have p758 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n757)
  have p760 : m.v 156 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n759)
  have p762 : m.v 156 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n761)
  have p450 : m.hi 823 := Classical.byContradiction (fun tmp => c741 m p437 tmp)
  have n695 : ¬ m.v 111 ≤ m.v 103 := (fun tmp => c748 m p437 tmp)
  have n665 : ¬ m.v 247 ≤ m.v 95 := (fun tmp => c716 m p410 tmp)
  have p657 : m.v 95 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n656)
  have p2927 : m.v 94 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_trans p644 p2781 tmp)
  have n2879 : ¬ m.v 247 ≤ m.v 92 := (fun tmp => neg_trans tmp p635 n665)
  have p3357 : m.v 92 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p635 p657 tmp)
  have n3376 : ¬ m.v 157 = m.v 167 := (fun tmp => c6960 m tmp p3369)
  have p586 : m.v 119 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n585)
  have p592 : m.v 87 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n591)
  have n3469 : ¬ m.v 119 ≤ m.v 101 := (fun tmp => neg_trans tmp p3235 n591)
  have p596 : m.v 86 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total tmp n595)
  have p3295 : m.v 86 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p596 p580 tmp)
  have p3283 : m.v 85 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n3284)
  have p2913 : m.v 85 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n2914)
  have n2859 : ¬ m.v 110 = m.v 311 := (fun tmp => c5705 m tmp p2851)
  have p2888 : m.v 86 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n2889)
  have p3258 : m.v 86 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n3259)
  have n3216 : ¬ m.v 156 = m.v 239 := (fun tmp => c6574 m tmp p3209)
  have n3217 : ¬ m.v 166 = m.v 375 := (fun tmp => c6579 m tmp p3209)
  have n2847 : ¬ m.v 102 = m.v 375 := (fun tmp => c5679 m tmp p2839)
  have p812 : m.hi 1839 := Classical.byContradiction (fun tmp => c917 m p799 tmp)
  have p701 : m.hi 1335 := Classical.byContradiction (fun tmp => c877 m p688 tmp)
  have n815 : ¬ m.v 303 ≤ m.v 167 := (fun tmp => c880 m p688 tmp)
  have n817 : ¬ m.v 303 ≤ m.v 165 := (fun tmp => c882 m p688 tmp)
  have n821 : ¬ m.v 175 ≤ m.v 165 := (fun tmp => c886 m p688 tmp)
  have n823 : ¬ m.v 167 ≤ m.v 165 := (fun tmp => c888 m p688 tmp)
  have p801 : m.v 174 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n800)
  have p807 : m.v 166 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n806)
  have p776 : m.v 175 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total tmp n775)
  have p782 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n781)
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n785)
  have p2964 : m.v 166 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p807 p764 tmp)
  have p2952 : m.v 158 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p770 p801 tmp)
  have n3113 : ¬ m.v 231 ≤ m.v 165 := (fun tmp => neg_trans p752 tmp n823)
  have n3101 : ¬ m.v 303 ≤ m.v 156 := (fun tmp => neg_trans tmp p760 n815)
  have p1940 : m.v 156 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p762 p249 tmp)
  have p464 : m.hi 887 := Classical.byContradiction (fun tmp => c755 m p450 tmp)
  have n708 : ¬ m.v 119 ≤ m.v 103 := (fun tmp => c762 m p450 tmp)
  have n712 : ¬ m.v 103 ≤ m.v 102 := (fun tmp => c766 m p450 tmp)
  have p696 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n695)
  have n2933 : ¬ m.v 102 = m.v 303 := (fun tmp => c5886 m tmp p2927)
  have p2878 : m.v 92 ≤ m.v 247 := Classical.byContradiction (fun tmp => neg_total tmp n2879)
  have n3364 : ¬ m.v 156 = m.v 175 := (fun tmp => c6934 m tmp p3357)
  have n2412 : ¬ m.v 183 ≤ m.v 103 := (fun tmp => neg_trans p586 tmp n708)
  have p3246 : m.v 84 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p560 p592 tmp)
  have p3468 : m.v 101 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p3235 p592 tmp)
  have n3474 : ¬ m.v 101 = m.v 119 := (fun tmp => neg_eq_right tmp n3469)
  have n3303 : ¬ m.v 166 = m.v 303 := (fun tmp => c6785 m tmp p3295)
  have n3291 : ¬ m.v 165 = m.v 311 := (fun tmp => c6759 m tmp p3283)
  have n2921 : ¬ m.v 101 = m.v 311 := (fun tmp => c5859 m tmp p2913)
  have n2896 : ¬ m.v 110 = m.v 303 := (fun tmp => c5795 m tmp p2888)
  have n3266 : ¬ m.v 174 = m.v 303 := (fun tmp => c6695 m tmp p3258)
  have p825 : m.hi 1847 := Classical.byContradiction (fun tmp => c930 m p812 tmp)
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c891 m p701 tmp)
  have n832 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c898 m p701 tmp)
  have n3027 : ¬ m.v 303 ≤ m.v 157 := (fun tmp => neg_trans tmp p734 n817)
  have n3039 : ¬ m.v 239 ≤ m.v 165 := (fun tmp => neg_trans p776 tmp n821)
  have p2014 : m.v 157 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p786 p249 tmp)
  have n2970 : ¬ m.v 167 = m.v 239 := (fun tmp => c5976 m tmp p2964)
  have n2958 : ¬ m.v 159 = m.v 303 := (fun tmp => c5950 m tmp p2952)
  have n3117 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_right tmp n3113)
  have n3105 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_right tmp n3101)
  have n721 : ¬ m.v 119 ≤ m.v 111 := (fun tmp => c775 m p464 tmp)
  have p713 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total tmp n712)
  have n3481 : ¬ m.v 111 ≤ m.v 102 := (fun tmp => neg_trans p696 tmp n712)
  have p3480 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p713 p696 tmp)
  have n2884 : ¬ m.v 101 = m.v 375 := (fun tmp => c5770 m tmp p2878)
  have p2411 : m.v 103 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n2412)
  have n3254 : ¬ m.v 165 = m.v 375 := (fun tmp => c6669 m tmp p3246)
  have n3475 : ¬ m.v 165 = m.v 183 := (fun tmp => c7204 m tmp p3468)
  have p838 : m.hi 1911 := Classical.byContradiction (fun tmp => c943 m p825 tmp)
  have n845 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c911 m p714 tmp)
  have p833 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n832)
  have n3031 : ¬ m.v 157 = m.v 303 := (fun tmp => neg_eq_right tmp n3027)
  have n3043 : ¬ m.v 165 = m.v 239 := (fun tmp => neg_eq_right tmp n3039)
  have p722 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n721)
  have n3486 : ¬ m.v 102 = m.v 111 := (fun tmp => neg_eq_right tmp n3481)
  have n3487 : ¬ m.v 166 = m.v 175 := (fun tmp => c7230 m tmp p3480)
  have p887 : m.hi 2423 := Classical.byContradiction (fun tmp => c956 m p838 tmp)
  have p846 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n845)
  have p2485 : m.v 111 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p722 p586 tmp)
  have n910 : ¬ m.v 303 ≤ m.v 302 := (fun tmp => c979 m p887 tmp)
  have p911 : m.v 302 ≤ m.v 303 := Classical.byContradiction (fun tmp => neg_total tmp n910)
  have p3239 : m.v 302 ≤ m.v 183 := Classical.byContradiction (fun tmp => c99842 m tmp p911 p2485 p846 n3487 n3486 p833 n3475 n3254 p2411 n2884 n3266 n2896 n2921 n3291 n3303 n3474 n2933 n2847 n3217 n2859 p586 n2810 n3229 n3180 n3192 n2822 n3242)
  have p3233 : m.outer 1327 := Classical.byContradiction (fun tmp => c6628 m p3240 tmp p3239)
  have n3232 : ¬ m.v 37 ≤ m.v 23 := (fun tmp => c6623 m p3240 p3233 tmp)
  have n3236 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => c6625 m p3240 p3233 tmp)
  have p3231 : m.v 23 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total tmp n3232)
  have n1495 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans tmp p2014 n3232)
  have n1532 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => neg_trans tmp p1940 n3232)
  have p3237 : m.v 229 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n3236 tmp)
  have n1618 : ¬ m.v 19 ≤ m.v 229 := (fun tmp => neg_trans p251 tmp n3236)
  have n3125 : ¬ m.v 167 ≤ m.v 229 := (fun tmp => neg_trans p758 tmp n3236)
  have n3051 : ¬ m.v 175 ≤ m.v 229 := (fun tmp => neg_trans p782 tmp n3236)
  have n3384 : ¬ m.v 159 ≤ m.v 165 := (fun tmp => neg_trans tmp p728 n3236)
  have p3379 : m.v 31 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p253 p3231 tmp)
  have n1501 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1495)
  have n1538 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1532)
  have p2127 : m.v 229 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p3237 p247 tmp)
  have n1624 : ¬ m.v 19 = m.v 229 := (fun tmp => neg_eq_left tmp n1618)
  have n1840 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => neg_trans tmp p728 n1618)
  have n3130 : ¬ m.v 167 = m.v 229 := (fun tmp => neg_eq_left tmp n3125)
  have n3056 : ¬ m.v 175 = m.v 229 := (fun tmp => neg_eq_left tmp n3051)
  have n3389 : ¬ m.v 159 = m.v 165 := (fun tmp => neg_eq_left tmp n3384)
  have p344 : m.v 229 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p2127 p3379 tmp)
  have n1846 : ¬ m.v 19 = m.v 165 := (fun tmp => neg_eq_left tmp n1840)
  have p2983 : m.v 175 = m.v 231 := Classical.byContradiction (fun tmp => c7332 m n2958 n2970 tmp n3031 n3043 n3056 n3105 n3117 n3130 n3216 n3228 n3241 n3364 n3376 n3389)
  have n260 : ¬ m.hi 229 := (fun tmp => c361 m tmp p344)
  have n2971 : ¬ m.v 21 = m.v 28 := (fun tmp => c6017 m tmp p2983)
  have n126 : ¬ m.hi 165 := (fun tmp => c270 m tmp n260)
  have n347 : ¬ m.v 29 ≤ m.v 229 := (fun tmp => c364 m n260 tmp)
  have n349 : ¬ m.v 28 ≤ m.v 229 := (fun tmp => c366 m n260 tmp)
  have n351 : ¬ m.v 29 ≤ m.v 37 := (fun tmp => c368 m n260 tmp)
  have n355 : ¬ m.v 28 ≤ m.v 29 := (fun tmp => c372 m n260 tmp)
  have n266 : ¬ m.v 20 ≤ m.v 165 := (fun tmp => c277 m n126 tmp)
  have n1470 : ¬ m.v 21 ≤ m.v 229 := (fun tmp => neg_trans p227 tmp n347)
  have n1482 : ¬ m.v 29 ≤ m.v 165 := (fun tmp => neg_trans tmp p728 n347)
  have n1507 : ¬ m.v 20 ≤ m.v 229 := (fun tmp => neg_trans p214 tmp n349)
  have n1519 : ¬ m.v 28 ≤ m.v 165 := (fun tmp => neg_trans tmp p728 n349)
  have n1630 : ¬ m.v 28 ≤ m.v 157 := (fun tmp => neg_trans tmp p730 n349)
  have n2948 : ¬ m.v 19 ≤ m.v 37 := (fun tmp => neg_trans p229 tmp n351)
  have n2960 : ¬ m.v 20 ≤ m.v 29 := (fun tmp => neg_trans p214 tmp n355)
  have n1852 : ¬ m.v 20 ≤ m.v 157 := (fun tmp => neg_trans tmp p734 n266)
  have n1476 : ¬ m.v 21 = m.v 229 := (fun tmp => neg_eq_left tmp n1470)
  have n1488 : ¬ m.v 29 = m.v 165 := (fun tmp => neg_eq_left tmp n1482)
  have n1513 : ¬ m.v 20 = m.v 229 := (fun tmp => neg_eq_left tmp n1507)
  have n1525 : ¬ m.v 28 = m.v 165 := (fun tmp => neg_eq_left tmp n1519)
  have n1636 : ¬ m.v 28 = m.v 157 := (fun tmp => neg_eq_left tmp n1630)
  have n2947 : ¬ m.v 19 = m.v 37 := (fun tmp => neg_eq_left tmp n2948)
  have n2959 : ¬ m.v 20 = m.v 29 := (fun tmp => neg_eq_left tmp n2960)
  have n1858 : ¬ m.v 20 = m.v 157 := (fun tmp => neg_eq_left tmp n1852)
  exact c7301 m n1476 n1488 n1501 n1513 n1525 n1538 n1624 n1636 n1649 n1846 n1858 n1871 n2947 n2959 n2971

theorem c99845 (m : Model) : ¬ m.v 303 ≤ m.v 229 → ¬ m.v 111 = m.v 231 → ¬ m.v 95 = m.v 229 → m.v 87 = m.v 101 → False := by
  intro n867 n2613 n2871 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n627 : ¬ m.v 95 ≤ m.v 231 := (fun tmp => c673 m n369 tmp)
  have n661 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c711 m n396 tmp)
  have p660 : m.v 95 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n661 tmp)
  have n2853 : ¬ m.v 93 ≤ m.v 231 := (fun tmp => neg_trans p660 tmp n627)
  have n2858 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_left tmp n2853)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have n3369 : ¬ m.v 93 ≤ m.v 103 := (fun tmp => neg_trans p660 tmp n631)
  have n3375 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_left tmp n3369)
  have n633 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c679 m n369 tmp)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have p695 : m.v 111 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n696 tmp)
  have n3357 : ¬ m.v 92 ≤ m.v 111 := (fun tmp => neg_trans tmp p695 n633)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have n2841 : ¬ m.v 92 ≤ m.v 239 := (fun tmp => neg_trans tmp p650 n3357)
  have n2846 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_left tmp n2841)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have p699 : m.v 103 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p555 p3234 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have n2742 : ¬ m.v 101 ≤ m.v 231 := (fun tmp => neg_trans p699 tmp n625)
  have n2747 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_left tmp n2742)
  have n2596 : ¬ m.v 103 ≤ m.v 239 := (fun tmp => neg_trans p695 tmp n651)
  have n2600 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_left tmp n2596)
  have n3363 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_left tmp n3357)
  have n692 : ¬ m.v 103 ≤ m.v 303 := (fun tmp => c745 m n437 tmp)
  have p691 : m.v 303 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n692 tmp)
  have n2730 : ¬ m.v 92 ≤ m.v 303 := (fun tmp => neg_trans tmp p691 n633)
  have n2735 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_left tmp n2730)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have n2584 : ¬ m.v 95 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n657)
  have n2588 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_left tmp n2584)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2656 : ¬ m.v 93 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n659)
  have n2661 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_left tmp n2656)
  have n2668 : ¬ m.v 101 ≤ m.v 239 := (fun tmp => neg_trans p697 tmp n651)
  have n2673 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_left tmp n2668)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3383 : ¬ m.v 101 ≤ m.v 95 := (fun tmp => neg_trans p3234 tmp n520)
  have n3388 : ¬ m.v 95 = m.v 101 := (fun tmp => neg_eq_right tmp n3383)
  have n2681 : ¬ m.v 111 ≤ m.v 229 := (fun tmp => neg_trans p689 tmp n867)
  have n2755 : ¬ m.v 103 ≤ m.v 229 := (fun tmp => neg_trans p691 tmp n867)
  have n2686 : ¬ m.v 111 = m.v 229 := (fun tmp => neg_eq_left tmp n2681)
  have n2760 : ¬ m.v 103 = m.v 229 := (fun tmp => neg_eq_left tmp n2755)
  exact c7327 m n2588 n2600 n2613 n2661 n2673 n2686 n2735 n2747 n2760 n2846 n2858 n2871 n3363 n3375 n3388

theorem c99848 (m : Model) : m.hi 1839 → ¬ m.v 95 = m.v 229 → m.v 87 = m.v 101 → False := by
  intro p812 n2871 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have n865 : ¬ m.v 303 ≤ m.v 231 := (fun tmp => c933 m p812 tmp)
  have n867 : ¬ m.v 303 ≤ m.v 229 := (fun tmp => c935 m p812 tmp)
  have n2609 : ¬ m.v 111 ≤ m.v 231 := (fun tmp => neg_trans p689 tmp n865)
  have p2613 : m.v 111 = m.v 231 := Classical.byContradiction (fun tmp => c99845 m n867 tmp n2871 p3240)
  exact neg_eq_left p2613 n2609

theorem c99849 (m : Model) : m.v 230 = m.v 303 → m.v 111 = m.v 231 → m.v 110 = m.v 303 → False := by
  intro p3451 p2613 p2896
  have p2893 : m.v 303 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_eq_right p2896 tmp)
  have p2892 : m.v 110 ≤ m.v 303 := Classical.byContradiction (fun tmp => neg_eq_left p2896 tmp)
  have p3447 : m.v 230 ≤ m.v 303 := Classical.byContradiction (fun tmp => neg_eq_left p3451 tmp)
  have p3448 : m.v 303 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_eq_right p3451 tmp)
  have p2608 : m.v 230 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p3447 p2893 tmp)
  have p2607 : m.v 110 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p2892 p3448 tmp)
  have n2604 : ¬ m.outer 741 := (fun tmp => c5113 m p2613 tmp p2608)
  exact c5114 m p2613 n2604 p2607

theorem c99850 (m : Model) : m.v 230 = m.v 239 → ¬ m.v 167 = m.v 174 → ¬ m.v 174 = m.v 303 → ¬ m.v 167 = m.v 302 → ¬ m.v 175 = m.v 302 → m.v 303 ≤ m.v 175 → ¬ m.v 165 = m.v 375 → ¬ m.v 167 = m.v 375 → ¬ m.v 166 = m.v 375 → ¬ m.v 165 = m.v 311 → ¬ m.v 174 = m.v 311 → ¬ m.v 175 = m.v 311 → ¬ m.v 183 = m.v 303 → ¬ m.v 165 = m.v 183 → ¬ m.v 183 = m.v 302 → False := by
  intro p3488 n3500 n3266 n3316 n3279 p813 n3254 n3180 n3217 n3291 n3229 n3192 n3205 n3475 n3242
  have n3482 : ¬ m.v 166 ≤ m.v 175 := (fun tmp => c7236 m p3488 tmp)
  have n3487 : ¬ m.v 166 = m.v 175 := (fun tmp => c7242 m tmp p3488)
  have n3299 : ¬ m.v 166 ≤ m.v 303 := (fun tmp => neg_trans tmp p813 n3482)
  have p3303 : m.v 166 = m.v 303 := Classical.byContradiction (fun tmp => c7335 m n3180 n3192 n3205 n3217 n3229 n3242 n3254 n3266 n3279 n3291 tmp n3316 n3475 n3487 n3500)
  exact neg_eq_left p3303 n3299

theorem c99851 (m : Model) : m.v 111 ≤ m.v 231 → ¬ m.v 111 = m.v 231 → m.hi 695 → m.v 87 = m.v 101 → False := by
  intro p2609 n2613 p329 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n301 : ¬ m.hi 686 := (fun tmp => c599 m tmp n315)
  have n568 : ¬ m.v 86 ≤ m.v 110 := (fun tmp => c607 m n301 tmp)
  have p567 : m.v 110 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total n568 tmp)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n424 : ¬ m.hi 814 := (fun tmp => c727 m tmp n437)
  have n677 : ¬ m.v 110 ≤ m.v 302 := (fun tmp => c729 m n424 tmp)
  have p676 : m.v 302 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n677 tmp)
  have p2361 : m.v 302 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p676 p567 tmp)
  have n589 : ¬ m.v 183 ≤ m.v 86 := (fun tmp => c631 m p329 tmp)
  have p590 : m.v 86 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n589)
  have p3239 : m.v 302 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p2361 p590 tmp)
  have p3233 : m.outer 1327 := Classical.byContradiction (fun tmp => c6628 m p3240 tmp p3239)
  have n3236 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => c6625 m p3240 p3233 tmp)
  have n2866 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => neg_trans p513 tmp n3236)
  have n2871 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n2866)
  have n812 : ¬ m.hi 1839 := (fun tmp => c99848 m tmp n2871 p3240)
  have n688 : ¬ m.hi 1327 := (fun tmp => c876 m tmp n812)
  have n649 : ¬ m.hi 1263 := (fun tmp => c835 m tmp n688)
  have n786 : ¬ m.v 157 ≤ m.v 159 := (fun tmp => c848 m n649 tmp)
  have p3237 : m.v 229 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n3236 tmp)
  have n874 : ¬ m.v 229 ≤ m.v 231 := (fun tmp => c942 m n812 tmp)
  have p873 : m.v 231 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total n874 tmp)
  have p753 : m.v 231 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p873 p3237 tmp)
  have n3223 : ¬ m.v 157 ≤ m.v 231 := (fun tmp => neg_trans tmp p753 n786)
  have n754 : ¬ m.v 159 ≤ m.v 231 := (fun tmp => neg_trans p3237 tmp n874)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n382 : ¬ m.hi 750 := (fun tmp => c684 m tmp n396)
  have n638 : ¬ m.v 110 ≤ m.v 238 := (fun tmp => c686 m n382 tmp)
  have p637 : m.v 238 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n638 tmp)
  have p2250 : m.v 238 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p637 p567 tmp)
  have n593 : ¬ m.v 119 ≤ m.v 86 := (fun tmp => c635 m p329 tmp)
  have p594 : m.v 86 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n593)
  have p2758 : m.v 238 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p2250 p594 tmp)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n605 : ¬ m.v 93 ≤ m.v 101 := (fun tmp => c648 m n343 tmp)
  have n3124 : ¬ m.v 93 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n605)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_right tmp n3124)
  have n627 : ¬ m.v 95 ≤ m.v 231 := (fun tmp => c673 m n369 tmp)
  have n661 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c711 m n396 tmp)
  have p660 : m.v 95 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n661 tmp)
  have n2853 : ¬ m.v 93 ≤ m.v 231 := (fun tmp => neg_trans p660 tmp n627)
  have n2858 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_left tmp n2853)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have n3369 : ¬ m.v 93 ≤ m.v 103 := (fun tmp => neg_trans p660 tmp n631)
  have n3375 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_left tmp n3369)
  have n633 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c679 m n369 tmp)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have p695 : m.v 111 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n696 tmp)
  have n3357 : ¬ m.v 92 ≤ m.v 111 := (fun tmp => neg_trans tmp p695 n633)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have n2841 : ¬ m.v 92 ≤ m.v 239 := (fun tmp => neg_trans tmp p650 n3357)
  have n2846 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_left tmp n2841)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have p699 : m.v 103 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p555 p3234 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have n2742 : ¬ m.v 101 ≤ m.v 231 := (fun tmp => neg_trans p699 tmp n625)
  have n2747 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_left tmp n2742)
  have n2596 : ¬ m.v 103 ≤ m.v 239 := (fun tmp => neg_trans p695 tmp n651)
  have n2600 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_left tmp n2596)
  have n3363 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_left tmp n3357)
  have n692 : ¬ m.v 103 ≤ m.v 303 := (fun tmp => c745 m n437 tmp)
  have p691 : m.v 303 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n692 tmp)
  have n2730 : ¬ m.v 92 ≤ m.v 303 := (fun tmp => neg_trans tmp p691 n633)
  have n2735 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_left tmp n2730)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have n2584 : ¬ m.v 95 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n657)
  have n2588 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_left tmp n2584)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2656 : ¬ m.v 93 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n659)
  have n2661 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_left tmp n2656)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n659)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n657)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n2668 : ¬ m.v 101 ≤ m.v 239 := (fun tmp => neg_trans p697 tmp n651)
  have n2673 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_left tmp n2668)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p579 tmp n651)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have p3099 : m.v 111 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p579 p523 tmp)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p3099 tmp n651)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n582 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c623 m n315 tmp)
  have p581 : m.v 111 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n582 tmp)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans p581 tmp n651)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have p551 : m.v 167 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have p2521 : m.v 167 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p551 p3234 tmp)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => c4885 m tmp p2521)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p583 tmp n520)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n3383 : ¬ m.v 101 ≤ m.v 95 := (fun tmp => neg_trans p3234 tmp n520)
  have n3388 : ¬ m.v 95 = m.v 101 := (fun tmp => neg_eq_right tmp n3383)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p583 tmp n516)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p523 tmp n580)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n576 : ¬ m.v 87 ≤ m.v 175 := (fun tmp => c617 m n315 tmp)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p523 tmp n576)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have n2349 : ¬ m.v 157 ≤ m.v 111 := (fun tmp => neg_trans tmp p2609 n3223)
  have n2277 : ¬ m.v 159 ≤ m.v 111 := (fun tmp => neg_trans tmp p2609 n754)
  have n2682 : ¬ m.v 229 ≤ m.v 111 := (fun tmp => neg_trans tmp p2609 n874)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_right tmp n2349)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_right tmp n2277)
  have n2686 : ¬ m.v 111 = m.v 229 := (fun tmp => neg_eq_right tmp n2682)
  have p2760 : m.v 103 = m.v 229 := Classical.byContradiction (fun tmp => c7327 m n2588 n2600 n2613 n2661 n2673 n2686 n2735 n2747 tmp n2846 n2858 n2871 n3363 n3375 n3388)
  have p2752 : m.outer 751 := Classical.byContradiction (fun tmp => c5466 m p2760 tmp p2758)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => c5478 m tmp p2760)
  have n2754 : ¬ m.v 157 ≤ m.v 87 := (fun tmp => c5463 m p2760 p2752 tmp)
  have p2537 : m.v 95 = m.v 157 := Classical.byContradiction (fun tmp => c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 tmp n2734 n2746 n2759 n3104 n3116 n3129)
  have n2532 : ¬ m.v 157 ≤ m.v 95 := (fun tmp => neg_trans tmp p519 n2754)
  exact neg_eq_right p2537 n2532

theorem c99852 (m : Model) : m.v 103 = m.v 229 → m.hi 695 → m.v 87 = m.v 101 → False := by
  intro p2760 p329 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n301 : ¬ m.hi 686 := (fun tmp => c599 m tmp n315)
  have n568 : ¬ m.v 86 ≤ m.v 110 := (fun tmp => c607 m n301 tmp)
  have p567 : m.v 110 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total n568 tmp)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n424 : ¬ m.hi 814 := (fun tmp => c727 m tmp n437)
  have n677 : ¬ m.v 110 ≤ m.v 302 := (fun tmp => c729 m n424 tmp)
  have p676 : m.v 302 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n677 tmp)
  have p2361 : m.v 302 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p676 p567 tmp)
  have n589 : ¬ m.v 183 ≤ m.v 86 := (fun tmp => c631 m p329 tmp)
  have p590 : m.v 86 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n589)
  have p3239 : m.v 302 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p2361 p590 tmp)
  have p3233 : m.outer 1327 := Classical.byContradiction (fun tmp => c6628 m p3240 tmp p3239)
  have n3236 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => c6625 m p3240 p3233 tmp)
  have p3237 : m.v 229 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n3236 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have n2866 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => neg_trans p513 tmp n3236)
  have n2871 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n2866)
  have n812 : ¬ m.hi 1839 := (fun tmp => c99848 m tmp n2871 p3240)
  have n688 : ¬ m.hi 1327 := (fun tmp => c876 m tmp n812)
  have n649 : ¬ m.hi 1263 := (fun tmp => c835 m tmp n688)
  have n786 : ¬ m.v 157 ≤ m.v 159 := (fun tmp => c848 m n649 tmp)
  have p785 : m.v 159 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n786 tmp)
  have p729 : m.v 229 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p3237 p785 tmp)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n382 : ¬ m.hi 750 := (fun tmp => c684 m tmp n396)
  have n638 : ¬ m.v 110 ≤ m.v 238 := (fun tmp => c686 m n382 tmp)
  have p637 : m.v 238 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n638 tmp)
  have p2250 : m.v 238 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p637 p567 tmp)
  have n593 : ¬ m.v 119 ≤ m.v 86 := (fun tmp => c635 m p329 tmp)
  have p594 : m.v 86 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total tmp n593)
  have p2758 : m.v 238 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p2250 p594 tmp)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n605 : ¬ m.v 93 ≤ m.v 101 := (fun tmp => c648 m n343 tmp)
  have n3124 : ¬ m.v 93 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n605)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_right tmp n3124)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n659)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n657)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p579 tmp n651)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have p3099 : m.v 111 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p579 p523 tmp)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p3099 tmp n651)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n582 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c623 m n315 tmp)
  have p581 : m.v 111 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n582 tmp)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans p581 tmp n651)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have p551 : m.v 167 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have p2521 : m.v 167 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p551 p3234 tmp)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => c4885 m tmp p2521)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p583 tmp n520)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p583 tmp n516)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p523 tmp n580)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n576 : ¬ m.v 87 ≤ m.v 175 := (fun tmp => c617 m n315 tmp)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p523 tmp n576)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have p2755 : m.v 103 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_eq_left p2760 tmp)
  have p2752 : m.outer 751 := Classical.byContradiction (fun tmp => c5466 m p2760 tmp p2758)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => c5478 m tmp p2760)
  have n2682 : ¬ m.v 229 ≤ m.v 111 := (fun tmp => neg_trans p2755 tmp n696)
  have n2754 : ¬ m.v 157 ≤ m.v 87 := (fun tmp => c5463 m p2760 p2752 tmp)
  have n2349 : ¬ m.v 157 ≤ m.v 111 := (fun tmp => neg_trans p729 tmp n2682)
  have n2277 : ¬ m.v 159 ≤ m.v 111 := (fun tmp => neg_trans p3237 tmp n2682)
  have n2532 : ¬ m.v 157 ≤ m.v 95 := (fun tmp => neg_trans tmp p519 n2754)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_right tmp n2349)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_right tmp n2277)
  have n2537 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_right tmp n2532)
  exact c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 n2537 n2734 n2746 n2759 n3104 n3116 n3129

theorem c99853 (m : Model) : ¬ m.v 111 = m.v 231 → m.hi 695 → m.v 87 = m.v 101 → False := by
  intro n2613 p329 p3240
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  have n2760 : ¬ m.v 103 = m.v 229 := (fun tmp => c99852 m tmp p329 p3240)
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n301 : ¬ m.hi 686 := (fun tmp => c599 m tmp n315)
  have n568 : ¬ m.v 86 ≤ m.v 110 := (fun tmp => c607 m n301 tmp)
  have p567 : m.v 110 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total n568 tmp)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n424 : ¬ m.hi 814 := (fun tmp => c727 m tmp n437)
  have n677 : ¬ m.v 110 ≤ m.v 302 := (fun tmp => c729 m n424 tmp)
  have p676 : m.v 302 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n677 tmp)
  have p2361 : m.v 302 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_trans p676 p567 tmp)
  have n589 : ¬ m.v 183 ≤ m.v 86 := (fun tmp => c631 m p329 tmp)
  have p590 : m.v 86 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total tmp n589)
  have p3239 : m.v 302 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p2361 p590 tmp)
  have p3233 : m.outer 1327 := Classical.byContradiction (fun tmp => c6628 m p3240 tmp p3239)
  have n3236 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => c6625 m p3240 p3233 tmp)
  have n2866 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => neg_trans p513 tmp n3236)
  have n2871 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n2866)
  have n2126 : ¬ m.v 31 ≤ m.v 229 := (fun tmp => neg_trans p247 tmp n3236)
  have n2131 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_left tmp n2126)
  have n3232 : ¬ m.v 37 ≤ m.v 23 := (fun tmp => c6623 m p3240 p3233 tmp)
  have n3380 : ¬ m.v 37 ≤ m.v 31 := (fun tmp => neg_trans tmp p253 n3232)
  have n3378 : ¬ m.v 31 = m.v 37 := (fun tmp => neg_eq_right tmp n3380)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n633 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c679 m n369 tmp)
  have n692 : ¬ m.v 103 ≤ m.v 303 := (fun tmp => c745 m n437 tmp)
  have p691 : m.v 303 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n692 tmp)
  have n2730 : ¬ m.v 92 ≤ m.v 303 := (fun tmp => neg_trans tmp p691 n633)
  have n1990 : ¬ m.v 28 ≤ m.v 303 := (fun tmp => neg_trans p72 tmp n2730)
  have n1995 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_left tmp n1990)
  have n627 : ¬ m.v 95 ≤ m.v 231 := (fun tmp => c673 m n369 tmp)
  have p626 : m.v 231 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n627 tmp)
  have n661 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c711 m n396 tmp)
  have n1408 : ¬ m.v 29 ≤ m.v 95 := (fun tmp => neg_trans p86 tmp n661)
  have n2113 : ¬ m.v 29 ≤ m.v 231 := (fun tmp => neg_trans tmp p626 n1408)
  have n2118 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_left tmp n2113)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have p660 : m.v 95 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n661 tmp)
  have p3370 : m.v 103 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_trans p630 p660 tmp)
  have n3366 : ¬ m.v 29 = m.v 39 := (fun tmp => c6949 m tmp p3370)
  have n2853 : ¬ m.v 93 ≤ m.v 231 := (fun tmp => neg_trans p660 tmp n627)
  have n2858 : ¬ m.v 93 = m.v 231 := (fun tmp => neg_eq_left tmp n2853)
  have n3369 : ¬ m.v 93 ≤ m.v 103 := (fun tmp => neg_trans p660 tmp n631)
  have n3375 : ¬ m.v 93 = m.v 103 := (fun tmp => neg_eq_left tmp n3369)
  have n635 : ¬ m.v 92 ≤ m.v 95 := (fun tmp => c681 m n369 tmp)
  have p634 : m.v 95 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n635 tmp)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have p656 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n657 tmp)
  have p3358 : m.v 111 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p656 p634 tmp)
  have n3354 : ¬ m.v 28 = m.v 47 := (fun tmp => c6923 m tmp p3358)
  have n1334 : ¬ m.v 28 ≤ m.v 95 := (fun tmp => neg_trans p72 tmp n635)
  have n653 : ¬ m.v 95 ≤ m.v 239 := (fun tmp => c703 m n396 tmp)
  have p652 : m.v 239 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n653 tmp)
  have n2101 : ¬ m.v 28 ≤ m.v 239 := (fun tmp => neg_trans tmp p652 n1334)
  have n2106 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_left tmp n2101)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have p695 : m.v 111 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n696 tmp)
  have n3357 : ¬ m.v 92 ≤ m.v 111 := (fun tmp => neg_trans tmp p695 n633)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have n2841 : ¬ m.v 92 ≤ m.v 239 := (fun tmp => neg_trans tmp p650 n3357)
  have n2846 : ¬ m.v 92 = m.v 239 := (fun tmp => neg_eq_left tmp n2841)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have p699 : m.v 103 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p555 p3234 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have n2742 : ¬ m.v 101 ≤ m.v 231 := (fun tmp => neg_trans p699 tmp n625)
  have n2747 : ¬ m.v 101 = m.v 231 := (fun tmp => neg_eq_left tmp n2742)
  have n397 : ¬ m.hi 303 := (fun tmp => c460 m tmp n437)
  have n316 : ¬ m.hi 239 := (fun tmp => c418 m tmp n397)
  have n288 : ¬ m.hi 231 := (fun tmp => c389 m tmp n316)
  have n371 : ¬ m.v 39 ≤ m.v 231 := (fun tmp => c391 m n288 tmp)
  have n449 : ¬ m.v 37 ≤ m.v 39 := (fun tmp => c473 m n397 tmp)
  have p448 : m.v 39 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n449 tmp)
  have n2002 : ¬ m.v 37 ≤ m.v 231 := (fun tmp => neg_trans p448 tmp n371)
  have n2007 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_left tmp n2002)
  have n445 : ¬ m.v 39 ≤ m.v 47 := (fun tmp => c469 m n397 tmp)
  have p444 : m.v 47 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n445 tmp)
  have n399 : ¬ m.v 47 ≤ m.v 239 := (fun tmp => c421 m n316 tmp)
  have n1856 : ¬ m.v 39 ≤ m.v 239 := (fun tmp => neg_trans p444 tmp n399)
  have n1860 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_left tmp n1856)
  have n2596 : ¬ m.v 103 ≤ m.v 239 := (fun tmp => neg_trans p695 tmp n651)
  have n2600 : ¬ m.v 103 = m.v 239 := (fun tmp => neg_eq_left tmp n2596)
  have n3363 : ¬ m.v 92 = m.v 111 := (fun tmp => neg_eq_left tmp n3357)
  have n2735 : ¬ m.v 92 = m.v 303 := (fun tmp => neg_eq_left tmp n2730)
  have n1153 : ¬ m.v 31 ≤ m.v 111 := (fun tmp => neg_trans p114 tmp n657)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have n1844 : ¬ m.v 31 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n1153)
  have n1848 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_left tmp n1844)
  have n2584 : ¬ m.v 95 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n657)
  have n2588 : ¬ m.v 95 = m.v 303 := (fun tmp => neg_eq_left tmp n2584)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2656 : ¬ m.v 93 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n659)
  have n2661 : ¬ m.v 93 = m.v 303 := (fun tmp => neg_eq_left tmp n2656)
  have n1225 : ¬ m.v 29 ≤ m.v 111 := (fun tmp => neg_trans p86 tmp n659)
  have n1916 : ¬ m.v 29 ≤ m.v 303 := (fun tmp => neg_trans tmp p689 n1225)
  have n1921 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_left tmp n1916)
  have n126 : ¬ m.hi 165 := (fun tmp => c269 m tmp n259)
  have n85 : ¬ m.hi 101 := (fun tmp => c127 m tmp n126)
  have n128 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c130 m n85 tmp)
  have p127 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n128 tmp)
  have p1337 : m.v 111 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p697 p127 tmp)
  have n1928 : ¬ m.v 37 ≤ m.v 239 := (fun tmp => neg_trans p1337 tmp n651)
  have n1933 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_left tmp n1928)
  have n2668 : ¬ m.v 101 ≤ m.v 239 := (fun tmp => neg_trans p697 tmp n651)
  have n2673 : ¬ m.v 101 = m.v 239 := (fun tmp => neg_eq_left tmp n2668)
  have n153 : ¬ m.hi 167 := (fun tmp => c300 m tmp n287)
  have n113 : ¬ m.hi 103 := (fun tmp => c156 m tmp n153)
  have n156 : ¬ m.v 39 ≤ m.v 103 := (fun tmp => c159 m n113 tmp)
  have p155 : m.v 103 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n156 tmp)
  have n1264 : ¬ m.v 39 ≤ m.v 111 := (fun tmp => neg_trans p155 tmp n696)
  have n180 : ¬ m.hi 175 := (fun tmp => c330 m tmp n315)
  have n154 : ¬ m.hi 111 := (fun tmp => c184 m tmp n180)
  have n183 : ¬ m.v 47 ≤ m.v 111 := (fun tmp => c187 m n154 tmp)
  have p182 : m.v 111 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n183 tmp)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3383 : ¬ m.v 101 ≤ m.v 95 := (fun tmp => neg_trans p3234 tmp n520)
  have n3388 : ¬ m.v 95 = m.v 101 := (fun tmp => neg_eq_right tmp n3383)
  have n2609 : ¬ m.v 111 ≤ m.v 231 := (fun tmp => c99851 m tmp n2613 p329 p3240)
  have n1869 : ¬ m.v 47 ≤ m.v 231 := (fun tmp => neg_trans p182 tmp n2609)
  have n1873 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_left tmp n1869)
  have p2686 : m.v 111 = m.v 229 := Classical.byContradiction (fun tmp => c7327 m n2588 n2600 n2613 n2661 n2673 tmp n2735 n2747 n2760 n2846 n2858 n2871 n3363 n3375 n3388)
  have p2682 : m.v 229 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2686 tmp)
  have n1941 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => neg_trans tmp p2682 n183)
  have n2015 : ¬ m.v 39 ≤ m.v 229 := (fun tmp => neg_trans tmp p2682 n1264)
  have n1946 : ¬ m.v 47 = m.v 229 := (fun tmp => neg_eq_left tmp n1941)
  have n2020 : ¬ m.v 39 = m.v 229 := (fun tmp => neg_eq_left tmp n2015)
  exact c7312 m n1848 n1860 n1873 n1921 n1933 n1946 n1995 n2007 n2020 n2106 n2118 n2131 n3354 n3366 n3378


end RectangularCircumradii.Signed.Eight
