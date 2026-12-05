import NineR1

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c296550 (m : Model) : m.v 304 ≤ m.v 287 → ¬ m.v 295 ≤ m.v 287 → False := by
  intro p7635 n7589
  have p1771 : m.v 295 ≤ m.v 304 := Classical.byContradiction (fun tmp => c277532 m tmp)
  exact neg_trans p1771 p7635 n7589

theorem c296552 (m : Model) : ¬ m.v 295 ≤ m.v 385 → False := by
  intro n7020
  have p1771 : m.v 295 ≤ m.v 304 := Classical.byContradiction (fun tmp => c277532 m tmp)
  have p1722 : m.v 304 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277544 m tmp)
  exact neg_trans p1771 p1722 n7020

theorem c296553 (m : Model) : m.v 296 = m.v 386 → False := by
  intro p7027
  have p7020 : m.v 295 ≤ m.v 385 := Classical.byContradiction (fun tmp => c296552 m tmp)
  exact c19779 m p7027 p7020

theorem c296607 (m : Model) : m.v 314 ≤ m.v 115 → ¬ m.v 295 ≤ m.v 115 → False := by
  intro p1229 n1167
  have p1803 : m.v 295 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277533 m tmp)
  exact neg_trans p1803 p1229 n1167

theorem c296610 (m : Model) : m.v 314 ≤ m.v 133 → ¬ m.v 295 ≤ m.v 133 → False := by
  intro p5459 n1165
  have p1803 : m.v 295 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277533 m tmp)
  exact neg_trans p1803 p5459 n1165

theorem c296624 (m : Model) : m.v 314 ≤ m.v 294 → False := by
  intro p7650
  have p1803 : m.v 295 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277533 m tmp)
  have n1774 : ¬ m.v 295 ≤ m.v 294 := (fun tmp => c277124 m tmp)
  exact neg_trans p1803 p7650 n1774

theorem c296625 (m : Model) : m.v 294 = m.v 314 → False := by
  intro p7655
  have n7650 : ¬ m.v 314 ≤ m.v 294 := (fun tmp => c296624 m tmp)
  exact neg_eq_right p7655 n7650

theorem c296667 (m : Model) : m.v 376 ≤ m.v 287 → ¬ m.v 295 ≤ m.v 287 → False := by
  intro p7405 n7589
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p1694 p7405 n7589

theorem c296700 (m : Model) : m.v 377 ≤ m.v 294 → False := by
  intro p7205
  have p7250 : m.v 295 ≤ m.v 377 := Classical.byContradiction (fun tmp => c296509 m tmp)
  have n1774 : ¬ m.v 295 ≤ m.v 294 := (fun tmp => c277124 m tmp)
  exact neg_trans p7250 p7205 n1774

theorem c296701 (m : Model) : m.v 294 = m.v 377 → False := by
  intro p7210
  have n7205 : ¬ m.v 377 ≤ m.v 294 := (fun tmp => c296700 m tmp)
  exact neg_eq_right p7210 n7205

theorem c296732 (m : Model) : m.v 385 ≤ m.v 287 → ¬ m.v 295 ≤ m.v 287 → False := by
  intro p7451 n7589
  have p7020 : m.v 295 ≤ m.v 385 := Classical.byContradiction (fun tmp => c296552 m tmp)
  exact neg_trans p7020 p7451 n7589

theorem c296852 (m : Model) : m.v 476 ≤ m.v 115 → ¬ m.v 295 ≤ m.v 115 → False := by
  intro p5444 n1167
  have p1799 : m.v 295 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277536 m tmp)
  exact neg_trans p1799 p5444 n1167

theorem c297015 (m : Model) : m.v 296 ≤ m.v 112 → m.v 112 ≤ m.v 285 → False := by
  intro p5716 p1110
  have n7527 : ¬ m.v 296 ≤ m.v 285 := (fun tmp => c294738 m tmp)
  exact neg_trans p5716 p1110 n7527

theorem c297020 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 12 → False := by
  intro p1184 n2678
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  exact neg_trans p1184 p120 n2678

theorem c297021 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 14 → False := by
  intro p1184 n2358
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  exact neg_trans p1184 p118 n2358

theorem c297022 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 21 → False := by
  intro p1184 n3368
  have p2001 : m.v 113 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280109 m tmp)
  exact neg_trans p1184 p2001 n3368

theorem c297023 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 23 → False := by
  intro p1184 n3048
  have p1911 : m.v 113 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281193 m tmp)
  exact neg_trans p1184 p1911 n3048

theorem c297025 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 32 → False := by
  intro p1184 n667
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  exact neg_trans p1184 p116 n667

theorem c297026 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 102 → False := by
  intro p1184 n4978
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p1184 p901 n4978

theorem c297027 (m : Model) : m.v 296 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 104 → False := by
  intro p1184 n4658
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p1184 p899 n4658

theorem c297032 (m : Model) : m.v 296 ≤ m.v 113 → m.v 113 ≤ m.v 294 → False := by
  intro p1184 p1155
  have n1789 : ¬ m.v 296 ≤ m.v 294 := (fun tmp => c277151 m tmp)
  exact neg_trans p1184 p1155 n1789

theorem c297061 (m : Model) : m.v 296 ≤ m.v 122 → ¬ m.v 296 ≤ m.v 113 → False := by
  intro p5317 n1184
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p5317 p1096 n1184

theorem c297095 (m : Model) : m.v 296 ≤ m.v 193 → m.v 193 ≤ m.v 285 → False := by
  intro p6636 p1408
  have n7527 : ¬ m.v 296 ≤ m.v 285 := (fun tmp => c294738 m tmp)
  exact neg_trans p6636 p1408 n7527

theorem c297199 (m : Model) : m.v 305 ≤ m.v 134 → ¬ m.v 296 ≤ m.v 134 → False := by
  intro p5367 n1180
  have p1786 : m.v 296 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277537 m tmp)
  exact neg_trans p1786 p5367 n1180

theorem c297203 (m : Model) : m.v 305 ≤ m.v 194 → ¬ m.v 296 ≤ m.v 194 → False := by
  intro p6866 n1477
  have p1786 : m.v 296 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277537 m tmp)
  exact neg_trans p1786 p6866 n1477

theorem c297212 (m : Model) : m.v 305 ≤ m.v 295 → False := by
  intro p7665
  have p1786 : m.v 296 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277537 m tmp)
  have n1804 : ¬ m.v 296 ≤ m.v 295 := (fun tmp => c277177 m tmp)
  exact neg_trans p1786 p7665 n1804

theorem c297213 (m : Model) : m.v 295 = m.v 305 → False := by
  intro p7670
  have n7665 : ¬ m.v 305 ≤ m.v 295 := (fun tmp => c297212 m tmp)
  exact neg_eq_right p7670 n7665

theorem c297215 (m : Model) : ¬ m.v 296 ≤ m.v 386 → False := by
  intro n7022
  have p1786 : m.v 296 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277537 m tmp)
  have p1736 : m.v 305 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277548 m tmp)
  exact neg_trans p1786 p1736 n7022

theorem c297256 (m : Model) : ¬ m.v 296 ≤ m.v 395 → False := by
  intro n7068
  have p1801 : m.v 296 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277538 m tmp)
  have p1750 : m.v 314 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277551 m tmp)
  exact neg_trans p1801 p1750 n7068

theorem c297264 (m : Model) : m.v 296 ≤ m.v 375 → ¬ m.v 296 ≤ m.v 376 → False := by
  intro p7220 n7266
  have p1834 : m.v 375 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277554 m tmp)
  exact neg_trans p7220 p1834 n7266

theorem c297285 (m : Model) : m.v 377 ≤ m.v 113 → ¬ m.v 296 ≤ m.v 113 → False := by
  intro p5302 n1184
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p1708 p5302 n1184

theorem c297292 (m : Model) : m.v 377 ≤ m.v 143 → ¬ m.v 296 ≤ m.v 143 → False := by
  intro p5659 n5383
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p1708 p5659 n5383

theorem c297295 (m : Model) : m.v 377 ≤ m.v 194 → ¬ m.v 296 ≤ m.v 194 → False := by
  intro p6222 n1477
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p1708 p6222 n1477

theorem c297304 (m : Model) : m.v 377 ≤ m.v 295 → False := by
  intro p7251
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  have n1804 : ¬ m.v 296 ≤ m.v 295 := (fun tmp => c277177 m tmp)
  exact neg_trans p1708 p7251 n1804

theorem c297305 (m : Model) : m.v 295 = m.v 377 → False := by
  intro p7256
  have n7251 : ¬ m.v 377 ≤ m.v 295 := (fun tmp => c297304 m tmp)
  exact neg_eq_right p7256 n7251

theorem c297323 (m : Model) : m.v 386 ≤ m.v 125 → ¬ m.v 296 ≤ m.v 125 → False := by
  intro p1302 n5183
  have p7022 : m.v 296 ≤ m.v 386 := Classical.byContradiction (fun tmp => c297215 m tmp)
  exact neg_trans p7022 p1302 n5183

theorem c297337 (m : Model) : m.v 386 ≤ m.v 294 → False := by
  intro p7113
  have p7022 : m.v 296 ≤ m.v 386 := Classical.byContradiction (fun tmp => c297215 m tmp)
  have n1789 : ¬ m.v 296 ≤ m.v 294 := (fun tmp => c277151 m tmp)
  exact neg_trans p7022 p7113 n1789

theorem c297338 (m : Model) : m.v 294 = m.v 386 → False := by
  intro p7118
  have n7113 : ¬ m.v 386 ≤ m.v 294 := (fun tmp => c297337 m tmp)
  exact neg_eq_right p7118 n7113

theorem c297394 (m : Model) : m.v 467 ≤ m.v 116 → ¬ m.v 296 ≤ m.v 116 → False := by
  intro p5352 n1182
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p1782 p5352 n1182

theorem c297402 (m : Model) : m.v 467 ≤ m.v 194 → ¬ m.v 296 ≤ m.v 194 → False := by
  intro p6454 n1477
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p1782 p6454 n1477

theorem c297404 (m : Model) : m.v 467 ≤ m.v 197 → ¬ m.v 296 ≤ m.v 197 → False := by
  intro p6272 n1475
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p1782 p6272 n1475

theorem c297733 (m : Model) : m.v 305 ≤ m.v 375 → ¬ m.v 304 ≤ m.v 375 → False := by
  intro p7128 n7082
  have p1820 : m.v 304 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277542 m tmp)
  exact neg_trans p1820 p7128 n7082

theorem c297820 (m : Model) : m.v 385 ≤ m.v 295 → False := by
  intro p7021
  have p1722 : m.v 304 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277544 m tmp)
  have n1770 : ¬ m.v 304 ≤ m.v 295 := (fun tmp => c277122 m tmp)
  exact neg_trans p1722 p7021 n1770

theorem c298341 (m : Model) : m.v 314 ≤ m.v 143 → ¬ m.v 305 ≤ m.v 143 → False := by
  intro p5505 n1210
  have p1816 : m.v 305 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277547 m tmp)
  exact neg_trans p1816 p5505 n1210

theorem c298355 (m : Model) : ¬ m.v 305 ≤ m.v 395 → False := by
  intro n7160
  have p1816 : m.v 305 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277547 m tmp)
  have p1750 : m.v 314 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277551 m tmp)
  exact neg_trans p1816 p1750 n7160

theorem c298364 (m : Model) : m.v 305 ≤ m.v 375 → m.v 375 ≤ m.v 296 → False := by
  intro p7128 p7221
  have n1785 : ¬ m.v 305 ≤ m.v 296 := (fun tmp => c277149 m tmp)
  exact neg_trans p7128 p7221 n1785

theorem c298378 (m : Model) : m.v 386 ≤ m.v 42 → ¬ m.v 305 ≤ m.v 42 → False := by
  intro p792 n3709
  have p1736 : m.v 305 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277548 m tmp)
  exact neg_trans p1736 p792 n3709

theorem c298390 (m : Model) : m.v 386 ≤ m.v 123 → ¬ m.v 305 ≤ m.v 123 → False := by
  intro p1304 n5319
  have p1736 : m.v 305 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277548 m tmp)
  exact neg_trans p1736 p1304 n5319

theorem c298454 (m : Model) : m.v 467 ≤ m.v 51 → ¬ m.v 305 ≤ m.v 51 → False := by
  intro p838 n3847
  have p1780 : m.v 305 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277549 m tmp)
  exact neg_trans p1780 p838 n3847

theorem c298457 (m : Model) : m.v 467 ≤ m.v 62 → ¬ m.v 305 ≤ m.v 62 → False := by
  intro p834 n695
  have p1780 : m.v 305 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277549 m tmp)
  exact neg_trans p1780 p834 n695

theorem c298472 (m : Model) : m.v 467 ≤ m.v 195 → ¬ m.v 305 ≤ m.v 195 → False := by
  intro p6362 n1505
  have p1780 : m.v 305 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277549 m tmp)
  exact neg_trans p1780 p6362 n1505

theorem c298887 (m : Model) : m.v 314 ≤ m.v 376 → ¬ m.v 314 ≤ m.v 377 → False := by
  intro p7130 n7084
  have p1862 : m.v 376 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277560 m tmp)
  exact neg_trans p7130 p1862 n7084

theorem c298890 (m : Model) : m.v 314 ≤ m.v 377 → m.v 377 ≤ m.v 305 → False := by
  intro p7084 p7039
  have n1815 : ¬ m.v 314 ≤ m.v 305 := (fun tmp => c277192 m tmp)
  exact neg_trans p7084 p7039 n1815

theorem c298897 (m : Model) : m.v 314 ≤ m.v 386 → ¬ m.v 314 ≤ m.v 467 → False := by
  intro p7176 n7314
  have p1838 : m.v 386 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277574 m tmp)
  exact neg_trans p7176 p1838 n7314

theorem c299177 (m : Model) : m.v 376 ≤ m.v 132 → ¬ m.v 375 ≤ m.v 132 → False := by
  intro p5779 n1240
  have p1834 : m.v 375 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277554 m tmp)
  exact neg_trans p1834 p5779 n1240

theorem c299192 (m : Model) : m.v 376 ≤ m.v 296 → ¬ m.v 375 ≤ m.v 296 → False := by
  intro p7267 n7221
  have p1834 : m.v 375 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277554 m tmp)
  exact neg_trans p1834 p7267 n7221

theorem c299194 (m : Model) : ¬ m.v 375 ≤ m.v 395 → False := by
  intro n7651
  have p1834 : m.v 375 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277554 m tmp)
  have p1860 : m.v 376 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277562 m tmp)
  exact neg_trans p1834 p1860 n7651

theorem c299195 (m : Model) : ¬ m.v 375 ≤ m.v 476 → False := by
  intro n7605
  have p1834 : m.v 375 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277554 m tmp)
  have p1856 : m.v 376 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277564 m tmp)
  exact neg_trans p1834 p1856 n7605

theorem c299216 (m : Model) : m.v 377 ≤ m.v 123 → ¬ m.v 375 ≤ m.v 123 → False := by
  intro p5963 n1242
  have p1848 : m.v 375 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277555 m tmp)
  exact neg_trans p1848 p5963 n1242

theorem c299219 (m : Model) : m.v 377 ≤ m.v 132 → ¬ m.v 375 ≤ m.v 132 → False := by
  intro p5825 n1240
  have p1848 : m.v 375 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277555 m tmp)
  exact neg_trans p1848 p5825 n1240

theorem c299292 (m : Model) : m.v 386 ≤ m.v 122 → ¬ m.v 375 ≤ m.v 122 → False := by
  intro p5948 n1244
  have p1846 : m.v 375 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277557 m tmp)
  exact neg_trans p1846 p5948 n1244

theorem c299323 (m : Model) : m.v 395 ≤ m.v 122 → ¬ m.v 375 ≤ m.v 122 → False := by
  intro p5994 n1244
  have p7651 : m.v 375 ≤ m.v 395 := Classical.byContradiction (fun tmp => c299194 m tmp)
  exact neg_trans p7651 p5994 n1244

theorem c299361 (m : Model) : m.v 466 ≤ m.v 132 → ¬ m.v 375 ≤ m.v 132 → False := by
  intro p1334 n1240
  have p1828 : m.v 375 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277558 m tmp)
  exact neg_trans p1828 p1334 n1240

theorem c299396 (m : Model) : m.v 467 ≤ m.v 122 → ¬ m.v 375 ≤ m.v 122 → False := by
  intro p5810 n1244
  have p1842 : m.v 375 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277559 m tmp)
  exact neg_trans p1842 p5810 n1244

theorem c299427 (m : Model) : m.v 476 ≤ m.v 122 → ¬ m.v 375 ≤ m.v 122 → False := by
  intro p5856 n1244
  have p7605 : m.v 375 ≤ m.v 476 := Classical.byContradiction (fun tmp => c299195 m tmp)
  exact neg_trans p7605 p5856 n1244

theorem c299582 (m : Model) : m.v 376 ≤ m.v 112 → m.v 112 ≤ m.v 285 → False := by
  intro p5394 p1110
  have n7297 : ¬ m.v 376 ≤ m.v 285 := (fun tmp => c294894 m tmp)
  exact neg_trans p5394 p1110 n7297

theorem c299634 (m : Model) : m.v 376 ≤ m.v 125 → m.v 125 ≤ m.v 375 → False := by
  intro p6025 p5978
  have n1833 : ¬ m.v 376 ≤ m.v 375 := (fun tmp => c277142 m tmp)
  exact neg_trans p6025 p5978 n1833

theorem c299648 (m : Model) : m.v 376 ≤ m.v 134 → m.v 134 ≤ m.v 375 → False := by
  intro p5887 p5840
  have n1833 : ¬ m.v 376 ≤ m.v 375 := (fun tmp => c277142 m tmp)
  exact neg_trans p5887 p5840 n1833

theorem c299662 (m : Model) : m.v 376 ≤ m.v 193 → m.v 193 ≤ m.v 285 → False := by
  intro p6314 p1408
  have n7297 : ¬ m.v 376 ≤ m.v 285 := (fun tmp => c294894 m tmp)
  exact neg_trans p6314 p1408 n7297

theorem c299749 (m : Model) : m.v 376 ≤ m.v 296 → m.v 296 ≤ m.v 375 → False := by
  intro p7267 p7220
  have n1833 : ¬ m.v 376 ≤ m.v 375 := (fun tmp => c277142 m tmp)
  exact neg_trans p7267 p7220 n1833

theorem c299779 (m : Model) : m.v 377 ≤ m.v 124 → ¬ m.v 376 ≤ m.v 124 → False := by
  intro p6009 n1257
  have p1862 : m.v 376 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277560 m tmp)
  exact neg_trans p1862 p6009 n1257

theorem c299782 (m : Model) : m.v 377 ≤ m.v 133 → ¬ m.v 376 ≤ m.v 133 → False := by
  intro p5871 n1255
  have p1862 : m.v 376 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277560 m tmp)
  exact neg_trans p1862 p5871 n1255

theorem c299784 (m : Model) : m.v 377 ≤ m.v 152 → ¬ m.v 376 ≤ m.v 152 → False := by
  intro p5705 n5751
  have p1862 : m.v 376 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277560 m tmp)
  exact neg_trans p1862 p5705 n5751

theorem c299796 (m : Model) : ¬ m.v 376 ≤ m.v 386 → False := by
  intro n7666
  have p1862 : m.v 376 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277560 m tmp)
  have p1844 : m.v 377 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277565 m tmp)
  exact neg_trans p1862 p1844 n7666

theorem c299797 (m : Model) : ¬ m.v 376 ≤ m.v 467 → False := by
  intro n7620
  have p1862 : m.v 376 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277560 m tmp)
  have p1840 : m.v 377 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277567 m tmp)
  exact neg_trans p1862 p1840 n7620

theorem c299824 (m : Model) : m.v 385 ≤ m.v 152 → ¬ m.v 376 ≤ m.v 152 → False := by
  intro p5843 n5751
  have p1830 : m.v 376 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277561 m tmp)
  exact neg_trans p1830 p5843 n5751

theorem c299827 (m : Model) : m.v 385 ≤ m.v 203 → ¬ m.v 376 ≤ m.v 203 → False := by
  intro p6822 n1549
  have p1830 : m.v 376 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277561 m tmp)
  exact neg_trans p1830 p6822 n1549

theorem c299832 (m : Model) : m.v 385 ≤ m.v 214 → ¬ m.v 376 ≤ m.v 214 → False := by
  intro p6561 n1545
  have p1830 : m.v 376 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277561 m tmp)
  exact neg_trans p1830 p6561 n1545

theorem c299858 (m : Model) : m.v 386 ≤ m.v 152 → ¬ m.v 376 ≤ m.v 152 → False := by
  intro p5797 n5751
  have p7666 : m.v 376 ≤ m.v 386 := Classical.byContradiction (fun tmp => c299796 m tmp)
  exact neg_trans p7666 p5797 n5751

theorem c299860 (m : Model) : m.v 386 ≤ m.v 203 → ¬ m.v 376 ≤ m.v 203 → False := by
  intro p6868 n1549
  have p7666 : m.v 376 ≤ m.v 386 := Classical.byContradiction (fun tmp => c299796 m tmp)
  exact neg_trans p7666 p6868 n1549

theorem c299864 (m : Model) : m.v 386 ≤ m.v 213 → ¬ m.v 376 ≤ m.v 213 → False := by
  intro p6653 n6699
  have p7666 : m.v 376 ≤ m.v 386 := Classical.byContradiction (fun tmp => c299796 m tmp)
  exact neg_trans p7666 p6653 n6699

theorem c299929 (m : Model) : m.v 466 ≤ m.v 134 → ¬ m.v 376 ≤ m.v 134 → False := by
  intro p6073 n5887
  have p1826 : m.v 376 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277563 m tmp)
  exact neg_trans p1826 p6073 n5887

theorem c299934 (m : Model) : m.v 466 ≤ m.v 203 → ¬ m.v 376 ≤ m.v 203 → False := by
  intro p6684 n1549
  have p1826 : m.v 376 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277563 m tmp)
  exact neg_trans p1826 p6684 n1549

theorem c299936 (m : Model) : m.v 466 ≤ m.v 205 → ¬ m.v 376 ≤ m.v 205 → False := by
  intro p6546 n1547
  have p1826 : m.v 376 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277563 m tmp)
  exact neg_trans p1826 p6546 n1547

theorem c299966 (m : Model) : m.v 467 ≤ m.v 203 → ¬ m.v 376 ≤ m.v 203 → False := by
  intro p6730 n1549
  have p7620 : m.v 376 ≤ m.v 467 := Classical.byContradiction (fun tmp => c299797 m tmp)
  exact neg_trans p7620 p6730 n1549

theorem c300191 (m : Model) : m.v 377 ≤ m.v 112 → m.v 112 ≤ m.v 285 → False := by
  intro p5440 p1110
  have n7343 : ¬ m.v 377 ≤ m.v 285 := (fun tmp => c294927 m tmp)
  exact neg_trans p5440 p1110 n7343

theorem c300299 (m : Model) : m.v 377 ≤ m.v 193 → m.v 193 ≤ m.v 285 → False := by
  intro p6360 p1408
  have n7343 : ¬ m.v 377 ≤ m.v 285 := (fun tmp => c294927 m tmp)
  exact neg_trans p6360 p1408 n7343

theorem c300446 (m : Model) : m.v 386 ≤ m.v 215 → ¬ m.v 377 ≤ m.v 215 → False := by
  intro p6563 n1560
  have p1844 : m.v 377 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277565 m tmp)
  exact neg_trans p1844 p6563 n1560

theorem c300503 (m : Model) : m.v 467 ≤ m.v 62 → ¬ m.v 377 ≤ m.v 62 → False := by
  intro p834 n4049
  have p1840 : m.v 377 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277567 m tmp)
  exact neg_trans p1840 p834 n4049

theorem c300521 (m : Model) : m.v 467 ≤ m.v 206 → ¬ m.v 377 ≤ m.v 206 → False := by
  intro p6548 n1562
  have p1840 : m.v 377 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277567 m tmp)
  exact neg_trans p1840 p6548 n1562

theorem c300771 (m : Model) : m.v 385 ≤ m.v 125 → m.v 125 ≤ m.v 375 → False := by
  intro p6071 p5978
  have n1831 : ¬ m.v 385 ≤ m.v 375 := (fun tmp => c277141 m tmp)
  exact neg_trans p6071 p5978 n1831

theorem c300797 (m : Model) : m.v 385 ≤ m.v 143 → m.v 143 ≤ m.v 375 → False := by
  intro p5889 p5748
  have n1831 : ¬ m.v 385 ≤ m.v 375 := (fun tmp => c277141 m tmp)
  exact neg_trans p5889 p5748 n1831

theorem c300799 (m : Model) : m.v 385 ≤ m.v 152 → m.v 152 ≤ m.v 295 → False := by
  intro p5843 p5474
  have n7021 : ¬ m.v 385 ≤ m.v 295 := (fun tmp => c297820 m tmp)
  exact neg_trans p5843 p5474 n7021

theorem c300801 (m : Model) : m.v 385 ≤ m.v 152 → m.v 152 ≤ m.v 376 → False := by
  intro p5843 p5750
  have n1829 : ¬ m.v 385 ≤ m.v 376 := (fun tmp => c277140 m tmp)
  exact neg_trans p5843 p5750 n1829

theorem c300934 (m : Model) : m.v 386 ≤ m.v 152 → ¬ m.v 385 ≤ m.v 152 → False := by
  intro p5797 n5843
  have p1877 : m.v 385 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277569 m tmp)
  exact neg_trans p1877 p5797 n5843

theorem c300946 (m : Model) : ¬ m.v 385 ≤ m.v 467 → False := by
  intro n7574
  have p1877 : m.v 385 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277569 m tmp)
  have p1838 : m.v 386 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277574 m tmp)
  exact neg_trans p1877 p1838 n7574

theorem c301010 (m : Model) : m.v 466 ≤ m.v 152 → ¬ m.v 385 ≤ m.v 152 → False := by
  intro p5981 n5843
  have p1824 : m.v 385 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277571 m tmp)
  exact neg_trans p1824 p5981 n5843

theorem c301014 (m : Model) : m.v 466 ≤ m.v 204 → ¬ m.v 385 ≤ m.v 204 → False := by
  intro p6592 n1579
  have p1824 : m.v 385 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277571 m tmp)
  exact neg_trans p1824 p6592 n1579

theorem c301021 (m : Model) : m.v 466 ≤ m.v 305 → ¬ m.v 385 ≤ m.v 305 → False := by
  intro p7407 n7269
  have p1824 : m.v 385 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277571 m tmp)
  exact neg_trans p1824 p7407 n7269

theorem c301044 (m : Model) : m.v 467 ≤ m.v 152 → ¬ m.v 385 ≤ m.v 152 → False := by
  intro p5935 n5843
  have p7574 : m.v 385 ≤ m.v 467 := Classical.byContradiction (fun tmp => c300946 m tmp)
  exact neg_trans p7574 p5935 n5843

theorem c301047 (m : Model) : m.v 467 ≤ m.v 204 → ¬ m.v 385 ≤ m.v 204 → False := by
  intro p6638 n1579
  have p7574 : m.v 385 ≤ m.v 467 := Classical.byContradiction (fun tmp => c300946 m tmp)
  exact neg_trans p7574 p6638 n1579

theorem c301542 (m : Model) : m.v 386 ≤ m.v 314 → m.v 314 ≤ m.v 377 → False := by
  intro p7177 p7084
  have n1843 : ¬ m.v 386 ≤ m.v 377 := (fun tmp => c277166 m tmp)
  exact neg_trans p7177 p7084 n1843

theorem c301564 (m : Model) : m.v 395 ≤ m.v 123 → ¬ m.v 386 ≤ m.v 123 → False := by
  intro p6040 n1304
  have p1873 : m.v 386 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277573 m tmp)
  exact neg_trans p1873 p6040 n1304

theorem c301569 (m : Model) : m.v 395 ≤ m.v 143 → ¬ m.v 386 ≤ m.v 143 → False := by
  intro p5781 n1300
  have p1873 : m.v 386 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277573 m tmp)
  exact neg_trans p1873 p5781 n1300

theorem c301582 (m : Model) : ¬ m.v 386 ≤ m.v 476 → False := by
  intro n7482
  have p1873 : m.v 386 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277573 m tmp)
  have p1852 : m.v 395 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277576 m tmp)
  exact neg_trans p1873 p1852 n7482

theorem c301595 (m : Model) : m.v 467 ≤ m.v 51 → ¬ m.v 386 ≤ m.v 51 → False := by
  intro p838 n4123
  have p1838 : m.v 386 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277574 m tmp)
  exact neg_trans p1838 p838 n4123

theorem c301605 (m : Model) : m.v 467 ≤ m.v 123 → ¬ m.v 386 ≤ m.v 123 → False := by
  intro p5718 n1304
  have p1838 : m.v 386 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277574 m tmp)
  exact neg_trans p1838 p5718 n1304

theorem c301606 (m : Model) : m.v 467 ≤ m.v 125 → ¬ m.v 386 ≤ m.v 125 → False := by
  intro p5628 n1302
  have p1838 : m.v 386 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277574 m tmp)
  exact neg_trans p1838 p5628 n1302

theorem c301639 (m : Model) : m.v 476 ≤ m.v 125 → ¬ m.v 386 ≤ m.v 125 → False := by
  intro p5674 n1302
  have p7482 : m.v 386 ≤ m.v 476 := Classical.byContradiction (fun tmp => c301582 m tmp)
  exact neg_trans p7482 p5674 n1302

theorem c301643 (m : Model) : m.v 476 ≤ m.v 143 → ¬ m.v 386 ≤ m.v 143 → False := by
  intro p5919 n1300
  have p7482 : m.v 386 ≤ m.v 476 := Classical.byContradiction (fun tmp => c301582 m tmp)
  exact neg_trans p7482 p5919 n1300

theorem c301673 (m : Model) : m.v 557 ≤ m.v 123 → ¬ m.v 386 ≤ m.v 123 → False := by
  intro p5858 n1304
  have p1869 : m.v 386 ≤ m.v 557 := Classical.byContradiction (fun tmp => c277575 m tmp)
  exact neg_trans p1869 p5858 n1304

theorem c301675 (m : Model) : m.v 557 ≤ m.v 125 → ¬ m.v 386 ≤ m.v 125 → False := by
  intro p5766 n1302
  have p1869 : m.v 386 ≤ m.v 557 := Classical.byContradiction (fun tmp => c277575 m tmp)
  exact neg_trans p1869 p5766 n1302

theorem c301679 (m : Model) : m.v 557 ≤ m.v 143 → ¬ m.v 386 ≤ m.v 143 → False := by
  intro p1377 n1300
  have p1869 : m.v 386 ≤ m.v 557 := Classical.byContradiction (fun tmp => c277575 m tmp)
  exact neg_trans p1869 p1377 n1300

theorem c302182 (m : Model) : m.v 395 ≤ m.v 466 → ¬ m.v 395 ≤ m.v 467 → False := by
  intro p7544 n7498
  have p1891 : m.v 466 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277578 m tmp)
  exact neg_trans p7544 p1891 n7498

theorem c302183 (m : Model) : m.v 395 ≤ m.v 467 → m.v 467 ≤ m.v 314 → False := by
  intro p7498 p7315
  have n1749 : ¬ m.v 395 ≤ m.v 314 := (fun tmp => c277154 m tmp)
  exact neg_trans p7498 p7315 n1749

theorem c302203 (m : Model) : m.v 476 ≤ m.v 124 → ¬ m.v 395 ≤ m.v 124 → False := by
  intro p5720 n1319
  have p1852 : m.v 395 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277576 m tmp)
  exact neg_trans p1852 p5720 n1319

theorem c302240 (m : Model) : m.v 557 ≤ m.v 124 → ¬ m.v 395 ≤ m.v 124 → False := by
  intro p5812 n1319
  have p1867 : m.v 395 ≤ m.v 557 := Classical.byContradiction (fun tmp => c277577 m tmp)
  exact neg_trans p1867 p5812 n1319

theorem c302590 (m : Model) : m.v 466 ≤ m.v 296 → m.v 296 ≤ m.v 376 → False := by
  intro p7453 p7266
  have n1825 : ¬ m.v 466 ≤ m.v 376 := (fun tmp => c277138 m tmp)
  exact neg_trans p7453 p7266 n1825

theorem c302593 (m : Model) : m.v 466 ≤ m.v 296 → ¬ m.v 466 ≤ m.v 395 → False := by
  intro p7453 n7545
  have p7068 : m.v 296 ≤ m.v 395 := Classical.byContradiction (fun tmp => c297256 m tmp)
  exact neg_trans p7453 p7068 n7545

theorem c302598 (m : Model) : m.v 466 ≤ m.v 305 → ¬ m.v 466 ≤ m.v 395 → False := by
  intro p7407 n7545
  have p7160 : m.v 305 ≤ m.v 395 := Classical.byContradiction (fun tmp => c298355 m tmp)
  exact neg_trans p7407 p7160 n7545

theorem c302601 (m : Model) : m.v 466 ≤ m.v 314 → ¬ m.v 466 ≤ m.v 395 → False := by
  intro p7361 n7545
  have p1750 : m.v 314 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277551 m tmp)
  exact neg_trans p7361 p1750 n7545

theorem c302602 (m : Model) : m.v 466 ≤ m.v 377 → m.v 377 ≤ m.v 385 → False := by
  intro p7637 p7682
  have n1823 : ¬ m.v 466 ≤ m.v 385 := (fun tmp => c277137 m tmp)
  exact neg_trans p7637 p7682 n1823

theorem c302604 (m : Model) : m.v 466 ≤ m.v 377 → ¬ m.v 466 ≤ m.v 395 → False := by
  intro p7637 n7545
  have p1858 : m.v 377 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277566 m tmp)
  exact neg_trans p7637 p1858 n7545

theorem c302605 (m : Model) : m.v 466 ≤ m.v 386 → ¬ m.v 466 ≤ m.v 395 → False := by
  intro p7591 n7545
  have p1873 : m.v 386 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277573 m tmp)
  exact neg_trans p7591 p1873 n7545

theorem c302642 (m : Model) : m.v 467 ≤ m.v 314 → ¬ m.v 466 ≤ m.v 314 → False := by
  intro p7315 n7361
  have p1891 : m.v 466 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277578 m tmp)
  exact neg_trans p1891 p7315 n7361

theorem c302643 (m : Model) : m.v 467 ≤ m.v 395 → ¬ m.v 466 ≤ m.v 395 → False := by
  intro p7499 n7545
  have p1891 : m.v 466 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277578 m tmp)
  exact neg_trans p1891 p7499 n7545

theorem c303204 (m : Model) : m.v 467 ≤ m.v 314 → m.v 314 ≤ m.v 386 → False := by
  intro p7315 p7176
  have n1837 : ¬ m.v 467 ≤ m.v 386 := (fun tmp => c277163 m tmp)
  exact neg_trans p7315 p7176 n1837

theorem c303228 (m : Model) : m.v 476 ≤ m.v 132 → ¬ m.v 467 ≤ m.v 132 → False := by
  intro p6042 n1349
  have p1887 : m.v 467 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277581 m tmp)
  exact neg_trans p1887 p6042 n1349

theorem c303264 (m : Model) : m.v 557 ≤ m.v 132 → ¬ m.v 467 ≤ m.v 132 → False := by
  intro p5996 n1349
  have p1883 : m.v 467 ≤ m.v 557 := Classical.byContradiction (fun tmp => c277582 m tmp)
  exact neg_trans p1883 p5996 n1349

theorem c303266 (m : Model) : m.v 557 ≤ m.v 134 → ¬ m.v 467 ≤ m.v 134 → False := by
  intro p5904 n1347
  have p1883 : m.v 467 ≤ m.v 557 := Classical.byContradiction (fun tmp => c277582 m tmp)
  exact neg_trans p1883 p5904 n1347

theorem c304492 (m : Model) : ¬ 1 < m.q 1834 → False := by
  intro n1254
  have p1252 : m.q 1105 < 1 := Classical.byContradiction (fun tmp => c2701 m tmp n1254)
  have n740 : ¬ 1 < m.q 1105 := (fun tmp => c2702 m tmp n1254)
  have p1457 : m.q 1753 < 1 := Classical.byContradiction (fun tmp => c3149 m tmp n1254)
  have n1253 : ¬ m.q 1105 = 1 := (fun tmp => c2700 m p1252 tmp)
  have n1256 : ¬ m.v 133 ≤ m.v 376 := (fun tmp => c2708 m p1252 tmp)
  have n1258 : ¬ m.v 124 ≤ m.v 376 := (fun tmp => c2712 m p1252 tmp)
  have n1260 : ¬ m.v 122 ≤ m.v 376 := (fun tmp => c2716 m p1252 tmp)
  have n1264 : ¬ m.v 122 ≤ m.v 133 := (fun tmp => c2724 m p1252 tmp)
  have n1266 : ¬ m.v 122 ≤ m.v 124 := (fun tmp => c2728 m p1252 tmp)
  have p738 : m.q 376 < 1 := Classical.byContradiction (fun tmp => c1561 m tmp n740)
  have n646 : ¬ 1 < m.q 376 := (fun tmp => c1562 m tmp n740)
  have p1162 : m.q 1024 < 1 := Classical.byContradiction (fun tmp => c2501 m tmp n740)
  have n1464 : ¬ m.v 194 ≤ m.v 295 := (fun tmp => c3164 m p1457 tmp)
  have p1255 : m.v 376 ≤ m.v 133 := Classical.byContradiction (fun tmp => neg_total n1256 tmp)
  have n5286 : ¬ m.v 133 ≤ m.v 284 := (fun tmp => c289466 m tmp n1256)
  have n5196 : ¬ m.v 133 ≤ m.v 286 := (fun tmp => c289471 m tmp n1256)
  have n5424 : ¬ m.v 124 ≤ m.v 284 := (fun tmp => c289015 m tmp n1258)
  have n1121 : ¬ m.v 124 ≤ m.v 286 := (fun tmp => c289026 m tmp n1258)
  have n5180 : ¬ m.v 124 ≤ m.v 295 := (fun tmp => c289035 m tmp n1258)
  have n3783 : ¬ m.v 31 ≤ m.v 376 := (fun tmp => c288404 m tmp n1260)
  have n3645 : ¬ m.v 32 ≤ m.v 376 := (fun tmp => c288435 m tmp n1260)
  have n746 : ¬ m.v 41 ≤ m.v 376 := (fun tmp => c288470 m tmp n1260)
  have n5393 : ¬ m.v 112 ≤ m.v 376 := (fun tmp => c288627 m tmp n1260)
  have n5255 : ¬ m.v 113 ≤ m.v 376 := (fun tmp => c288664 m tmp n1260)
  have n5408 : ¬ m.v 122 ≤ m.v 286 := (fun tmp => c288709 m tmp n1260)
  have n5270 : ¬ m.v 122 ≤ m.v 295 := (fun tmp => c288725 m tmp n1260)
  have p1263 : m.v 133 ≤ m.v 122 := Classical.byContradiction (fun tmp => neg_total n1264 tmp)
  have n7047 : ¬ m.v 112 ≤ m.v 133 := (fun tmp => c288612 m tmp n1264)
  have p1265 : m.v 124 ≤ m.v 122 := Classical.byContradiction (fun tmp => neg_total n1266 tmp)
  have n7062 : ¬ m.v 113 ≤ m.v 124 := (fun tmp => c288645 m tmp n1266)
  have n739 : ¬ m.q 376 = 1 := (fun tmp => c1560 m p738 tmp)
  have n742 : ¬ m.v 52 ≤ m.v 376 := (fun tmp => c1568 m p738 tmp)
  have n744 : ¬ m.v 43 ≤ m.v 376 := (fun tmp => c1572 m p738 tmp)
  have p643 : m.q 295 < 1 := Classical.byContradiction (fun tmp => c1361 m tmp n646)
  have n1163 : ¬ m.q 1024 = 1 := (fun tmp => c2498 m p1162 tmp)
  have n1168 : ¬ m.v 115 ≤ m.v 295 := (fun tmp => c2512 m p1162 tmp)
  have n1172 : ¬ m.v 115 ≤ m.v 133 := (fun tmp => c2520 m p1162 tmp)
  have n4059 : ¬ m.v 31 ≤ m.v 295 := (fun tmp => c290577 m tmp n1464)
  have n5669 : ¬ m.v 112 ≤ m.v 295 := (fun tmp => c290750 m tmp n1464)
  have n5165 : ¬ m.v 115 ≤ m.v 376 := (fun tmp => neg_trans tmp p1255 n1172)
  have n5293 : ¬ m.v 133 = m.v 284 := (fun tmp => neg_eq_left tmp n5286)
  have n5202 : ¬ m.v 133 = m.v 286 := (fun tmp => neg_eq_left tmp n5196)
  have n5431 : ¬ m.v 124 = m.v 284 := (fun tmp => neg_eq_left tmp n5424)
  have n1118 : ¬ m.q 1015 = 1 := (fun tmp => c2407 m tmp n1121)
  have n5186 : ¬ m.v 124 = m.v 295 := (fun tmp => neg_eq_left tmp n5180)
  have n3790 : ¬ m.v 31 = m.v 376 := (fun tmp => neg_eq_left tmp n3783)
  have n605 : ¬ m.v 31 ≤ m.v 286 := (fun tmp => c282093 m tmp n3783)
  have n3652 : ¬ m.v 32 = m.v 376 := (fun tmp => neg_eq_left tmp n3645)
  have n4074 : ¬ m.v 32 ≤ m.v 286 := (fun tmp => c282637 m tmp n3645)
  have n3798 : ¬ m.v 41 ≤ m.v 286 := (fun tmp => c283582 m tmp n746)
  have n3660 : ¬ m.v 41 ≤ m.v 295 := (fun tmp => c283601 m tmp n746)
  have n5400 : ¬ m.v 112 = m.v 376 := (fun tmp => neg_eq_left tmp n5393)
  have n5262 : ¬ m.v 113 = m.v 376 := (fun tmp => neg_eq_left tmp n5255)
  have n5684 : ¬ m.v 113 ≤ m.v 286 := (fun tmp => c287658 m tmp n5255)
  have n5415 : ¬ m.v 122 = m.v 286 := (fun tmp => neg_eq_left tmp n5408)
  have n5277 : ¬ m.v 122 = m.v 295 := (fun tmp => neg_eq_left tmp n5270)
  have p7048 : m.v 133 ≤ m.v 112 := Classical.byContradiction (fun tmp => c289427 m p1263 tmp)
  have n7055 : ¬ m.v 112 = m.v 133 := (fun tmp => neg_eq_left tmp n7047)
  have p7063 : m.v 124 ≤ m.v 113 := Classical.byContradiction (fun tmp => c288979 m p1265 tmp)
  have n7070 : ¬ m.v 113 = m.v 124 := (fun tmp => neg_eq_left tmp n7062)
  have p741 : m.v 376 ≤ m.v 52 := Classical.byContradiction (fun tmp => neg_total n742 tmp)
  have n3676 : ¬ m.v 52 ≤ m.v 284 := (fun tmp => c284360 m tmp n742)
  have n3586 : ¬ m.v 52 ≤ m.v 286 := (fun tmp => c284365 m tmp n742)
  have n3814 : ¬ m.v 43 ≤ m.v 284 := (fun tmp => c283901 m tmp n744)
  have n3570 : ¬ m.v 43 ≤ m.v 295 := (fun tmp => c283921 m tmp n744)
  have n644 : ¬ m.q 295 = 1 := (fun tmp => c1358 m p643 tmp)
  have n650 : ¬ m.v 34 ≤ m.v 295 := (fun tmp => c1372 m p643 tmp)
  have n654 : ¬ m.v 34 ≤ m.v 52 := (fun tmp => c1380 m p643 tmp)
  have n5700 : ¬ m.v 115 ≤ m.v 284 := (fun tmp => c287981 m tmp n1168)
  have n4066 : ¬ m.v 31 = m.v 295 := (fun tmp => neg_eq_left tmp n4059)
  have n5676 : ¬ m.v 112 = m.v 295 := (fun tmp => neg_eq_left tmp n5669)
  have n5171 : ¬ m.v 115 = m.v 376 := (fun tmp => neg_eq_left tmp n5165)
  have n598 : ¬ m.q 286 = 1 := (fun tmp => c1275 m tmp n605)
  have n4081 : ¬ m.v 32 = m.v 286 := (fun tmp => neg_eq_left tmp n4074)
  have n3805 : ¬ m.v 41 = m.v 286 := (fun tmp => neg_eq_left tmp n3798)
  have n3667 : ¬ m.v 41 = m.v 295 := (fun tmp => neg_eq_left tmp n3660)
  have n5691 : ¬ m.v 113 = m.v 286 := (fun tmp => neg_eq_left tmp n5684)
  have n7044 : ¬ m.v 31 = m.v 52 := (fun tmp => c19852 m tmp p7048)
  have n7059 : ¬ m.v 32 = m.v 43 := (fun tmp => c19892 m tmp p7063)
  have n3555 : ¬ m.v 34 ≤ m.v 376 := (fun tmp => neg_trans tmp p741 n654)
  have n3683 : ¬ m.v 52 = m.v 284 := (fun tmp => neg_eq_left tmp n3676)
  have n3592 : ¬ m.v 52 = m.v 286 := (fun tmp => neg_eq_left tmp n3586)
  have n3821 : ¬ m.v 43 = m.v 284 := (fun tmp => neg_eq_left tmp n3814)
  have n3576 : ¬ m.v 43 = m.v 295 := (fun tmp => neg_eq_left tmp n3570)
  have n4090 : ¬ m.v 34 ≤ m.v 284 := (fun tmp => c282975 m tmp n650)
  have n5707 : ¬ m.v 115 = m.v 284 := (fun tmp => neg_eq_left tmp n5700)
  have p7086 : m.v 115 = m.v 122 := Classical.byContradiction (fun tmp => c277382 m n1118 n1163 n1253 n5171 n5186 n5202 n5262 n5277 n5293 n5400 n5415 n5431 n5676 n5691 n5707 n7055 n7070 tmp)
  have n3561 : ¬ m.v 34 = m.v 376 := (fun tmp => neg_eq_left tmp n3555)
  have n4097 : ¬ m.v 34 = m.v 284 := (fun tmp => neg_eq_left tmp n4090)
  have n7074 : ¬ m.v 34 = m.v 41 := (fun tmp => c19980 m tmp p7086)
  exact c277357 m n598 n644 n739 n3561 n3576 n3592 n3652 n3667 n3683 n3790 n3805 n3821 n4066 n4081 n4097 n7044 n7059 n7074

theorem c304494 (m : Model) : m.q 1834 = 1 → False := by
  intro p1543
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3339 m p1254 p1543

theorem c304495 (m : Model) : ¬ 1 < m.q 1843 → False := by
  intro n1284
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3344 m p1254 n1284

theorem c304496 (m : Model) : ¬ 1 < m.q 1835 → False := by
  intro n1269
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3346 m p1254 n1269

theorem c304497 (m : Model) : m.v 376 ≤ m.v 214 → False := by
  intro p1545
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3347 m p1254 p1545

theorem c304498 (m : Model) : m.v 376 ≤ m.v 205 → False := by
  intro p1547
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3351 m p1254 p1547

theorem c304499 (m : Model) : m.v 376 ≤ m.v 203 → False := by
  intro p1549
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3355 m p1254 p1549

theorem c304500 (m : Model) : m.v 214 ≤ m.v 205 → False := by
  intro p1551
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3359 m p1254 p1551

theorem c304501 (m : Model) : m.v 214 ≤ m.v 203 → False := by
  intro p1553
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3363 m p1254 p1553

theorem c304502 (m : Model) : m.v 205 ≤ m.v 203 → False := by
  intro p1555
  have p1254 : 1 < m.q 1834 := Classical.byContradiction (fun tmp => c304492 m tmp)
  exact c3367 m p1254 p1555

theorem c304504 (m : Model) : m.q 1843 = 1 → False := by
  intro p1573
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3405 m p1284 p1573

theorem c304505 (m : Model) : ¬ 1 < m.q 1924 → False := by
  intro n1329
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3410 m p1284 n1329

theorem c304506 (m : Model) : ¬ 1 < m.q 1844 → False := by
  intro n1299
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3412 m p1284 n1299

theorem c304507 (m : Model) : m.v 385 ≤ m.v 223 → False := by
  intro p1575
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3413 m p1284 p1575

theorem c304509 (m : Model) : m.v 385 ≤ m.v 204 → False := by
  intro p1579
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3421 m p1284 p1579

theorem c304510 (m : Model) : m.v 223 ≤ m.v 205 → False := by
  intro p1581
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3425 m p1284 p1581

theorem c304512 (m : Model) : m.v 205 ≤ m.v 204 → False := by
  intro p1585
  have p1284 : 1 < m.q 1843 := Classical.byContradiction (fun tmp => c304495 m tmp)
  exact c3433 m p1284 p1585

theorem c304514 (m : Model) : m.q 1835 = 1 → False := by
  intro p1558
  have p1269 : 1 < m.q 1835 := Classical.byContradiction (fun tmp => c304496 m tmp)
  exact c3373 m p1269 p1558

theorem c304515 (m : Model) : m.v 377 ≤ m.v 215 → False := by
  intro p1560
  have p1269 : 1 < m.q 1835 := Classical.byContradiction (fun tmp => c304496 m tmp)
  exact c3379 m p1269 p1560

theorem c304516 (m : Model) : m.v 377 ≤ m.v 206 → False := by
  intro p1562
  have p1269 : 1 < m.q 1835 := Classical.byContradiction (fun tmp => c304496 m tmp)
  exact c3383 m p1269 p1562

theorem c304518 (m : Model) : m.v 215 ≤ m.v 206 → False := by
  intro p1566
  have p1269 : 1 < m.q 1835 := Classical.byContradiction (fun tmp => c304496 m tmp)
  exact c3391 m p1269 p1566

theorem c304519 (m : Model) : m.v 215 ≤ m.v 203 → False := by
  intro p1568
  have p1269 : 1 < m.q 1835 := Classical.byContradiction (fun tmp => c304496 m tmp)
  exact c3395 m p1269 p1568

theorem c304520 (m : Model) : m.v 206 ≤ m.v 203 → False := by
  intro p1570
  have p1269 : 1 < m.q 1835 := Classical.byContradiction (fun tmp => c304496 m tmp)
  exact c3399 m p1269 p1570

theorem c304521 (m : Model) : ¬ m.v 214 ≤ m.v 376 → False := by
  intro n1546
  have n1545 : ¬ m.v 376 ≤ m.v 214 := (fun tmp => c304497 m tmp)
  exact neg_total n1546 n1545

theorem c304523 (m : Model) : m.v 385 ≤ m.v 214 → False := by
  intro p6561
  have n1545 : ¬ m.v 376 ≤ m.v 214 := (fun tmp => c304497 m tmp)
  exact c299832 m p6561 n1545

theorem c304533 (m : Model) : m.v 466 ≤ m.v 205 → False := by
  intro p6546
  have n1547 : ¬ m.v 376 ≤ m.v 205 := (fun tmp => c304498 m tmp)
  exact c299936 m p6546 n1547

theorem c304537 (m : Model) : m.v 385 ≤ m.v 203 → False := by
  intro p6822
  have n1549 : ¬ m.v 376 ≤ m.v 203 := (fun tmp => c304499 m tmp)
  exact c299827 m p6822 n1549

theorem c304538 (m : Model) : m.v 386 ≤ m.v 203 → False := by
  intro p6868
  have n1549 : ¬ m.v 376 ≤ m.v 203 := (fun tmp => c304499 m tmp)
  exact c299860 m p6868 n1549

theorem c304540 (m : Model) : m.v 466 ≤ m.v 203 → False := by
  intro p6684
  have n1549 : ¬ m.v 376 ≤ m.v 203 := (fun tmp => c304499 m tmp)
  exact c299934 m p6684 n1549

theorem c304541 (m : Model) : m.v 467 ≤ m.v 203 → False := by
  intro p6730
  have n1549 : ¬ m.v 376 ≤ m.v 203 := (fun tmp => c304499 m tmp)
  exact c299966 m p6730 n1549

theorem c304543 (m : Model) : ¬ m.v 205 ≤ m.v 214 → False := by
  intro n1552
  have n1551 : ¬ m.v 214 ≤ m.v 205 := (fun tmp => c304500 m tmp)
  exact neg_total n1552 n1551

theorem c304544 (m : Model) : ¬ m.v 203 ≤ m.v 214 → False := by
  intro n1554
  have n1553 : ¬ m.v 214 ≤ m.v 203 := (fun tmp => c304501 m tmp)
  exact neg_total n1554 n1553

theorem c304545 (m : Model) : ¬ m.v 203 ≤ m.v 205 → False := by
  intro n1556
  have n1555 : ¬ m.v 205 ≤ m.v 203 := (fun tmp => c304502 m tmp)
  exact neg_total n1556 n1555

theorem c304547 (m : Model) : m.q 1924 = 1 → False := by
  intro p1618
  have p1329 : 1 < m.q 1924 := Classical.byContradiction (fun tmp => c304505 m tmp)
  exact c3505 m p1329 p1618

theorem c304548 (m : Model) : ¬ 1 < m.q 1925 → False := by
  intro n1344
  have p1329 : 1 < m.q 1924 := Classical.byContradiction (fun tmp => c304505 m tmp)
  exact c3510 m p1329 n1344

theorem c304551 (m : Model) : m.v 223 ≤ m.v 214 → False := by
  intro p1626
  have p1329 : 1 < m.q 1924 := Classical.byContradiction (fun tmp => c304505 m tmp)
  exact c3523 m p1329 p1626

theorem c304552 (m : Model) : m.v 223 ≤ m.v 213 → False := by
  intro p1628
  have p1329 : 1 < m.q 1924 := Classical.byContradiction (fun tmp => c304505 m tmp)
  exact c3527 m p1329 p1628

theorem c304553 (m : Model) : m.v 214 ≤ m.v 213 → False := by
  intro p1630
  have p1329 : 1 < m.q 1924 := Classical.byContradiction (fun tmp => c304505 m tmp)
  exact c3531 m p1329 p1630

theorem c304555 (m : Model) : m.q 1844 = 1 → False := by
  intro p1588
  have p1299 : 1 < m.q 1844 := Classical.byContradiction (fun tmp => c304506 m tmp)
  exact c3439 m p1299 p1588

theorem c304556 (m : Model) : ¬ 1 < m.q 1853 → False := by
  intro n1314
  have p1299 : 1 < m.q 1844 := Classical.byContradiction (fun tmp => c304506 m tmp)
  exact c3446 m p1299 n1314

theorem c304560 (m : Model) : m.v 224 ≤ m.v 206 → False := by
  intro p1596
  have p1299 : 1 < m.q 1844 := Classical.byContradiction (fun tmp => c304506 m tmp)
  exact c3459 m p1299 p1596

theorem c304561 (m : Model) : m.v 224 ≤ m.v 204 → False := by
  intro p1598
  have p1299 : 1 < m.q 1844 := Classical.byContradiction (fun tmp => c304506 m tmp)
  exact c3463 m p1299 p1598

theorem c304562 (m : Model) : m.v 206 ≤ m.v 204 → False := by
  intro p1600
  have p1299 : 1 < m.q 1844 := Classical.byContradiction (fun tmp => c304506 m tmp)
  exact c3467 m p1299 p1600

theorem c304563 (m : Model) : ¬ m.v 223 ≤ m.v 385 → False := by
  intro n1576
  have n1575 : ¬ m.v 385 ≤ m.v 223 := (fun tmp => c304507 m tmp)
  exact neg_total n1576 n1575

theorem c304572 (m : Model) : m.v 466 ≤ m.v 204 → False := by
  intro p6592
  have n1579 : ¬ m.v 385 ≤ m.v 204 := (fun tmp => c304509 m tmp)
  exact c301014 m p6592 n1579

theorem c304573 (m : Model) : m.v 467 ≤ m.v 204 → False := by
  intro p6638
  have n1579 : ¬ m.v 385 ≤ m.v 204 := (fun tmp => c304509 m tmp)
  exact c301047 m p6638 n1579

theorem c304575 (m : Model) : ¬ m.v 205 ≤ m.v 223 → False := by
  intro n1582
  have n1581 : ¬ m.v 223 ≤ m.v 205 := (fun tmp => c304510 m tmp)
  exact neg_total n1582 n1581

theorem c304577 (m : Model) : ¬ m.v 204 ≤ m.v 205 → False := by
  intro n1586
  have n1585 : ¬ m.v 205 ≤ m.v 204 := (fun tmp => c304512 m tmp)
  exact neg_total n1586 n1585

theorem c304578 (m : Model) : m.v 214 ≤ m.v 204 → False := by
  intro p7479
  have n1585 : ¬ m.v 205 ≤ m.v 204 := (fun tmp => c304512 m tmp)
  have p1552 : m.v 205 ≤ m.v 214 := Classical.byContradiction (fun tmp => c304543 m tmp)
  exact neg_trans p1552 p7479 n1585

theorem c304579 (m : Model) : ¬ m.v 215 ≤ m.v 377 → False := by
  intro n1561
  have n1560 : ¬ m.v 377 ≤ m.v 215 := (fun tmp => c304515 m tmp)
  exact neg_total n1561 n1560

theorem c304580 (m : Model) : m.v 386 ≤ m.v 215 → False := by
  intro p6563
  have n1560 : ¬ m.v 377 ≤ m.v 215 := (fun tmp => c304515 m tmp)
  exact c300446 m p6563 n1560

theorem c304587 (m : Model) : m.v 467 ≤ m.v 206 → False := by
  intro p6548
  have n1562 : ¬ m.v 377 ≤ m.v 206 := (fun tmp => c304516 m tmp)
  exact c300521 m p6548 n1562

theorem c304591 (m : Model) : ¬ m.v 206 ≤ m.v 215 → False := by
  intro n1567
  have n1566 : ¬ m.v 215 ≤ m.v 206 := (fun tmp => c304518 m tmp)
  exact neg_total n1567 n1566

theorem c304592 (m : Model) : ¬ m.v 203 ≤ m.v 215 → False := by
  intro n1569
  have n1568 : ¬ m.v 215 ≤ m.v 203 := (fun tmp => c304519 m tmp)
  exact neg_total n1569 n1568

theorem c304593 (m : Model) : ¬ m.v 203 ≤ m.v 206 → False := by
  intro n1571
  have n1570 : ¬ m.v 206 ≤ m.v 203 := (fun tmp => c304520 m tmp)
  exact neg_total n1571 n1570

theorem c304594 (m : Model) : m.v 376 ≤ m.v 204 → False := by
  intro p6837
  have p1546 : m.v 214 ≤ m.v 376 := Classical.byContradiction (fun tmp => c304521 m tmp)
  have n7479 : ¬ m.v 214 ≤ m.v 204 := (fun tmp => c304578 m tmp)
  exact neg_trans p1546 p6837 n7479

theorem c304595 (m : Model) : m.v 376 ≤ m.v 213 → False := by
  intro p6699
  have p1546 : m.v 214 ≤ m.v 376 := Classical.byContradiction (fun tmp => c304521 m tmp)
  have n1630 : ¬ m.v 214 ≤ m.v 213 := (fun tmp => c304553 m tmp)
  exact neg_trans p1546 p6699 n1630

theorem c304604 (m : Model) : m.v 214 = m.v 385 → False := by
  intro p6566
  have n6561 : ¬ m.v 385 ≤ m.v 214 := (fun tmp => c304523 m tmp)
  exact neg_eq_right p6566 n6561

theorem c304619 (m : Model) : m.v 205 = m.v 466 → False := by
  intro p6551
  have n6546 : ¬ m.v 466 ≤ m.v 205 := (fun tmp => c304533 m tmp)
  exact neg_eq_right p6551 n6546

theorem c304628 (m : Model) : m.v 203 = m.v 385 → False := by
  intro p6827
  have n6822 : ¬ m.v 385 ≤ m.v 203 := (fun tmp => c304537 m tmp)
  exact neg_eq_right p6827 n6822

theorem c304629 (m : Model) : m.v 203 = m.v 386 → False := by
  intro p6873
  have n6868 : ¬ m.v 386 ≤ m.v 203 := (fun tmp => c304538 m tmp)
  exact neg_eq_right p6873 n6868

theorem c304631 (m : Model) : m.v 203 = m.v 466 → False := by
  intro p6689
  have n6684 : ¬ m.v 466 ≤ m.v 203 := (fun tmp => c304540 m tmp)
  exact neg_eq_right p6689 n6684

theorem c304632 (m : Model) : m.v 203 = m.v 467 → False := by
  intro p6735
  have n6730 : ¬ m.v 467 ≤ m.v 203 := (fun tmp => c304541 m tmp)
  exact neg_eq_right p6735 n6730

theorem c304634 (m : Model) : m.v 223 ≤ m.v 203 → False := by
  intro p7464
  have p1554 : m.v 203 ≤ m.v 214 := Classical.byContradiction (fun tmp => c304544 m tmp)
  have n1626 : ¬ m.v 223 ≤ m.v 214 := (fun tmp => c304551 m tmp)
  exact neg_trans p7464 p1554 n1626

theorem c304636 (m : Model) : m.q 1925 = 1 → False := by
  intro p1633
  have p1344 : 1 < m.q 1925 := Classical.byContradiction (fun tmp => c304548 m tmp)
  exact c3537 m p1344 p1633

theorem c304637 (m : Model) : ¬ 1 < m.q 1934 → False := by
  intro n1359
  have p1344 : 1 < m.q 1925 := Classical.byContradiction (fun tmp => c304548 m tmp)
  exact c3542 m p1344 n1359

theorem c304639 (m : Model) : m.v 224 ≤ m.v 215 → False := by
  intro p1641
  have p1344 : 1 < m.q 1925 := Classical.byContradiction (fun tmp => c304548 m tmp)
  exact c3555 m p1344 p1641

theorem c304641 (m : Model) : m.v 215 ≤ m.v 213 → False := by
  intro p1645
  have p1344 : 1 < m.q 1925 := Classical.byContradiction (fun tmp => c304548 m tmp)
  exact c3563 m p1344 p1645

theorem c304647 (m : Model) : ¬ m.v 213 ≤ m.v 223 → False := by
  intro n1629
  have n1628 : ¬ m.v 223 ≤ m.v 213 := (fun tmp => c304552 m tmp)
  exact neg_total n1629 n1628

theorem c304648 (m : Model) : ¬ m.v 213 ≤ m.v 214 → False := by
  intro n1631
  have n1630 : ¬ m.v 214 ≤ m.v 213 := (fun tmp => c304553 m tmp)
  exact neg_total n1631 n1630

theorem c304653 (m : Model) : m.v 206 ≤ m.v 205 → False := by
  intro p1615
  have p1314 : 1 < m.q 1853 := Classical.byContradiction (fun tmp => c304556 m tmp)
  exact c3499 m p1314 p1615

theorem c304657 (m : Model) : ¬ m.v 206 ≤ m.v 224 → False := by
  intro n1597
  have n1596 : ¬ m.v 224 ≤ m.v 206 := (fun tmp => c304560 m tmp)
  exact neg_total n1597 n1596

theorem c304658 (m : Model) : ¬ m.v 204 ≤ m.v 224 → False := by
  intro n1599
  have n1598 : ¬ m.v 224 ≤ m.v 204 := (fun tmp => c304561 m tmp)
  exact neg_total n1599 n1598

theorem c304659 (m : Model) : ¬ m.v 204 ≤ m.v 206 → False := by
  intro n1601
  have n1600 : ¬ m.v 206 ≤ m.v 204 := (fun tmp => c304562 m tmp)
  exact neg_total n1601 n1600

theorem c304661 (m : Model) : m.v 385 ≤ m.v 213 → False := by
  intro p6607
  have p1576 : m.v 223 ≤ m.v 385 := Classical.byContradiction (fun tmp => c304563 m tmp)
  have n1628 : ¬ m.v 223 ≤ m.v 213 := (fun tmp => c304552 m tmp)
  exact neg_trans p1576 p6607 n1628

theorem c304677 (m : Model) : m.v 204 = m.v 466 → False := by
  intro p6597
  have n6592 : ¬ m.v 466 ≤ m.v 204 := (fun tmp => c304572 m tmp)
  exact neg_eq_right p6597 n6592

theorem c304678 (m : Model) : m.v 204 = m.v 467 → False := by
  intro p6643
  have n6638 : ¬ m.v 467 ≤ m.v 204 := (fun tmp => c304573 m tmp)
  exact neg_eq_right p6643 n6638

theorem c304680 (m : Model) : ¬ m.v 203 ≤ m.v 223 → False := by
  intro n7463
  have p1582 : m.v 205 ≤ m.v 223 := Classical.byContradiction (fun tmp => c304575 m tmp)
  have p1556 : m.v 203 ≤ m.v 205 := Classical.byContradiction (fun tmp => c304545 m tmp)
  exact neg_trans p1556 p1582 n7463

theorem c304681 (m : Model) : ¬ m.v 204 ≤ m.v 214 → False := by
  intro n7478
  have p1586 : m.v 204 ≤ m.v 205 := Classical.byContradiction (fun tmp => c304577 m tmp)
  have p1552 : m.v 205 ≤ m.v 214 := Classical.byContradiction (fun tmp => c304543 m tmp)
  exact neg_trans p1586 p1552 n7478

theorem c304682 (m : Model) : m.v 204 = m.v 214 → False := by
  intro p7485
  have n7479 : ¬ m.v 214 ≤ m.v 204 := (fun tmp => c304578 m tmp)
  exact neg_eq_right p7485 n7479

theorem c304683 (m : Model) : m.v 377 ≤ m.v 213 → False := by
  intro p6745
  have p1561 : m.v 215 ≤ m.v 377 := Classical.byContradiction (fun tmp => c304579 m tmp)
  have n1645 : ¬ m.v 215 ≤ m.v 213 := (fun tmp => c304641 m tmp)
  exact neg_trans p1561 p6745 n1645

theorem c304689 (m : Model) : m.v 215 = m.v 386 → False := by
  intro p6567
  have n6563 : ¬ m.v 386 ≤ m.v 215 := (fun tmp => c304580 m tmp)
  exact neg_eq_right p6567 n6563

theorem c304696 (m : Model) : m.v 206 = m.v 467 → False := by
  intro p6552
  have n6548 : ¬ m.v 467 ≤ m.v 206 := (fun tmp => c304587 m tmp)
  exact neg_eq_right p6552 n6548

theorem c304699 (m : Model) : m.v 204 = m.v 376 → False := by
  intro p6842
  have n6837 : ¬ m.v 376 ≤ m.v 204 := (fun tmp => c304594 m tmp)
  exact neg_eq_right p6842 n6837

theorem c304700 (m : Model) : m.v 213 = m.v 376 → False := by
  intro p6704
  have n6699 : ¬ m.v 376 ≤ m.v 213 := (fun tmp => c304595 m tmp)
  exact neg_eq_right p6704 n6699

theorem c304702 (m : Model) : m.v 386 ≤ m.v 213 → False := by
  intro p6653
  have n6699 : ¬ m.v 376 ≤ m.v 213 := (fun tmp => c304595 m tmp)
  exact c299864 m p6653 n6699

theorem c304706 (m : Model) : m.v 203 = m.v 223 → False := by
  intro p7470
  have n7464 : ¬ m.v 223 ≤ m.v 203 := (fun tmp => c304634 m tmp)
  exact neg_eq_right p7470 n7464

theorem c304714 (m : Model) : ¬ m.v 213 ≤ m.v 215 → False := by
  intro n1646
  have n1645 : ¬ m.v 215 ≤ m.v 213 := (fun tmp => c304641 m tmp)
  exact neg_total n1646 n1645

theorem c304723 (m : Model) : m.v 224 ≤ m.v 203 → False := by
  intro p7510
  have p1569 : m.v 203 ≤ m.v 215 := Classical.byContradiction (fun tmp => c304592 m tmp)
  have n1641 : ¬ m.v 224 ≤ m.v 215 := (fun tmp => c304639 m tmp)
  exact neg_trans p7510 p1569 n1641

theorem c304731 (m : Model) : ¬ m.v 205 ≤ m.v 206 → False := by
  intro n1616
  have n1615 : ¬ m.v 206 ≤ m.v 205 := (fun tmp => c304653 m tmp)
  exact neg_total n1616 n1615

theorem c304738 (m : Model) : m.v 213 = m.v 385 → False := by
  intro p6612
  have n6607 : ¬ m.v 385 ≤ m.v 213 := (fun tmp => c304661 m tmp)
  exact neg_eq_right p6612 n6607

theorem c304740 (m : Model) : m.v 213 = m.v 377 → False := by
  intro p6750
  have n6745 : ¬ m.v 377 ≤ m.v 213 := (fun tmp => c304683 m tmp)
  exact neg_eq_right p6750 n6745

theorem c304742 (m : Model) : m.v 213 = m.v 386 → False := by
  intro p6658
  have n6653 : ¬ m.v 386 ≤ m.v 213 := (fun tmp => c304702 m tmp)
  exact neg_eq_right p6658 n6653

theorem c304749 (m : Model) : m.v 203 = m.v 224 → False := by
  intro p7516
  have n7510 : ¬ m.v 224 ≤ m.v 203 := (fun tmp => c304723 m tmp)
  exact neg_eq_right p7516 n7510

theorem c304763 (m : Model) : 1 < m.q 1196 → m.v 143 ≤ m.v 133 → False := by
  intro p833 p7661
  have p848 : 1 < m.q 1205 := Classical.byContradiction (fun tmp => c2902 m p833 tmp)
  have n1351 : ¬ m.v 143 ≤ m.v 134 := (fun tmp => c2915 m p833 tmp)
  have n1370 : ¬ m.v 134 ≤ m.v 133 := (fun tmp => c2955 m p848 tmp)
  have n1371 : ¬ m.v 133 ≤ m.v 134 := (fun tmp => neg_trans p7661 tmp n1351)
  exact neg_total n1371 n1370

theorem c304764 (m : Model) : m.v 143 ≤ m.v 133 → False := by
  intro p7661
  have p7189 : m.v 284 ≤ m.v 467 := Classical.byContradiction (fun tmp => c293563 m tmp)
  have p7007 : m.v 287 ≤ m.v 467 := Classical.byContradiction (fun tmp => c295370 m tmp)
  have p7327 : m.v 284 ≤ m.v 386 := Classical.byContradiction (fun tmp => c293500 m tmp)
  have p7022 : m.v 296 ≤ m.v 386 := Classical.byContradiction (fun tmp => c297215 m tmp)
  have p7511 : m.v 284 ≤ m.v 305 := Classical.byContradiction (fun tmp => c293497 m tmp)
  have n833 : ¬ 1 < m.q 1196 := (fun tmp => c304763 m tmp p7661)
  have p831 : m.q 467 < 1 := Classical.byContradiction (fun tmp => c1759 m tmp n833)
  have n787 : ¬ 1 < m.q 467 := (fun tmp => c1760 m tmp n833)
  have p1297 : m.q 1115 < 1 := Classical.byContradiction (fun tmp => c2803 m tmp n833)
  have n786 : ¬ 1 < m.q 1115 := (fun tmp => c2804 m tmp n833)
  have p1327 : m.q 1195 < 1 := Classical.byContradiction (fun tmp => c2869 m tmp n833)
  have n835 : ¬ m.v 62 ≤ m.v 467 := (fun tmp => c1764 m p831 tmp)
  have n837 : ¬ m.v 53 ≤ m.v 467 := (fun tmp => c1768 m p831 tmp)
  have n839 : ¬ m.v 51 ≤ m.v 467 := (fun tmp => c1772 m p831 tmp)
  have p784 : m.q 386 < 1 := Classical.byContradiction (fun tmp => c1663 m tmp n787)
  have n694 : ¬ 1 < m.q 386 := (fun tmp => c1664 m tmp n787)
  have n1301 : ¬ m.v 143 ≤ m.v 386 := (fun tmp => c2808 m p1297 tmp)
  have n1303 : ¬ m.v 125 ≤ m.v 386 := (fun tmp => c2812 m p1297 tmp)
  have n1305 : ¬ m.v 123 ≤ m.v 386 := (fun tmp => c2816 m p1297 tmp)
  have p1207 : m.q 1034 < 1 := Classical.byContradiction (fun tmp => c2605 m tmp n786)
  have n693 : ¬ 1 < m.q 1034 := (fun tmp => c2606 m tmp n786)
  have p1267 : m.q 1106 < 1 := Classical.byContradiction (fun tmp => c2737 m tmp n786)
  have n1341 : ¬ m.v 132 ≤ m.v 133 := (fun tmp => c2892 m p1327 tmp)
  have p834 : m.v 467 ≤ m.v 62 := Classical.byContradiction (fun tmp => neg_total n835 tmp)
  have n664 : ¬ m.v 53 ≤ m.v 296 := (fun tmp => c284537 m tmp n837)
  have n757 : ¬ m.v 53 ≤ m.v 377 := (fun tmp => c284557 m tmp n837)
  have n3722 : ¬ m.v 53 ≤ m.v 284 := (fun tmp => neg_trans tmp p7189 n837)
  have n3588 : ¬ m.v 53 ≤ m.v 287 := (fun tmp => neg_trans tmp p7007 n837)
  have p838 : m.v 467 ≤ m.v 51 := Classical.byContradiction (fun tmp => neg_total n839 tmp)
  have n791 : ¬ m.v 44 ≤ m.v 386 := (fun tmp => c1672 m p784 tmp)
  have n797 : ¬ m.v 42 ≤ m.v 62 := (fun tmp => c1684 m p784 tmp)
  have p691 : m.q 305 < 1 := Classical.byContradiction (fun tmp => c1465 m tmp n694)
  have p753 : m.q 377 < 1 := Classical.byContradiction (fun tmp => c1597 m tmp n694)
  have p1300 : m.v 386 ≤ m.v 143 := Classical.byContradiction (fun tmp => neg_total n1301 tmp)
  have p1302 : m.v 386 ≤ m.v 125 := Classical.byContradiction (fun tmp => neg_total n1303 tmp)
  have n1136 : ¬ m.v 125 ≤ m.v 287 := (fun tmp => c289181 m tmp n1303)
  have n5470 : ¬ m.v 125 ≤ m.v 284 := (fun tmp => neg_trans tmp p7327 n1303)
  have n5182 : ¬ m.v 125 ≤ m.v 296 := (fun tmp => neg_trans tmp p7022 n1303)
  have p1304 : m.v 386 ≤ m.v 123 := Classical.byContradiction (fun tmp => neg_total n1305 tmp)
  have n1213 : ¬ m.v 116 ≤ m.v 305 := (fun tmp => c2614 m p1207 tmp)
  have n1217 : ¬ m.v 116 ≤ m.v 143 := (fun tmp => c2622 m p1207 tmp)
  have p1177 : m.q 1025 < 1 := Classical.byContradiction (fun tmp => c2539 m tmp n693)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c2734 m p1267 tmp)
  have n1271 : ¬ m.v 134 ≤ m.v 377 := (fun tmp => c2740 m p1267 tmp)
  have n1275 : ¬ m.v 122 ≤ m.v 377 := (fun tmp => c2748 m p1267 tmp)
  have n1279 : ¬ m.v 122 ≤ m.v 134 := (fun tmp => c2756 m p1267 tmp)
  have n1281 : ¬ m.v 122 ≤ m.v 125 := (fun tmp => c2760 m p1267 tmp)
  have n1354 : ¬ m.v 132 ≤ m.v 143 := (fun tmp => neg_trans tmp p7661 n1341)
  have n4107 : ¬ m.v 42 ≤ m.v 467 := (fun tmp => neg_trans tmp p834 n797)
  have p695 : m.v 305 ≤ m.v 62 := Classical.byContradiction (fun tmp => c298457 m p834 tmp)
  have p4049 : m.v 377 ≤ m.v 62 := Classical.byContradiction (fun tmp => c300503 m p834 tmp)
  have n660 : ¬ m.q 296 = 1 := (fun tmp => c1403 m tmp n664)
  have n754 : ¬ m.q 377 = 1 := (fun tmp => c1601 m tmp n757)
  have n3729 : ¬ m.v 53 = m.v 284 := (fun tmp => neg_eq_left tmp n3722)
  have n3593 : ¬ m.v 53 = m.v 287 := (fun tmp => neg_eq_left tmp n3588)
  have p3847 : m.v 305 ≤ m.v 51 := Classical.byContradiction (fun tmp => c298454 m p838 tmp)
  have p4123 : m.v 386 ≤ m.v 51 := Classical.byContradiction (fun tmp => c301595 m p838 tmp)
  have n616 : ¬ m.v 44 ≤ m.v 287 := (fun tmp => c284067 m tmp n791)
  have n3860 : ¬ m.v 44 ≤ m.v 284 := (fun tmp => neg_trans tmp p7327 n791)
  have n3572 : ¬ m.v 44 ≤ m.v 296 := (fun tmp => neg_trans tmp p7022 n791)
  have p796 : m.v 62 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n797 tmp)
  have n698 : ¬ m.v 35 ≤ m.v 305 := (fun tmp => c1474 m p691 tmp)
  have n702 : ¬ m.v 35 ≤ m.v 62 := (fun tmp => c1482 m p691 tmp)
  have n765 : ¬ m.v 41 ≤ m.v 53 := (fun tmp => c1616 m p753 tmp)
  have n767 : ¬ m.v 41 ≤ m.v 44 := (fun tmp => c1620 m p753 tmp)
  have n5213 : ¬ m.v 116 ≤ m.v 386 := (fun tmp => neg_trans tmp p1300 n1217)
  have n5732 : ¬ m.v 132 ≤ m.v 386 := (fun tmp => neg_trans tmp p1300 n1354)
  have p5183 : m.v 296 ≤ m.v 125 := Classical.byContradiction (fun tmp => c297323 m p1302 tmp)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2439 m tmp n1136)
  have n5477 : ¬ m.v 125 = m.v 284 := (fun tmp => neg_eq_left tmp n5470)
  have n5187 : ¬ m.v 125 = m.v 296 := (fun tmp => neg_eq_left tmp n5182)
  have p5319 : m.v 305 ≤ m.v 123 := Classical.byContradiction (fun tmp => c298390 m p1304 tmp)
  have n5746 : ¬ m.v 116 ≤ m.v 284 := (fun tmp => neg_trans tmp p7511 n1213)
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c2534 m p1177 tmp)
  have n5332 : ¬ m.v 134 ≤ m.v 284 := (fun tmp => c289619 m tmp n1271)
  have n5198 : ¬ m.v 134 ≤ m.v 287 := (fun tmp => c289623 m tmp n1271)
  have n3829 : ¬ m.v 31 ≤ m.v 377 := (fun tmp => c288405 m tmp n1275)
  have n3691 : ¬ m.v 32 ≤ m.v 377 := (fun tmp => c288436 m tmp n1275)
  have n5439 : ¬ m.v 112 ≤ m.v 377 := (fun tmp => c288628 m tmp n1275)
  have n5301 : ¬ m.v 113 ≤ m.v 377 := (fun tmp => c288665 m tmp n1275)
  have n5454 : ¬ m.v 122 ≤ m.v 287 := (fun tmp => c288714 m tmp n1275)
  have n7093 : ¬ m.v 112 ≤ m.v 134 := (fun tmp => c288613 m tmp n1279)
  have n1144 : ¬ m.v 112 ≤ m.v 125 := (fun tmp => c288610 m tmp n1281)
  have n7108 : ¬ m.v 113 ≤ m.v 125 := (fun tmp => c288646 m tmp n1281)
  have p4108 : m.v 467 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n4107 tmp)
  have p3709 : m.v 305 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_trans p695 p796 tmp)
  have n3557 : ¬ m.v 35 ≤ m.v 377 := (fun tmp => neg_trans tmp p4049 n702)
  have n3851 : ¬ m.v 41 = m.v 287 := (fun tmp => c10106 m tmp p3847)
  have n4127 : ¬ m.v 32 = m.v 287 := (fun tmp => c10946 m tmp p4123)
  have n613 : ¬ m.q 287 = 1 := (fun tmp => c1299 m tmp n616)
  have n3867 : ¬ m.v 44 = m.v 284 := (fun tmp => neg_eq_left tmp n3860)
  have n3577 : ¬ m.v 44 = m.v 296 := (fun tmp => neg_eq_left tmp n3572)
  have n4136 : ¬ m.v 35 ≤ m.v 284 := (fun tmp => neg_trans tmp p7511 n698)
  have n7091 : ¬ m.v 31 ≤ m.v 53 := (fun tmp => c283434 m tmp n765)
  have n7106 : ¬ m.v 32 ≤ m.v 44 := (fun tmp => c283468 m tmp n767)
  have n5167 : ¬ m.v 116 ≤ m.v 377 := (fun tmp => c288174 m tmp n5213)
  have p5733 : m.v 386 ≤ m.v 132 := Classical.byContradiction (fun tmp => neg_total n5732 tmp)
  have n5715 : ¬ m.v 112 ≤ m.v 296 := (fun tmp => neg_trans tmp p5183 n1144)
  have n5323 : ¬ m.v 122 = m.v 296 := (fun tmp => c14586 m tmp p5319)
  have n5753 : ¬ m.v 116 = m.v 284 := (fun tmp => neg_eq_left tmp n5746)
  have n5339 : ¬ m.v 134 = m.v 284 := (fun tmp => neg_eq_left tmp n5332)
  have n5203 : ¬ m.v 134 = m.v 287 := (fun tmp => neg_eq_left tmp n5198)
  have n3836 : ¬ m.v 31 = m.v 377 := (fun tmp => neg_eq_left tmp n3829)
  have n3698 : ¬ m.v 32 = m.v 377 := (fun tmp => neg_eq_left tmp n3691)
  have n5446 : ¬ m.v 112 = m.v 377 := (fun tmp => neg_eq_left tmp n5439)
  have n5308 : ¬ m.v 113 = m.v 377 := (fun tmp => neg_eq_left tmp n5301)
  have n5461 : ¬ m.v 122 = m.v 287 := (fun tmp => neg_eq_left tmp n5454)
  have n7101 : ¬ m.v 112 = m.v 134 := (fun tmp => neg_eq_left tmp n7093)
  have n7116 : ¬ m.v 113 = m.v 125 := (fun tmp => neg_eq_left tmp n7108)
  have n4112 : ¬ m.v 31 = m.v 296 := (fun tmp => c10906 m tmp p4108)
  have n3713 : ¬ m.v 41 = m.v 296 := (fun tmp => c9686 m tmp p3709)
  have n3562 : ¬ m.v 35 = m.v 377 := (fun tmp => neg_eq_left tmp n3557)
  have n4143 : ¬ m.v 35 = m.v 284 := (fun tmp => neg_eq_left tmp n4136)
  have n7090 : ¬ m.v 31 = m.v 53 := (fun tmp => neg_eq_left tmp n7091)
  have n7105 : ¬ m.v 32 = m.v 44 := (fun tmp => neg_eq_left tmp n7106)
  have n5172 : ¬ m.v 116 = m.v 377 := (fun tmp => neg_eq_left tmp n5167)
  have n5737 : ¬ m.v 113 = m.v 287 := (fun tmp => c15846 m tmp p5733)
  have n5722 : ¬ m.v 112 = m.v 296 := (fun tmp => neg_eq_left tmp n5715)
  have p7120 : m.v 35 = m.v 41 := Classical.byContradiction (fun tmp => c277358 m n613 n660 n754 n3562 n3577 n3593 n3698 n3713 n3729 n3836 n3851 n3867 n4112 n4127 n4143 n7090 n7105 tmp)
  have p7132 : m.v 116 = m.v 122 := Classical.byContradiction (fun tmp => c277383 m n1133 n1178 n1268 n5172 n5187 n5203 n5308 n5323 n5339 n5446 n5461 n5477 n5722 n5737 n5753 n7101 n7116 tmp)
  exact c20120 m p7120 p7132

theorem c304765 (m : Model) : ¬ m.v 133 ≤ m.v 143 → False := by
  intro n7660
  have n7661 : ¬ m.v 143 ≤ m.v 133 := (fun tmp => c304764 m tmp)
  exact neg_total n7660 n7661

theorem c304766 (m : Model) : ¬ 1 < m.q 1115 → False := by
  intro n786
  have p7327 : m.v 284 ≤ m.v 386 := Classical.byContradiction (fun tmp => c293500 m tmp)
  have p7022 : m.v 296 ≤ m.v 386 := Classical.byContradiction (fun tmp => c297215 m tmp)
  have p7511 : m.v 284 ≤ m.v 305 := Classical.byContradiction (fun tmp => c293497 m tmp)
  have p784 : m.q 386 < 1 := Classical.byContradiction (fun tmp => c1661 m tmp n786)
  have n694 : ¬ 1 < m.q 386 := (fun tmp => c1662 m tmp n786)
  have p1207 : m.q 1034 < 1 := Classical.byContradiction (fun tmp => c2605 m tmp n786)
  have n693 : ¬ 1 < m.q 1034 := (fun tmp => c2606 m tmp n786)
  have p1267 : m.q 1106 < 1 := Classical.byContradiction (fun tmp => c2737 m tmp n786)
  have n789 : ¬ m.v 62 ≤ m.v 386 := (fun tmp => c1668 m p784 tmp)
  have n791 : ¬ m.v 44 ≤ m.v 386 := (fun tmp => c1672 m p784 tmp)
  have n793 : ¬ m.v 42 ≤ m.v 386 := (fun tmp => c1676 m p784 tmp)
  have p691 : m.q 305 < 1 := Classical.byContradiction (fun tmp => c1465 m tmp n694)
  have n538 : ¬ 1 < m.q 305 := (fun tmp => c1466 m tmp n694)
  have p753 : m.q 377 < 1 := Classical.byContradiction (fun tmp => c1597 m tmp n694)
  have n1213 : ¬ m.v 116 ≤ m.v 305 := (fun tmp => c2614 m p1207 tmp)
  have p1177 : m.q 1025 < 1 := Classical.byContradiction (fun tmp => c2539 m tmp n693)
  have n1268 : ¬ m.q 1106 = 1 := (fun tmp => c2734 m p1267 tmp)
  have n1271 : ¬ m.v 134 ≤ m.v 377 := (fun tmp => c2740 m p1267 tmp)
  have n1273 : ¬ m.v 125 ≤ m.v 377 := (fun tmp => c2744 m p1267 tmp)
  have n1275 : ¬ m.v 122 ≤ m.v 377 := (fun tmp => c2748 m p1267 tmp)
  have n1279 : ¬ m.v 122 ≤ m.v 134 := (fun tmp => c2756 m p1267 tmp)
  have n1281 : ¬ m.v 122 ≤ m.v 125 := (fun tmp => c2760 m p1267 tmp)
  have p788 : m.v 386 ≤ m.v 62 := Classical.byContradiction (fun tmp => neg_total n789 tmp)
  have n616 : ¬ m.v 44 ≤ m.v 287 := (fun tmp => c284067 m tmp n791)
  have n3860 : ¬ m.v 44 ≤ m.v 284 := (fun tmp => neg_trans tmp p7327 n791)
  have n3572 : ¬ m.v 44 ≤ m.v 296 := (fun tmp => neg_trans tmp p7022 n791)
  have p792 : m.v 386 ≤ m.v 42 := Classical.byContradiction (fun tmp => neg_total n793 tmp)
  have n698 : ¬ m.v 35 ≤ m.v 305 := (fun tmp => c1474 m p691 tmp)
  have n702 : ¬ m.v 35 ≤ m.v 62 := (fun tmp => c1482 m p691 tmp)
  have p659 : m.q 296 < 1 := Classical.byContradiction (fun tmp => c1399 m tmp n538)
  have n754 : ¬ m.q 377 = 1 := (fun tmp => c1594 m p753 tmp)
  have n757 : ¬ m.v 53 ≤ m.v 377 := (fun tmp => c1600 m p753 tmp)
  have n761 : ¬ m.v 41 ≤ m.v 377 := (fun tmp => c1608 m p753 tmp)
  have n765 : ¬ m.v 41 ≤ m.v 53 := (fun tmp => c1616 m p753 tmp)
  have n767 : ¬ m.v 41 ≤ m.v 44 := (fun tmp => c1620 m p753 tmp)
  have n1138 : ¬ m.v 116 ≤ m.v 287 := (fun tmp => c288145 m tmp n1213)
  have n5746 : ¬ m.v 116 ≤ m.v 284 := (fun tmp => neg_trans tmp p7511 n1213)
  have n1178 : ¬ m.q 1025 = 1 := (fun tmp => c2534 m p1177 tmp)
  have n1185 : ¬ m.v 113 ≤ m.v 296 := (fun tmp => c2550 m p1177 tmp)
  have n1187 : ¬ m.v 116 ≤ m.v 134 := (fun tmp => c2554 m p1177 tmp)
  have p1270 : m.v 377 ≤ m.v 134 := Classical.byContradiction (fun tmp => neg_total n1271 tmp)
  have n5332 : ¬ m.v 134 ≤ m.v 284 := (fun tmp => c289619 m tmp n1271)
  have n5198 : ¬ m.v 134 ≤ m.v 287 := (fun tmp => c289623 m tmp n1271)
  have n5470 : ¬ m.v 125 ≤ m.v 284 := (fun tmp => c289166 m tmp n1273)
  have n5182 : ¬ m.v 125 ≤ m.v 296 := (fun tmp => c289185 m tmp n1273)
  have n3829 : ¬ m.v 31 ≤ m.v 377 := (fun tmp => c288405 m tmp n1275)
  have n3691 : ¬ m.v 32 ≤ m.v 377 := (fun tmp => c288436 m tmp n1275)
  have n5439 : ¬ m.v 112 ≤ m.v 377 := (fun tmp => c288628 m tmp n1275)
  have n5301 : ¬ m.v 113 ≤ m.v 377 := (fun tmp => c288665 m tmp n1275)
  have n5454 : ¬ m.v 122 ≤ m.v 287 := (fun tmp => c288714 m tmp n1275)
  have n5316 : ¬ m.v 122 ≤ m.v 296 := (fun tmp => c288729 m tmp n1275)
  have n7093 : ¬ m.v 112 ≤ m.v 134 := (fun tmp => c288613 m tmp n1279)
  have n7108 : ¬ m.v 113 ≤ m.v 125 := (fun tmp => c288646 m tmp n1281)
  have n3603 : ¬ m.v 35 ≤ m.v 386 := (fun tmp => neg_trans tmp p788 n702)
  have n613 : ¬ m.q 287 = 1 := (fun tmp => c1299 m tmp n616)
  have n3867 : ¬ m.v 44 = m.v 284 := (fun tmp => neg_eq_left tmp n3860)
  have n3577 : ¬ m.v 44 = m.v 296 := (fun tmp => neg_eq_left tmp n3572)
  have p3709 : m.v 305 ≤ m.v 42 := Classical.byContradiction (fun tmp => c298378 m p792 tmp)
  have n4136 : ¬ m.v 35 ≤ m.v 284 := (fun tmp => neg_trans tmp p7511 n698)
  have n660 : ¬ m.q 296 = 1 := (fun tmp => c1394 m p659 tmp)
  have n3722 : ¬ m.v 53 ≤ m.v 284 := (fun tmp => c284517 m tmp n757)
  have n3588 : ¬ m.v 53 ≤ m.v 287 := (fun tmp => c284521 m tmp n757)
  have n3844 : ¬ m.v 41 ≤ m.v 287 := (fun tmp => c283588 m tmp n761)
  have n7091 : ¬ m.v 31 ≤ m.v 53 := (fun tmp => c283434 m tmp n765)
  have n7106 : ¬ m.v 32 ≤ m.v 44 := (fun tmp => c283468 m tmp n767)
  have n1133 : ¬ m.q 1016 = 1 := (fun tmp => c2443 m tmp n1138)
  have n5753 : ¬ m.v 116 = m.v 284 := (fun tmp => neg_eq_left tmp n5746)
  have n4105 : ¬ m.v 31 ≤ m.v 296 := (fun tmp => c287383 m tmp n1185)
  have n5715 : ¬ m.v 112 ≤ m.v 296 := (fun tmp => c287584 m tmp n1185)
  have n5730 : ¬ m.v 113 ≤ m.v 287 := (fun tmp => c287662 m tmp n1185)
  have n5167 : ¬ m.v 116 ≤ m.v 377 := (fun tmp => neg_trans tmp p1270 n1187)
  have n5339 : ¬ m.v 134 = m.v 284 := (fun tmp => neg_eq_left tmp n5332)
  have n5203 : ¬ m.v 134 = m.v 287 := (fun tmp => neg_eq_left tmp n5198)
  have n5477 : ¬ m.v 125 = m.v 284 := (fun tmp => neg_eq_left tmp n5470)
  have n5187 : ¬ m.v 125 = m.v 296 := (fun tmp => neg_eq_left tmp n5182)
  have n3836 : ¬ m.v 31 = m.v 377 := (fun tmp => neg_eq_left tmp n3829)
  have n3698 : ¬ m.v 32 = m.v 377 := (fun tmp => neg_eq_left tmp n3691)
  have n4120 : ¬ m.v 32 ≤ m.v 287 := (fun tmp => c282646 m tmp n3691)
  have n5446 : ¬ m.v 112 = m.v 377 := (fun tmp => neg_eq_left tmp n5439)
  have n5308 : ¬ m.v 113 = m.v 377 := (fun tmp => neg_eq_left tmp n5301)
  have n5461 : ¬ m.v 122 = m.v 287 := (fun tmp => neg_eq_left tmp n5454)
  have n5323 : ¬ m.v 122 = m.v 296 := (fun tmp => neg_eq_left tmp n5316)
  have n7101 : ¬ m.v 112 = m.v 134 := (fun tmp => neg_eq_left tmp n7093)
  have n7116 : ¬ m.v 113 = m.v 125 := (fun tmp => neg_eq_left tmp n7108)
  have n3557 : ¬ m.v 35 ≤ m.v 377 := (fun tmp => c283164 m tmp n3603)
  have n3713 : ¬ m.v 41 = m.v 296 := (fun tmp => c9686 m tmp p3709)
  have n4143 : ¬ m.v 35 = m.v 284 := (fun tmp => neg_eq_left tmp n4136)
  have n3729 : ¬ m.v 53 = m.v 284 := (fun tmp => neg_eq_left tmp n3722)
  have n3593 : ¬ m.v 53 = m.v 287 := (fun tmp => neg_eq_left tmp n3588)
  have n3851 : ¬ m.v 41 = m.v 287 := (fun tmp => neg_eq_left tmp n3844)
  have n7090 : ¬ m.v 31 = m.v 53 := (fun tmp => neg_eq_left tmp n7091)
  have n7105 : ¬ m.v 32 = m.v 44 := (fun tmp => neg_eq_left tmp n7106)
  have n4112 : ¬ m.v 31 = m.v 296 := (fun tmp => neg_eq_left tmp n4105)
  have n5722 : ¬ m.v 112 = m.v 296 := (fun tmp => neg_eq_left tmp n5715)
  have n5737 : ¬ m.v 113 = m.v 287 := (fun tmp => neg_eq_left tmp n5730)
  have n5172 : ¬ m.v 116 = m.v 377 := (fun tmp => neg_eq_left tmp n5167)
  have n4127 : ¬ m.v 32 = m.v 287 := (fun tmp => neg_eq_left tmp n4120)
  have n3562 : ¬ m.v 35 = m.v 377 := (fun tmp => neg_eq_left tmp n3557)
  have p7132 : m.v 116 = m.v 122 := Classical.byContradiction (fun tmp => c277383 m n1133 n1178 n1268 n5172 n5187 n5203 n5308 n5323 n5339 n5446 n5461 n5477 n5722 n5737 n5753 n7101 n7116 tmp)
  have p7120 : m.v 35 = m.v 41 := Classical.byContradiction (fun tmp => c277358 m n613 n660 n754 n3562 n3577 n3593 n3698 n3713 n3729 n3836 n3851 n3867 n4112 n4127 n4143 n7090 n7105 tmp)
  exact c20120 m p7120 p7132

theorem c304768 (m : Model) : m.q 1115 = 1 → False := by
  intro p1298
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2799 m p786 p1298

theorem c304769 (m : Model) : ¬ 1 < m.q 1196 → False := by
  intro n833
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2804 m p786 n833

theorem c304770 (m : Model) : ¬ 1 < m.q 1124 → False := by
  intro n802
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2806 m p786 n802

theorem c304771 (m : Model) : m.v 386 ≤ m.v 143 → False := by
  intro p1300
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2807 m p786 p1300

theorem c304772 (m : Model) : m.v 386 ≤ m.v 125 → False := by
  intro p1302
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2811 m p786 p1302

theorem c304773 (m : Model) : m.v 386 ≤ m.v 123 → False := by
  intro p1304
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2815 m p786 p1304

theorem c304774 (m : Model) : m.v 143 ≤ m.v 125 → False := by
  intro p1306
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2819 m p786 p1306

theorem c304775 (m : Model) : m.v 143 ≤ m.v 123 → False := by
  intro p1308
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2823 m p786 p1308

theorem c304776 (m : Model) : m.v 125 ≤ m.v 123 → False := by
  intro p1310
  have p786 : 1 < m.q 1115 := Classical.byContradiction (fun tmp => c304766 m tmp)
  exact c2827 m p786 p1310

theorem c304778 (m : Model) : m.q 1196 = 1 → False := by
  intro p1343
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2897 m p833 p1343

theorem c304779 (m : Model) : ¬ 1 < m.q 1205 → False := by
  intro n848
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2902 m p833 n848

theorem c304780 (m : Model) : m.v 467 ≤ m.v 143 → False := by
  intro p1345
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2903 m p833 p1345

theorem c304781 (m : Model) : m.v 467 ≤ m.v 134 → False := by
  intro p1347
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2907 m p833 p1347

theorem c304782 (m : Model) : m.v 467 ≤ m.v 132 → False := by
  intro p1349
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2911 m p833 p1349

theorem c304783 (m : Model) : m.v 143 ≤ m.v 134 → False := by
  intro p1351
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2915 m p833 p1351

theorem c304784 (m : Model) : m.v 143 ≤ m.v 132 → False := by
  intro p1353
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2919 m p833 p1353

theorem c304785 (m : Model) : m.v 134 ≤ m.v 132 → False := by
  intro p1355
  have p833 : 1 < m.q 1196 := Classical.byContradiction (fun tmp => c304769 m tmp)
  exact c2923 m p833 p1355

theorem c304787 (m : Model) : m.q 1124 = 1 → False := by
  intro p1313
  have p802 : 1 < m.q 1124 := Classical.byContradiction (fun tmp => c304770 m tmp)
  exact c2833 m p802 p1313

theorem c304788 (m : Model) : m.v 395 ≤ m.v 152 → False := by
  intro p1315
  have p802 : 1 < m.q 1124 := Classical.byContradiction (fun tmp => c304770 m tmp)
  exact c2839 m p802 p1315

theorem c304790 (m : Model) : m.v 395 ≤ m.v 124 → False := by
  intro p1319
  have p802 : 1 < m.q 1124 := Classical.byContradiction (fun tmp => c304770 m tmp)
  exact c2847 m p802 p1319

theorem c304791 (m : Model) : m.v 152 ≤ m.v 125 → False := by
  intro p1321
  have p802 : 1 < m.q 1124 := Classical.byContradiction (fun tmp => c304770 m tmp)
  exact c2851 m p802 p1321

theorem c304793 (m : Model) : m.v 125 ≤ m.v 124 → False := by
  intro p1325
  have p802 : 1 < m.q 1124 := Classical.byContradiction (fun tmp => c304770 m tmp)
  exact c2859 m p802 p1325

theorem c304794 (m : Model) : ¬ m.v 143 ≤ m.v 386 → False := by
  intro n1301
  have n1300 : ¬ m.v 386 ≤ m.v 143 := (fun tmp => c304771 m tmp)
  exact neg_total n1301 n1300

theorem c304795 (m : Model) : m.v 395 ≤ m.v 143 → False := by
  intro p5781
  have n1300 : ¬ m.v 386 ≤ m.v 143 := (fun tmp => c304771 m tmp)
  exact c301569 m p5781 n1300

theorem c304796 (m : Model) : m.v 476 ≤ m.v 143 → False := by
  intro p5919
  have n1300 : ¬ m.v 386 ≤ m.v 143 := (fun tmp => c304771 m tmp)
  exact c301643 m p5919 n1300

theorem c304797 (m : Model) : m.v 557 ≤ m.v 143 → False := by
  intro p1377
  have n1300 : ¬ m.v 386 ≤ m.v 143 := (fun tmp => c304771 m tmp)
  exact c301679 m p1377 n1300

theorem c304798 (m : Model) : ¬ m.v 125 ≤ m.v 386 → False := by
  intro n1303
  have n1302 : ¬ m.v 386 ≤ m.v 125 := (fun tmp => c304772 m tmp)
  exact neg_total n1303 n1302

theorem c304799 (m : Model) : m.v 467 ≤ m.v 125 → False := by
  intro p5628
  have n1302 : ¬ m.v 386 ≤ m.v 125 := (fun tmp => c304772 m tmp)
  exact c301606 m p5628 n1302

theorem c304800 (m : Model) : m.v 476 ≤ m.v 125 → False := by
  intro p5674
  have n1302 : ¬ m.v 386 ≤ m.v 125 := (fun tmp => c304772 m tmp)
  exact c301639 m p5674 n1302

theorem c304801 (m : Model) : m.v 557 ≤ m.v 125 → False := by
  intro p5766
  have n1302 : ¬ m.v 386 ≤ m.v 125 := (fun tmp => c304772 m tmp)
  exact c301675 m p5766 n1302

theorem c304803 (m : Model) : m.v 395 ≤ m.v 123 → False := by
  intro p6040
  have n1304 : ¬ m.v 386 ≤ m.v 123 := (fun tmp => c304773 m tmp)
  exact c301564 m p6040 n1304

theorem c304804 (m : Model) : m.v 467 ≤ m.v 123 → False := by
  intro p5718
  have n1304 : ¬ m.v 386 ≤ m.v 123 := (fun tmp => c304773 m tmp)
  exact c301605 m p5718 n1304

theorem c304805 (m : Model) : m.v 557 ≤ m.v 123 → False := by
  intro p5858
  have n1304 : ¬ m.v 386 ≤ m.v 123 := (fun tmp => c304773 m tmp)
  exact c301673 m p5858 n1304

theorem c304806 (m : Model) : ¬ m.v 125 ≤ m.v 143 → False := by
  intro n1307
  have n1306 : ¬ m.v 143 ≤ m.v 125 := (fun tmp => c304774 m tmp)
  exact neg_total n1307 n1306

theorem c304807 (m : Model) : ¬ m.v 123 ≤ m.v 143 → False := by
  intro n1309
  have n1308 : ¬ m.v 143 ≤ m.v 123 := (fun tmp => c304775 m tmp)
  exact neg_total n1309 n1308

theorem c304808 (m : Model) : ¬ m.v 123 ≤ m.v 125 → False := by
  intro n1311
  have n1310 : ¬ m.v 125 ≤ m.v 123 := (fun tmp => c304776 m tmp)
  exact neg_total n1311 n1310

theorem c304810 (m : Model) : m.q 1205 = 1 → False := by
  intro p1358
  have p848 : 1 < m.q 1205 := Classical.byContradiction (fun tmp => c304779 m tmp)
  exact c2929 m p848 p1358

theorem c304811 (m : Model) : ¬ 1 < m.q 1286 → False := by
  intro n864
  have p848 : 1 < m.q 1205 := Classical.byContradiction (fun tmp => c304779 m tmp)
  exact c2934 m p848 n864

theorem c304815 (m : Model) : m.v 152 ≤ m.v 134 → False := by
  intro p1366
  have p848 : 1 < m.q 1205 := Classical.byContradiction (fun tmp => c304779 m tmp)
  exact c2947 m p848 p1366

theorem c304817 (m : Model) : m.v 134 ≤ m.v 133 → False := by
  intro p1370
  have p848 : 1 < m.q 1205 := Classical.byContradiction (fun tmp => c304779 m tmp)
  exact c2955 m p848 p1370

theorem c304818 (m : Model) : ¬ m.v 143 ≤ m.v 467 → False := by
  intro n1346
  have n1345 : ¬ m.v 467 ≤ m.v 143 := (fun tmp => c304780 m tmp)
  exact neg_total n1346 n1345

theorem c304819 (m : Model) : m.v 467 ≤ m.v 133 → False := by
  intro p6057
  have n1345 : ¬ m.v 467 ≤ m.v 143 := (fun tmp => c304780 m tmp)
  have p7660 : m.v 133 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304765 m tmp)
  exact neg_trans p6057 p7660 n1345

theorem c304821 (m : Model) : m.v 557 ≤ m.v 134 → False := by
  intro p5904
  have n1347 : ¬ m.v 467 ≤ m.v 134 := (fun tmp => c304781 m tmp)
  exact c303266 m p5904 n1347

theorem c304823 (m : Model) : m.v 476 ≤ m.v 132 → False := by
  intro p6042
  have n1349 : ¬ m.v 467 ≤ m.v 132 := (fun tmp => c304782 m tmp)
  exact c303228 m p6042 n1349

theorem c304824 (m : Model) : m.v 557 ≤ m.v 132 → False := by
  intro p5996
  have n1349 : ¬ m.v 467 ≤ m.v 132 := (fun tmp => c304782 m tmp)
  exact c303264 m p5996 n1349

theorem c304825 (m : Model) : ¬ m.v 134 ≤ m.v 143 → False := by
  intro n1352
  have n1351 : ¬ m.v 143 ≤ m.v 134 := (fun tmp => c304783 m tmp)
  exact neg_total n1352 n1351

theorem c304826 (m : Model) : ¬ m.v 132 ≤ m.v 143 → False := by
  intro n1354
  have n1353 : ¬ m.v 143 ≤ m.v 132 := (fun tmp => c304784 m tmp)
  exact neg_total n1354 n1353

theorem c304827 (m : Model) : ¬ m.v 132 ≤ m.v 134 → False := by
  intro n1356
  have n1355 : ¬ m.v 134 ≤ m.v 132 := (fun tmp => c304785 m tmp)
  exact neg_total n1356 n1355

theorem c304828 (m : Model) : ¬ m.v 152 ≤ m.v 395 → False := by
  intro n1316
  have n1315 : ¬ m.v 395 ≤ m.v 152 := (fun tmp => c304788 m tmp)
  exact neg_total n1316 n1315

theorem c304832 (m : Model) : m.v 476 ≤ m.v 124 → False := by
  intro p5720
  have n1319 : ¬ m.v 395 ≤ m.v 124 := (fun tmp => c304790 m tmp)
  exact c302203 m p5720 n1319

theorem c304833 (m : Model) : m.v 557 ≤ m.v 124 → False := by
  intro p5812
  have n1319 : ¬ m.v 395 ≤ m.v 124 := (fun tmp => c304790 m tmp)
  exact c302240 m p5812 n1319

theorem c304834 (m : Model) : ¬ m.v 125 ≤ m.v 152 → False := by
  intro n1322
  have n1321 : ¬ m.v 152 ≤ m.v 125 := (fun tmp => c304791 m tmp)
  exact neg_total n1322 n1321

theorem c304837 (m : Model) : m.v 386 ≤ m.v 132 → False := by
  intro p5733
  have p1301 : m.v 143 ≤ m.v 386 := Classical.byContradiction (fun tmp => c304794 m tmp)
  have n1353 : ¬ m.v 143 ≤ m.v 132 := (fun tmp => c304784 m tmp)
  exact neg_trans p1301 p5733 n1353

theorem c304838 (m : Model) : m.v 386 ≤ m.v 134 → False := by
  intro p5643
  have p1301 : m.v 143 ≤ m.v 386 := Classical.byContradiction (fun tmp => c304794 m tmp)
  have n1351 : ¬ m.v 143 ≤ m.v 134 := (fun tmp => c304783 m tmp)
  exact neg_trans p1301 p5643 n1351

theorem c304840 (m : Model) : ¬ m.v 143 ≤ m.v 476 → False := by
  intro n5918
  have p1301 : m.v 143 ≤ m.v 386 := Classical.byContradiction (fun tmp => c304794 m tmp)
  have p7482 : m.v 386 ≤ m.v 476 := Classical.byContradiction (fun tmp => c301582 m tmp)
  exact neg_trans p1301 p7482 n5918

theorem c304842 (m : Model) : m.v 143 = m.v 395 → False := by
  intro p5785
  have n5781 : ¬ m.v 395 ≤ m.v 143 := (fun tmp => c304795 m tmp)
  exact neg_eq_right p5785 n5781

theorem c304843 (m : Model) : m.v 395 ≤ m.v 133 → False := by
  intro p5735
  have n5781 : ¬ m.v 395 ≤ m.v 143 := (fun tmp => c304795 m tmp)
  have p7660 : m.v 133 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304765 m tmp)
  exact neg_trans p5735 p7660 n5781

theorem c304844 (m : Model) : m.v 143 = m.v 476 → False := by
  intro p5923
  have n5919 : ¬ m.v 476 ≤ m.v 143 := (fun tmp => c304796 m tmp)
  exact neg_eq_right p5923 n5919

theorem c304845 (m : Model) : m.q 1286 = 1 → False := by
  intro p1373
  have n1377 : ¬ m.v 557 ≤ m.v 143 := (fun tmp => c304797 m tmp)
  exact c2972 m p1373 n1377

theorem c304846 (m : Model) : m.v 557 ≤ m.v 133 → False := by
  intro p5950
  have n1377 : ¬ m.v 557 ≤ m.v 143 := (fun tmp => c304797 m tmp)
  have p7660 : m.v 133 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304765 m tmp)
  exact neg_trans p5950 p7660 n1377

theorem c304847 (m : Model) : m.v 386 ≤ m.v 124 → False := by
  intro p6055
  have p1303 : m.v 125 ≤ m.v 386 := Classical.byContradiction (fun tmp => c304798 m tmp)
  have n1325 : ¬ m.v 125 ≤ m.v 124 := (fun tmp => c304793 m tmp)
  exact neg_trans p1303 p6055 n1325

theorem c304851 (m : Model) : m.v 125 = m.v 467 → False := by
  intro p5632
  have n5628 : ¬ m.v 467 ≤ m.v 125 := (fun tmp => c304799 m tmp)
  exact neg_eq_right p5632 n5628

theorem c304852 (m : Model) : m.v 125 = m.v 476 → False := by
  intro p5678
  have n5674 : ¬ m.v 476 ≤ m.v 125 := (fun tmp => c304800 m tmp)
  exact neg_eq_right p5678 n5674

theorem c304853 (m : Model) : m.v 125 = m.v 557 → False := by
  intro p5770
  have n5766 : ¬ m.v 557 ≤ m.v 125 := (fun tmp => c304801 m tmp)
  exact neg_eq_right p5770 n5766

theorem c304857 (m : Model) : m.v 123 = m.v 395 → False := by
  intro p6045
  have n6040 : ¬ m.v 395 ≤ m.v 123 := (fun tmp => c304803 m tmp)
  exact neg_eq_right p6045 n6040

theorem c304858 (m : Model) : m.v 123 = m.v 467 → False := by
  intro p5723
  have n5718 : ¬ m.v 467 ≤ m.v 123 := (fun tmp => c304804 m tmp)
  exact neg_eq_right p5723 n5718

theorem c304859 (m : Model) : m.v 123 = m.v 557 → False := by
  intro p5862
  have n5858 : ¬ m.v 557 ≤ m.v 123 := (fun tmp => c304805 m tmp)
  exact neg_eq_right p5862 n5858

theorem c304860 (m : Model) : m.v 143 ≤ m.v 124 → False := by
  intro p7615
  have p1307 : m.v 125 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304806 m tmp)
  have n1325 : ¬ m.v 125 ≤ m.v 124 := (fun tmp => c304793 m tmp)
  exact neg_trans p1307 p7615 n1325

theorem c304861 (m : Model) : m.v 152 ≤ m.v 123 → False := by
  intro p7600
  have p1311 : m.v 123 ≤ m.v 125 := Classical.byContradiction (fun tmp => c304808 m tmp)
  have n1321 : ¬ m.v 152 ≤ m.v 125 := (fun tmp => c304791 m tmp)
  exact neg_trans p7600 p1311 n1321

theorem c304864 (m : Model) : m.v 152 ≤ m.v 143 → False := by
  intro p1381
  have p864 : 1 < m.q 1286 := Classical.byContradiction (fun tmp => c304811 m tmp)
  exact c2977 m p864 p1381

theorem c304865 (m : Model) : m.v 152 ≤ m.v 142 → False := by
  intro p1383
  have p864 : 1 < m.q 1286 := Classical.byContradiction (fun tmp => c304811 m tmp)
  exact c2981 m p864 p1383

theorem c304869 (m : Model) : ¬ m.v 134 ≤ m.v 152 → False := by
  intro n1367
  have n1366 : ¬ m.v 152 ≤ m.v 134 := (fun tmp => c304815 m tmp)
  exact neg_total n1367 n1366

theorem c304871 (m : Model) : ¬ m.v 133 ≤ m.v 134 → False := by
  intro n1371
  have n1370 : ¬ m.v 134 ≤ m.v 133 := (fun tmp => c304817 m tmp)
  exact neg_total n1371 n1370

theorem c304873 (m : Model) : m.v 133 = m.v 467 → False := by
  intro p6061
  have n6057 : ¬ m.v 467 ≤ m.v 133 := (fun tmp => c304819 m tmp)
  exact neg_eq_right p6061 n6057

theorem c304875 (m : Model) : m.v 134 = m.v 557 → False := by
  intro p5908
  have n5904 : ¬ m.v 557 ≤ m.v 134 := (fun tmp => c304821 m tmp)
  exact neg_eq_right p5908 n5904

theorem c304878 (m : Model) : m.v 132 = m.v 476 → False := by
  intro p6046
  have n6042 : ¬ m.v 476 ≤ m.v 132 := (fun tmp => c304823 m tmp)
  exact neg_eq_right p6046 n6042

theorem c304879 (m : Model) : m.v 132 = m.v 557 → False := by
  intro p6000
  have n5996 : ¬ m.v 557 ≤ m.v 132 := (fun tmp => c304824 m tmp)
  exact neg_eq_right p6000 n5996

theorem c304881 (m : Model) : m.v 395 ≤ m.v 134 → False := by
  intro p5689
  have p1352 : m.v 134 ≤ m.v 143 := Classical.byContradiction (fun tmp => c304825 m tmp)
  have n5781 : ¬ m.v 395 ≤ m.v 143 := (fun tmp => c304795 m tmp)
  exact neg_trans p5689 p1352 n5781

theorem c304883 (m : Model) : m.v 152 ≤ m.v 132 → False := by
  intro p7646
  have p1356 : m.v 132 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304827 m tmp)
  have n1366 : ¬ m.v 152 ≤ m.v 134 := (fun tmp => c304815 m tmp)
  exact neg_trans p7646 p1356 n1366

theorem c304884 (m : Model) : m.v 395 ≤ m.v 142 → False := by
  intro p5827
  have p1316 : m.v 152 ≤ m.v 395 := Classical.byContradiction (fun tmp => c304828 m tmp)
  have n1383 : ¬ m.v 152 ≤ m.v 142 := (fun tmp => c304865 m tmp)
  exact neg_trans p1316 p5827 n1383

theorem c304888 (m : Model) : m.v 124 = m.v 476 → False := by
  intro p5724
  have n5720 : ¬ m.v 476 ≤ m.v 124 := (fun tmp => c304832 m tmp)
  exact neg_eq_right p5724 n5720

theorem c304889 (m : Model) : m.v 124 = m.v 557 → False := by
  intro p5816
  have n5812 : ¬ m.v 557 ≤ m.v 124 := (fun tmp => c304833 m tmp)
  exact neg_eq_right p5816 n5812

theorem c304893 (m : Model) : m.v 132 = m.v 386 → False := by
  intro p5738
  have n5733 : ¬ m.v 386 ≤ m.v 132 := (fun tmp => c304837 m tmp)
  exact neg_eq_right p5738 n5733

theorem c304894 (m : Model) : m.v 134 = m.v 386 → False := by
  intro p5647
  have n5643 : ¬ m.v 386 ≤ m.v 134 := (fun tmp => c304838 m tmp)
  exact neg_eq_right p5647 n5643

theorem c304898 (m : Model) : m.v 133 = m.v 395 → False := by
  intro p5739
  have n5735 : ¬ m.v 395 ≤ m.v 133 := (fun tmp => c304843 m tmp)
  exact neg_eq_right p5739 n5735

theorem c304899 (m : Model) : m.v 133 = m.v 557 → False := by
  intro p5954
  have n5950 : ¬ m.v 557 ≤ m.v 133 := (fun tmp => c304846 m tmp)
  exact neg_eq_right p5954 n5950

theorem c304900 (m : Model) : m.v 124 = m.v 386 → False := by
  intro p6060
  have n6055 : ¬ m.v 386 ≤ m.v 124 := (fun tmp => c304847 m tmp)
  exact neg_eq_right p6060 n6055

theorem c304901 (m : Model) : m.v 124 = m.v 143 → False := by
  intro p7622
  have n7615 : ¬ m.v 143 ≤ m.v 124 := (fun tmp => c304860 m tmp)
  exact neg_eq_right p7622 n7615

theorem c304902 (m : Model) : m.v 123 = m.v 152 → False := by
  intro p7607
  have n7600 : ¬ m.v 152 ≤ m.v 123 := (fun tmp => c304861 m tmp)
  exact neg_eq_right p7607 n7600

theorem c304904 (m : Model) : ¬ m.v 143 ≤ m.v 152 → False := by
  intro n1382
  have n1381 : ¬ m.v 152 ≤ m.v 143 := (fun tmp => c304864 m tmp)
  exact neg_total n1382 n1381

theorem c304906 (m : Model) : ¬ m.v 132 ≤ m.v 152 → False := by
  intro n7645
  have p1367 : m.v 134 ≤ m.v 152 := Classical.byContradiction (fun tmp => c304869 m tmp)
  have p1356 : m.v 132 ≤ m.v 134 := Classical.byContradiction (fun tmp => c304827 m tmp)
  exact neg_trans p1356 p1367 n7645

theorem c304907 (m : Model) : m.v 134 = m.v 395 → False := by
  intro p5693
  have n5689 : ¬ m.v 395 ≤ m.v 134 := (fun tmp => c304881 m tmp)
  exact neg_eq_right p5693 n5689

theorem c304908 (m : Model) : m.v 132 = m.v 152 → False := by
  intro p7653
  have n7646 : ¬ m.v 152 ≤ m.v 132 := (fun tmp => c304883 m tmp)
  exact neg_eq_right p7653 n7646

theorem c304909 (m : Model) : m.v 142 = m.v 395 → False := by
  intro p5831
  have n5827 : ¬ m.v 395 ≤ m.v 142 := (fun tmp => c304884 m tmp)
  exact neg_eq_right p5831 n5827

theorem c304920 (m : Model) : ¬ m.v 206 ≤ m.v 375 → ¬ m.v 224 = m.v 377 → ¬ m.q 1833 = 1 → ¬ m.v 206 = m.v 213 → ¬ m.v 204 = m.v 215 → ¬ m.v 204 = m.v 377 → False := by
  intro n6898 n6583 n1528 n7547 n7531 n6888
  have p1597 : m.v 206 ≤ m.v 224 := Classical.byContradiction (fun tmp => c304657 m tmp)
  have p1567 : m.v 206 ≤ m.v 215 := Classical.byContradiction (fun tmp => c304591 m tmp)
  have n7516 : ¬ m.v 203 = m.v 224 := (fun tmp => c304749 m tmp)
  have n6873 : ¬ m.v 203 = m.v 386 := (fun tmp => c304629 m tmp)
  have n6750 : ¬ m.v 213 = m.v 377 := (fun tmp => c304740 m tmp)
  have n6735 : ¬ m.v 203 = m.v 467 := (fun tmp => c304632 m tmp)
  have n6658 : ¬ m.v 213 = m.v 386 := (fun tmp => c304742 m tmp)
  have n6643 : ¬ m.v 204 = m.v 467 := (fun tmp => c304678 m tmp)
  have n1558 : ¬ m.q 1835 = 1 := (fun tmp => c304514 m tmp)
  have n6567 : ¬ m.v 215 = m.v 386 := (fun tmp => c304689 m tmp)
  have n6552 : ¬ m.v 206 = m.v 467 := (fun tmp => c304696 m tmp)
  have n1633 : ¬ m.q 1925 = 1 := (fun tmp => c304636 m tmp)
  have n1588 : ¬ m.q 1844 = 1 := (fun tmp => c304555 m tmp)
  have n6904 : ¬ m.v 206 = m.v 375 := (fun tmp => neg_eq_left tmp n6898)
  have n6668 : ¬ m.v 224 ≤ m.v 375 := (fun tmp => neg_trans p1597 tmp n6898)
  have n6760 : ¬ m.v 215 ≤ m.v 375 := (fun tmp => neg_trans p1567 tmp n6898)
  have n6674 : ¬ m.v 224 = m.v 375 := (fun tmp => neg_eq_left tmp n6668)
  have n6766 : ¬ m.v 215 = m.v 375 := (fun tmp => neg_eq_left tmp n6760)
  exact c277406 m n1528 n1558 n1588 n1633 n6552 n6567 n6583 n6643 n6658 n6674 n6735 n6750 n6766 n6873 n6888 n6904 n7516 n7531 n7547

theorem c304924 (m : Model) : ¬ m.v 41 ≤ m.v 24 → 1 < m.q 2562 → False := by
  intro n6570 p1529
  have n1689 : ¬ m.v 285 ≤ m.v 284 := (fun tmp => c3655 m p1529 tmp)
  have p1690 : m.v 284 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1689)
  have n1687 : ¬ m.v 294 ≤ m.v 284 := (fun tmp => c3651 m p1529 tmp)
  have p1688 : m.v 284 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1687)
  have n1685 : ¬ m.v 294 ≤ m.v 285 := (fun tmp => c3647 m p1529 tmp)
  have p1686 : m.v 285 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1685)
  have n1679 : ¬ m.v 375 ≤ m.v 294 := (fun tmp => c3635 m p1529 tmp)
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_total tmp n1679)
  have n1678 : ¬ m.q 2562 = 1 := (fun tmp => c3631 m p1529 tmp)
  have p6569 : m.v 24 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_total tmp n6570)
  have n376 : ¬ m.v 21 ≤ m.v 24 := (fun tmp => c283316 m tmp n6570)
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c283346 m tmp n6570)
  have n486 : ¬ m.v 23 ≤ m.v 24 := (fun tmp => c283382 m tmp n6570)
  have p375 : m.v 24 ≤ m.v 21 := Classical.byContradiction (fun tmp => c281419 m p6569 tmp)
  have p437 : m.v 24 ≤ m.v 22 := Classical.byContradiction (fun tmp => c281420 m p6569 tmp)
  have p485 : m.v 24 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281421 m p6569 tmp)
  have p6155 : m.v 24 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281422 m p6569 tmp)
  have p6293 : m.v 24 ≤ m.v 32 := Classical.byContradiction (fun tmp => c281423 m p6569 tmp)
  have n363 : ¬ m.q 195 = 1 := (fun tmp => c777 m tmp n376)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c913 m tmp n438)
  have n472 : ¬ m.q 213 = 1 := (fun tmp => c1017 m tmp n486)
  have n130 : ¬ 1 < m.q 195 := (fun tmp => c775 m tmp p375)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c911 m tmp p437)
  have n241 : ¬ 1 < m.q 213 := (fun tmp => c1015 m tmp p485)
  have p362 : m.q 195 < 1 := Classical.byContradiction (fun tmp => c745 m n130 tmp n363)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c879 m n193 tmp n424)
  have p471 : m.q 213 < 1 := Classical.byContradiction (fun tmp => c985 m n241 tmp n472)
  have n372 : ¬ m.v 24 ≤ m.v 33 := (fun tmp => c768 m p362 tmp)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n482 : ¬ m.v 24 ≤ m.v 51 := (fun tmp => c1008 m p471 tmp)
  have p371 : m.v 33 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n372 tmp)
  have n7030 : ¬ m.v 41 ≤ m.v 33 := (fun tmp => neg_trans p6569 tmp n372)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => neg_trans p6155 tmp n372)
  have n642 : ¬ m.v 32 ≤ m.v 33 := (fun tmp => neg_trans p6293 tmp n372)
  have p433 : m.v 42 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n434 tmp)
  have n737 : ¬ m.v 41 ≤ m.v 42 := (fun tmp => neg_trans p6569 tmp n434)
  have n7014 : ¬ m.v 32 ≤ m.v 42 := (fun tmp => neg_trans p6293 tmp n434)
  have p481 : m.v 51 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n482 tmp)
  have n6999 : ¬ m.v 31 ≤ m.v 51 := (fun tmp => neg_trans p6155 tmp n482)
  have p595 : m.v 33 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p371 p6155 tmp)
  have p641 : m.v 33 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p371 p6293 tmp)
  have n7028 : ¬ m.v 33 = m.v 41 := (fun tmp => neg_eq_right tmp n7030)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1253 m tmp n596)
  have n628 : ¬ m.q 294 = 1 := (fun tmp => c1353 m tmp n642)
  have p736 : m.v 42 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_trans p433 p6569 tmp)
  have p7015 : m.v 42 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p433 p6293 tmp)
  have n724 : ¬ m.q 375 = 1 := (fun tmp => c1555 m tmp n737)
  have n7013 : ¬ m.v 32 = m.v 42 := (fun tmp => neg_eq_left tmp n7014)
  have p7000 : m.v 51 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p481 p6155 tmp)
  have p639 : m.v 51 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p481 p6293 tmp)
  have p734 : m.v 51 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_trans p481 p6569 tmp)
  have n6998 : ¬ m.v 31 = m.v 51 := (fun tmp => neg_eq_left tmp n6999)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1251 m tmp p595)
  have n474 : ¬ 1 < m.q 294 := (fun tmp => c1351 m tmp p641)
  have n630 : ¬ 1 < m.q 375 := (fun tmp => c1553 m tmp p736)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1221 m n426 tmp n583)
  have p627 : m.q 294 < 1 := Classical.byContradiction (fun tmp => c1321 m n474 tmp n628)
  have p723 : m.q 375 < 1 := Classical.byContradiction (fun tmp => c1525 m n630 tmp n724)
  have n586 : ¬ m.v 42 ≤ m.v 285 := (fun tmp => c1232 m p582 tmp)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have n632 : ¬ m.v 51 ≤ m.v 294 := (fun tmp => c1332 m p627 tmp)
  have n727 : ¬ m.v 51 ≤ m.v 375 := (fun tmp => c1534 m p723 tmp)
  have n729 : ¬ m.v 42 ≤ m.v 375 := (fun tmp => c1538 m p723 tmp)
  have n3752 : ¬ m.v 41 ≤ m.v 285 := (fun tmp => neg_trans p736 tmp n586)
  have n4028 : ¬ m.v 32 ≤ m.v 285 := (fun tmp => neg_trans p7015 tmp n586)
  have n3768 : ¬ m.v 42 ≤ m.v 284 := (fun tmp => neg_trans tmp p1690 n586)
  have n4044 : ¬ m.v 33 ≤ m.v 284 := (fun tmp => neg_trans tmp p1690 n588)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n4013 : ¬ m.v 31 ≤ m.v 294 := (fun tmp => neg_trans p7000 tmp n632)
  have n3614 : ¬ m.v 41 ≤ m.v 294 := (fun tmp => neg_trans p734 tmp n632)
  have n3584 : ¬ m.v 51 ≤ m.v 285 := (fun tmp => neg_trans tmp p1686 n632)
  have n3630 : ¬ m.v 51 ≤ m.v 284 := (fun tmp => neg_trans tmp p1688 n632)
  have n3599 : ¬ m.v 32 ≤ m.v 375 := (fun tmp => neg_trans p639 tmp n727)
  have n3737 : ¬ m.v 31 ≤ m.v 375 := (fun tmp => neg_trans p7000 tmp n727)
  have n3568 : ¬ m.v 42 ≤ m.v 294 := (fun tmp => neg_trans tmp p1680 n729)
  have n3759 : ¬ m.v 41 = m.v 285 := (fun tmp => neg_eq_left tmp n3752)
  have n4035 : ¬ m.v 32 = m.v 285 := (fun tmp => neg_eq_left tmp n4028)
  have n3775 : ¬ m.v 42 = m.v 284 := (fun tmp => neg_eq_left tmp n3768)
  have n4051 : ¬ m.v 33 = m.v 284 := (fun tmp => neg_eq_left tmp n4044)
  have n3553 : ¬ m.v 33 ≤ m.v 375 := (fun tmp => neg_trans p591 tmp n729)
  have n4020 : ¬ m.v 31 = m.v 294 := (fun tmp => neg_eq_left tmp n4013)
  have n3621 : ¬ m.v 41 = m.v 294 := (fun tmp => neg_eq_left tmp n3614)
  have n3591 : ¬ m.v 51 = m.v 285 := (fun tmp => neg_eq_left tmp n3584)
  have n3637 : ¬ m.v 51 = m.v 284 := (fun tmp => neg_eq_left tmp n3630)
  have n3606 : ¬ m.v 32 = m.v 375 := (fun tmp => neg_eq_left tmp n3599)
  have n3744 : ¬ m.v 31 = m.v 375 := (fun tmp => neg_eq_left tmp n3737)
  have n3575 : ¬ m.v 42 = m.v 294 := (fun tmp => neg_eq_left tmp n3568)
  have n3560 : ¬ m.v 33 = m.v 375 := (fun tmp => neg_eq_left tmp n3553)
  exact c277356 m n583 n628 n724 n1678 n3560 n3575 n3591 n3606 n3621 n3637 n3744 n3759 n3775 n4020 n4035 n4051 n6998 n7013 n7028

theorem c304925 (m : Model) : m.v 24 ≤ m.v 41 → 1 < m.q 2562 → False := by
  intro p6569 p1529
  have n6079 : ¬ m.v 21 ≤ m.v 41 := (fun tmp => c280013 m tmp)
  have n1689 : ¬ m.v 285 ≤ m.v 284 := (fun tmp => c3655 m p1529 tmp)
  have p1690 : m.v 284 ≤ m.v 285 := Classical.byContradiction (fun tmp => neg_total tmp n1689)
  have n1687 : ¬ m.v 294 ≤ m.v 284 := (fun tmp => c3651 m p1529 tmp)
  have p1688 : m.v 284 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1687)
  have n1685 : ¬ m.v 294 ≤ m.v 285 := (fun tmp => c3647 m p1529 tmp)
  have p1686 : m.v 285 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1685)
  have n1679 : ¬ m.v 375 ≤ m.v 294 := (fun tmp => c3635 m p1529 tmp)
  have p1680 : m.v 294 ≤ m.v 375 := Classical.byContradiction (fun tmp => neg_total tmp n1679)
  have n1678 : ¬ m.q 2562 = 1 := (fun tmp => c3631 m p1529 tmp)
  have n376 : ¬ m.v 21 ≤ m.v 24 := (fun tmp => neg_trans tmp p6569 n6079)
  have n438 : ¬ m.v 22 ≤ m.v 24 := (fun tmp => c280543 m tmp p6569)
  have n486 : ¬ m.v 23 ≤ m.v 24 := (fun tmp => c281122 m tmp p6569)
  have p375 : m.v 24 ≤ m.v 21 := Classical.byContradiction (fun tmp => c281419 m p6569 tmp)
  have p437 : m.v 24 ≤ m.v 22 := Classical.byContradiction (fun tmp => c281420 m p6569 tmp)
  have p485 : m.v 24 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281421 m p6569 tmp)
  have p6155 : m.v 24 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281422 m p6569 tmp)
  have p6293 : m.v 24 ≤ m.v 32 := Classical.byContradiction (fun tmp => c281423 m p6569 tmp)
  have n363 : ¬ m.q 195 = 1 := (fun tmp => c777 m tmp n376)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c913 m tmp n438)
  have n472 : ¬ m.q 213 = 1 := (fun tmp => c1017 m tmp n486)
  have n130 : ¬ 1 < m.q 195 := (fun tmp => c775 m tmp p375)
  have n193 : ¬ 1 < m.q 204 := (fun tmp => c911 m tmp p437)
  have n241 : ¬ 1 < m.q 213 := (fun tmp => c1015 m tmp p485)
  have p362 : m.q 195 < 1 := Classical.byContradiction (fun tmp => c745 m n130 tmp n363)
  have p423 : m.q 204 < 1 := Classical.byContradiction (fun tmp => c879 m n193 tmp n424)
  have p471 : m.q 213 < 1 := Classical.byContradiction (fun tmp => c985 m n241 tmp n472)
  have n372 : ¬ m.v 24 ≤ m.v 33 := (fun tmp => c768 m p362 tmp)
  have n434 : ¬ m.v 24 ≤ m.v 42 := (fun tmp => c904 m p423 tmp)
  have n482 : ¬ m.v 24 ≤ m.v 51 := (fun tmp => c1008 m p471 tmp)
  have p371 : m.v 33 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n372 tmp)
  have n7030 : ¬ m.v 41 ≤ m.v 33 := (fun tmp => neg_trans p6569 tmp n372)
  have n596 : ¬ m.v 31 ≤ m.v 33 := (fun tmp => neg_trans p6155 tmp n372)
  have n642 : ¬ m.v 32 ≤ m.v 33 := (fun tmp => neg_trans p6293 tmp n372)
  have p433 : m.v 42 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n434 tmp)
  have n737 : ¬ m.v 41 ≤ m.v 42 := (fun tmp => neg_trans p6569 tmp n434)
  have n7014 : ¬ m.v 32 ≤ m.v 42 := (fun tmp => neg_trans p6293 tmp n434)
  have p481 : m.v 51 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_total n482 tmp)
  have n6999 : ¬ m.v 31 ≤ m.v 51 := (fun tmp => neg_trans p6155 tmp n482)
  have p595 : m.v 33 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p371 p6155 tmp)
  have p641 : m.v 33 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p371 p6293 tmp)
  have n7028 : ¬ m.v 33 = m.v 41 := (fun tmp => neg_eq_right tmp n7030)
  have n583 : ¬ m.q 285 = 1 := (fun tmp => c1253 m tmp n596)
  have n628 : ¬ m.q 294 = 1 := (fun tmp => c1353 m tmp n642)
  have p736 : m.v 42 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_trans p433 p6569 tmp)
  have p7015 : m.v 42 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p433 p6293 tmp)
  have n724 : ¬ m.q 375 = 1 := (fun tmp => c1555 m tmp n737)
  have n7013 : ¬ m.v 32 = m.v 42 := (fun tmp => neg_eq_left tmp n7014)
  have p7000 : m.v 51 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p481 p6155 tmp)
  have p639 : m.v 51 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p481 p6293 tmp)
  have p734 : m.v 51 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_trans p481 p6569 tmp)
  have n6998 : ¬ m.v 31 = m.v 51 := (fun tmp => neg_eq_left tmp n6999)
  have n426 : ¬ 1 < m.q 285 := (fun tmp => c1251 m tmp p595)
  have n474 : ¬ 1 < m.q 294 := (fun tmp => c1351 m tmp p641)
  have n630 : ¬ 1 < m.q 375 := (fun tmp => c1553 m tmp p736)
  have p582 : m.q 285 < 1 := Classical.byContradiction (fun tmp => c1221 m n426 tmp n583)
  have p627 : m.q 294 < 1 := Classical.byContradiction (fun tmp => c1321 m n474 tmp n628)
  have p723 : m.q 375 < 1 := Classical.byContradiction (fun tmp => c1525 m n630 tmp n724)
  have n586 : ¬ m.v 42 ≤ m.v 285 := (fun tmp => c1232 m p582 tmp)
  have n588 : ¬ m.v 33 ≤ m.v 285 := (fun tmp => c1236 m p582 tmp)
  have n592 : ¬ m.v 33 ≤ m.v 42 := (fun tmp => c1244 m p582 tmp)
  have n632 : ¬ m.v 51 ≤ m.v 294 := (fun tmp => c1332 m p627 tmp)
  have n727 : ¬ m.v 51 ≤ m.v 375 := (fun tmp => c1534 m p723 tmp)
  have n729 : ¬ m.v 42 ≤ m.v 375 := (fun tmp => c1538 m p723 tmp)
  have n3752 : ¬ m.v 41 ≤ m.v 285 := (fun tmp => neg_trans p736 tmp n586)
  have n4028 : ¬ m.v 32 ≤ m.v 285 := (fun tmp => neg_trans p7015 tmp n586)
  have n3768 : ¬ m.v 42 ≤ m.v 284 := (fun tmp => neg_trans tmp p1690 n586)
  have n4044 : ¬ m.v 33 ≤ m.v 284 := (fun tmp => neg_trans tmp p1690 n588)
  have p591 : m.v 42 ≤ m.v 33 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n4013 : ¬ m.v 31 ≤ m.v 294 := (fun tmp => neg_trans p7000 tmp n632)
  have n3614 : ¬ m.v 41 ≤ m.v 294 := (fun tmp => neg_trans p734 tmp n632)
  have n3584 : ¬ m.v 51 ≤ m.v 285 := (fun tmp => neg_trans tmp p1686 n632)
  have n3630 : ¬ m.v 51 ≤ m.v 284 := (fun tmp => neg_trans tmp p1688 n632)
  have n3599 : ¬ m.v 32 ≤ m.v 375 := (fun tmp => neg_trans p639 tmp n727)
  have n3737 : ¬ m.v 31 ≤ m.v 375 := (fun tmp => neg_trans p7000 tmp n727)
  have n3568 : ¬ m.v 42 ≤ m.v 294 := (fun tmp => neg_trans tmp p1680 n729)
  have n3759 : ¬ m.v 41 = m.v 285 := (fun tmp => neg_eq_left tmp n3752)
  have n4035 : ¬ m.v 32 = m.v 285 := (fun tmp => neg_eq_left tmp n4028)
  have n3775 : ¬ m.v 42 = m.v 284 := (fun tmp => neg_eq_left tmp n3768)
  have n4051 : ¬ m.v 33 = m.v 284 := (fun tmp => neg_eq_left tmp n4044)
  have n3553 : ¬ m.v 33 ≤ m.v 375 := (fun tmp => neg_trans p591 tmp n729)
  have n4020 : ¬ m.v 31 = m.v 294 := (fun tmp => neg_eq_left tmp n4013)
  have n3621 : ¬ m.v 41 = m.v 294 := (fun tmp => neg_eq_left tmp n3614)
  have n3591 : ¬ m.v 51 = m.v 285 := (fun tmp => neg_eq_left tmp n3584)
  have n3637 : ¬ m.v 51 = m.v 284 := (fun tmp => neg_eq_left tmp n3630)
  have n3606 : ¬ m.v 32 = m.v 375 := (fun tmp => neg_eq_left tmp n3599)
  have n3744 : ¬ m.v 31 = m.v 375 := (fun tmp => neg_eq_left tmp n3737)
  have n3575 : ¬ m.v 42 = m.v 294 := (fun tmp => neg_eq_left tmp n3568)
  have n3560 : ¬ m.v 33 = m.v 375 := (fun tmp => neg_eq_left tmp n3553)
  exact c277356 m n583 n628 n724 n1678 n3560 n3575 n3591 n3606 n3621 n3637 n3744 n3759 n3775 n4020 n4035 n4051 n6998 n7013 n7028

theorem c304926 (m : Model) : ¬ m.v 41 ≤ m.v 42 → m.v 213 ≤ m.v 375 → m.v 204 ≤ m.v 375 → m.v 203 ≤ m.v 375 → ¬ m.q 1833 = 1 → False := by
  intro n737 p1531 p1533 p1535 n1528
  have n1527 : ¬ m.q 1833 < 1 := (fun tmp => c3322 m tmp p1535)
  have p1529 : 1 < m.q 2562 := Classical.byContradiction (fun tmp => c3309 m n1527 tmp)
  have n6569 : ¬ m.v 24 ≤ m.v 41 := (fun tmp => c304925 m tmp p1529)
  have n6568 : ¬ m.v 24 = m.v 41 := (fun tmp => neg_eq_left tmp n6569)
  have p6570 : m.v 41 ≤ m.v 24 := Classical.byContradiction (fun tmp => c304924 m tmp p1529)
  have n4042 : ¬ m.v 24 ≤ m.v 203 := (fun tmp => c283417 m p6570 tmp)
  have n4050 : ¬ m.v 24 = m.v 203 := (fun tmp => neg_eq_left tmp n4042)
  have n1685 : ¬ m.v 294 ≤ m.v 285 := (fun tmp => c3647 m p1529 tmp)
  have p1686 : m.v 285 ≤ m.v 294 := Classical.byContradiction (fun tmp => neg_total tmp n1685)
  have n724 : ¬ m.q 375 = 1 := (fun tmp => c1555 m tmp n737)
  have p736 : m.v 42 ≤ m.v 41 := Classical.byContradiction (fun tmp => neg_total n737 tmp)
  have n436 : ¬ m.v 22 ≤ m.v 42 := (fun tmp => c283352 m tmp n737)
  have n6554 : ¬ m.v 23 ≤ m.v 42 := (fun tmp => c283388 m tmp n737)
  have n630 : ¬ 1 < m.q 375 := (fun tmp => c1553 m tmp p736)
  have p435 : m.v 42 ≤ m.v 22 := Classical.byContradiction (fun tmp => c283694 m p736 tmp)
  have p6555 : m.v 42 ≤ m.v 23 := Classical.byContradiction (fun tmp => c283695 m p736 tmp)
  have p433 : m.v 42 ≤ m.v 24 := Classical.byContradiction (fun tmp => neg_trans p736 p6570 tmp)
  have n424 : ¬ m.q 204 = 1 := (fun tmp => c909 m tmp n436)
  have n6553 : ¬ m.v 23 = m.v 42 := (fun tmp => neg_eq_left tmp n6554)
  have p627 : m.q 294 < 1 := Classical.byContradiction (fun tmp => c1327 m tmp n630)
  have n474 : ¬ 1 < m.q 294 := (fun tmp => c1328 m tmp n630)
  have p723 : m.q 375 < 1 := Classical.byContradiction (fun tmp => c1525 m n630 tmp n724)
  have n636 : ¬ m.v 32 ≤ m.v 294 := (fun tmp => c1340 m p627 tmp)
  have n640 : ¬ m.v 32 ≤ m.v 51 := (fun tmp => c1348 m p627 tmp)
  have p471 : m.q 213 < 1 := Classical.byContradiction (fun tmp => c991 m tmp n474)
  have n727 : ¬ m.v 51 ≤ m.v 375 := (fun tmp => c1534 m p723 tmp)
  have n729 : ¬ m.v 42 ≤ m.v 375 := (fun tmp => c1538 m p723 tmp)
  have n731 : ¬ m.v 41 ≤ m.v 375 := (fun tmp => c1542 m p723 tmp)
  have p635 : m.v 294 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_total n636 tmp)
  have n6539 : ¬ m.v 22 ≤ m.v 51 := (fun tmp => c282414 m tmp n640)
  have n472 : ¬ m.q 213 = 1 := (fun tmp => c988 m p471 tmp)
  have n3170 : ¬ m.v 51 ≤ m.v 203 := (fun tmp => neg_trans tmp p1535 n727)
  have n3124 : ¬ m.v 51 ≤ m.v 204 := (fun tmp => neg_trans tmp p1533 n727)
  have n3093 : ¬ m.v 24 ≤ m.v 375 := (fun tmp => neg_trans p433 tmp n729)
  have n3277 : ¬ m.v 22 ≤ m.v 375 := (fun tmp => neg_trans p435 tmp n729)
  have n3139 : ¬ m.v 23 ≤ m.v 375 := (fun tmp => neg_trans p6555 tmp n729)
  have n3308 : ¬ m.v 42 ≤ m.v 203 := (fun tmp => neg_trans tmp p1535 n729)
  have n3108 : ¬ m.v 42 ≤ m.v 213 := (fun tmp => neg_trans tmp p1531 n729)
  have n3292 : ¬ m.v 41 ≤ m.v 204 := (fun tmp => neg_trans tmp p1533 n731)
  have n3154 : ¬ m.v 41 ≤ m.v 213 := (fun tmp => neg_trans tmp p1531 n731)
  have p4029 : m.v 285 ≤ m.v 32 := Classical.byContradiction (fun tmp => neg_trans p1686 p635 tmp)
  have p4014 : m.v 294 ≤ m.v 31 := Classical.byContradiction (fun tmp => c295702 m p635 tmp)
  have n6538 : ¬ m.v 22 = m.v 51 := (fun tmp => neg_eq_left tmp n6539)
  have n3177 : ¬ m.v 51 = m.v 203 := (fun tmp => neg_eq_left tmp n3170)
  have n3131 : ¬ m.v 51 = m.v 204 := (fun tmp => neg_eq_left tmp n3124)
  have n3100 : ¬ m.v 24 = m.v 375 := (fun tmp => neg_eq_left tmp n3093)
  have n3284 : ¬ m.v 22 = m.v 375 := (fun tmp => neg_eq_left tmp n3277)
  have n3146 : ¬ m.v 23 = m.v 375 := (fun tmp => neg_eq_left tmp n3139)
  have n3315 : ¬ m.v 42 = m.v 203 := (fun tmp => neg_eq_left tmp n3308)
  have n3115 : ¬ m.v 42 = m.v 213 := (fun tmp => neg_eq_left tmp n3108)
  have n3299 : ¬ m.v 41 = m.v 204 := (fun tmp => neg_eq_left tmp n3292)
  have n3161 : ¬ m.v 41 = m.v 213 := (fun tmp => neg_eq_left tmp n3154)
  have n4034 : ¬ m.v 23 = m.v 204 := (fun tmp => c10659 m tmp p4029)
  have n4019 : ¬ m.v 22 = m.v 213 := (fun tmp => c10619 m tmp p4014)
  exact c277353 m n424 n472 n724 n1528 n3100 n3115 n3131 n3146 n3161 n3177 n3284 n3299 n3315 n4019 n4034 n4050 n6538 n6553 n6568

theorem c304939 (m : Model) : m.v 215 ≤ m.v 204 → False := by
  intro p7525
  have n1566 : ¬ m.v 215 ≤ m.v 206 := (fun tmp => c304518 m tmp)
  have p1601 : m.v 204 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304659 m tmp)
  exact neg_trans p7525 p1601 n1566

theorem c304940 (m : Model) : ¬ m.v 204 ≤ m.v 215 → False := by
  intro n7524
  have p1567 : m.v 206 ≤ m.v 215 := Classical.byContradiction (fun tmp => c304591 m tmp)
  have p1601 : m.v 204 ≤ m.v 206 := Classical.byContradiction (fun tmp => c304659 m tmp)
  exact neg_trans p1601 p1567 n7524


end RectangularCircumradii.Signed.Nine
