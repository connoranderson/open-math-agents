import EightR18

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c103031 (m : Model) : ¬ m.v 29 ≤ m.v 156 → m.v 21 ≤ m.v 156 → False := by
  intro n1643 p1865
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p1865 n1643

theorem c103037 (m : Model) : m.v 21 ≤ m.v 229 → ¬ m.v 29 ≤ m.v 229 → False := by
  intro p1470 n347
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p1470 n347

theorem c103039 (m : Model) : m.v 21 ≤ m.v 239 → ¬ m.v 29 ≤ m.v 239 → False := by
  intro p1583 n403
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p1583 n403

theorem c103045 (m : Model) : m.v 29 ≤ m.v 23 → ¬ m.v 29 ≤ m.v 15 → False := by
  intro p3121 n2751
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p3121 p65 n2751

theorem c103052 (m : Model) : ¬ m.v 29 ≤ m.v 22 → m.v 29 ≤ m.v 30 → False := by
  intro n3084 p395
  have p240 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99616 m tmp)
  exact neg_trans p395 p240 n3084

theorem c103055 (m : Model) : ¬ m.v 29 ≤ m.v 15 → m.v 29 ≤ m.v 31 → False := by
  intro n2751 p409
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p409 p120 n2751

theorem c103056 (m : Model) : ¬ m.v 29 ≤ m.v 23 → m.v 29 ≤ m.v 31 → False := by
  intro n3121 p409
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p409 p253 n3121

theorem c103057 (m : Model) : m.v 31 ≤ m.v 93 → m.v 29 ≤ m.v 31 → False := by
  intro p1421 p409
  have n87 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c99648 m tmp)
  exact neg_trans p409 p1421 n87

theorem c103059 (m : Model) : m.v 37 ≤ m.v 93 → m.v 29 ≤ m.v 37 → False := by
  intro p1125 p351
  have n87 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c99648 m tmp)
  exact neg_trans p351 p1125 n87

theorem c103071 (m : Model) : m.v 29 ≤ m.v 92 → ¬ m.v 29 ≤ m.v 28 → False := by
  intro p1273 n354
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p1273 p72 n354

theorem c103073 (m : Model) : m.v 29 ≤ m.v 92 → m.v 92 ≤ m.v 157 → False := by
  intro p1273 p2370
  have n222 : ¬ m.v 29 ≤ m.v 157 := (fun tmp => c99607 m tmp)
  exact neg_trans p1273 p2370 n222

theorem c103081 (m : Model) : m.v 29 ≤ m.v 95 → ¬ m.v 29 ≤ m.v 31 → False := by
  intro p1408 n409
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p1408 p114 n409

theorem c103102 (m : Model) : m.v 29 ≤ m.v 159 → ¬ m.v 29 ≤ m.v 31 → False := by
  intro p1778 n409
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p1778 p247 n409

theorem c103132 (m : Model) : m.v 10 ≤ m.v 46 → ¬ m.v 30 ≤ m.v 46 → False := by
  intro p2467 n391
  have p2283 : m.v 30 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99727 m tmp)
  exact neg_trans p2283 p2467 n391

theorem c103144 (m : Model) : m.v 11 ≤ m.v 46 → ¬ m.v 30 ≤ m.v 46 → False := by
  intro p2689 n391
  have p108 : m.v 30 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99658 m tmp)
  exact neg_trans p108 p2689 n391

theorem c103196 (m : Model) : m.v 19 ≤ m.v 46 → ¬ m.v 30 ≤ m.v 46 → False := by
  intro p3059 n391
  have p242 : m.v 30 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99617 m tmp)
  exact neg_trans p242 p3059 n391

theorem c103217 (m : Model) : ¬ m.v 30 ≤ m.v 23 → m.v 22 ≤ m.v 23 → False := by
  intro n3158 p342
  have p240 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99616 m tmp)
  exact neg_trans p240 p342 n3158

theorem c103253 (m : Model) : ¬ m.v 30 ≤ m.v 15 → m.v 30 ≤ m.v 31 → False := by
  intro n2788 p423
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p423 p120 n2788

theorem c103279 (m : Model) : m.v 30 ≤ m.v 95 → ¬ m.v 30 ≤ m.v 31 → False := by
  intro p1445 n423
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p1445 p114 n423

theorem c103300 (m : Model) : m.v 30 ≤ m.v 159 → ¬ m.v 30 ≤ m.v 31 → False := by
  intro p1815 n423
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p1815 p247 n423

theorem c103329 (m : Model) : m.v 10 ≤ m.v 39 → ¬ m.v 31 ≤ m.v 39 → False := by
  intro p2430 n377
  have p2320 : m.v 31 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99661 m tmp)
  exact neg_trans p2320 p2430 n377

theorem c103331 (m : Model) : m.v 10 ≤ m.v 47 → ¬ m.v 31 ≤ m.v 47 → False := by
  intro p2504 n405
  have p2320 : m.v 31 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99661 m tmp)
  exact neg_trans p2320 p2504 n405

theorem c103341 (m : Model) : m.v 11 ≤ m.v 39 → ¬ m.v 31 ≤ m.v 39 → False := by
  intro p2652 n377
  have p122 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99604 m tmp)
  exact neg_trans p122 p2652 n377

theorem c103343 (m : Model) : m.v 11 ≤ m.v 47 → ¬ m.v 31 ≤ m.v 47 → False := by
  intro p2726 n405
  have p122 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99604 m tmp)
  exact neg_trans p122 p2726 n405

theorem c103352 (m : Model) : m.v 11 ≤ m.v 239 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro p1396 n401
  have p122 : m.v 31 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99604 m tmp)
  exact neg_trans p122 p1396 n401

theorem c103365 (m : Model) : m.v 15 ≤ m.v 30 → ¬ m.v 31 ≤ m.v 30 → False := by
  intro p2787 n422
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p120 p2787 n422

theorem c103370 (m : Model) : m.v 15 ≤ m.v 47 → ¬ m.v 31 ≤ m.v 47 → False := by
  intro p189 n405
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p120 p189 n405

theorem c103372 (m : Model) : ¬ m.v 31 ≤ m.v 83 → m.v 15 ≤ m.v 83 → False := by
  intro n1085 p1603
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p120 p1603 n1085

theorem c103374 (m : Model) : m.v 15 ≤ m.v 93 → ¬ m.v 31 ≤ m.v 93 → False := by
  intro p2010 n1421
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p120 p2010 n1421

theorem c103383 (m : Model) : m.v 15 ≤ m.v 239 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro p1141 n401
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p120 p1141 n401

theorem c103393 (m : Model) : m.v 19 ≤ m.v 39 → ¬ m.v 31 ≤ m.v 39 → False := by
  intro p3022 n377
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  exact neg_trans p255 p3022 n377

theorem c103395 (m : Model) : m.v 19 ≤ m.v 47 → ¬ m.v 31 ≤ m.v 47 → False := by
  intro p3096 n405
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  exact neg_trans p255 p3096 n405

theorem c103402 (m : Model) : m.v 19 ≤ m.v 231 → ¬ m.v 31 ≤ m.v 231 → False := by
  intro p1692 n373
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  exact neg_trans p255 p1692 n373

theorem c103404 (m : Model) : m.v 19 ≤ m.v 239 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro p1766 n401
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  exact neg_trans p255 p1766 n401

theorem c103413 (m : Model) : m.v 23 ≤ m.v 13 → ¬ m.v 31 ≤ m.v 13 → False := by
  intro p2517 n2739
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p2517 n2739

theorem c103419 (m : Model) : m.v 23 ≤ m.v 29 → ¬ m.v 31 ≤ m.v 29 → False := by
  intro p3120 n408
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p3120 n408

theorem c103427 (m : Model) : ¬ m.v 31 ≤ m.v 83 → m.v 23 ≤ m.v 83 → False := by
  intro n1085 p1233
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p1233 n1085

theorem c103431 (m : Model) : m.v 23 ≤ m.v 156 → ¬ m.v 31 ≤ m.v 156 → False := by
  intro p1939 n1717
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p1939 n1717

theorem c103432 (m : Model) : m.v 23 ≤ m.v 157 → ¬ m.v 31 ≤ m.v 157 → False := by
  intro p2013 n1791
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p2013 n1791

theorem c103433 (m : Model) : m.v 23 ≤ m.v 158 → ¬ m.v 31 ≤ m.v 158 → False := by
  intro p2050 n1828
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p2050 n1828

theorem c103437 (m : Model) : m.v 23 ≤ m.v 231 → ¬ m.v 31 ≤ m.v 231 → False := by
  intro p1474 n373
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p1474 n373

theorem c103438 (m : Model) : m.v 23 ≤ m.v 239 → ¬ m.v 31 ≤ m.v 239 → False := by
  intro p1511 n401
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p253 p1511 n401

theorem c103448 (m : Model) : ¬ m.v 31 ≤ m.v 21 → m.v 31 ≤ m.v 29 → False := by
  intro n3109 p408
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p408 p227 n3109

theorem c103471 (m : Model) : m.v 31 ≤ m.v 93 → ¬ m.v 31 ≤ m.v 21 → False := by
  intro p1421 n3109
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p1421 p928 n3109

theorem c103472 (m : Model) : m.v 31 ≤ m.v 93 → ¬ m.v 31 ≤ m.v 29 → False := by
  intro p1421 n408
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p1421 p86 n408

theorem c103473 (m : Model) : m.v 31 ≤ m.v 93 → m.v 93 ≤ m.v 95 → False := by
  intro p1421 p661
  have n115 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c99564 m tmp)
  exact neg_trans p1421 p661 n115

theorem c103474 (m : Model) : m.v 31 ≤ m.v 93 → m.v 93 ≤ m.v 159 → False := by
  intro p1421 p2518
  have n248 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c99555 m tmp)
  exact neg_trans p1421 p2518 n248

theorem c103489 (m : Model) : m.v 31 ≤ m.v 156 → m.v 156 ≤ m.v 95 → False := by
  intro p1717 p2458
  have n115 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c99564 m tmp)
  exact neg_trans p1717 p2458 n115

theorem c103507 (m : Model) : m.v 31 ≤ m.v 229 → m.v 229 ≤ m.v 95 → False := by
  intro p2126 p2867
  have n115 : ¬ m.v 31 ≤ m.v 95 := (fun tmp => c99564 m tmp)
  exact neg_trans p2126 p2867 n115

theorem c103508 (m : Model) : m.v 31 ≤ m.v 229 → m.v 229 ≤ m.v 159 → False := by
  intro p2126 p3237
  have n248 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c99555 m tmp)
  exact neg_trans p2126 p3237 n248

theorem c103510 (m : Model) : m.v 31 ≤ m.v 230 → m.v 230 ≤ m.v 159 → False := by
  intro p2163 p3274
  have n248 : ¬ m.v 31 ≤ m.v 159 := (fun tmp => c99555 m tmp)
  exact neg_trans p2163 p3274 n248

theorem c103559 (m : Model) : ¬ m.v 37 ≤ m.v 13 → m.v 37 ≤ m.v 29 → False := by
  intro n133 p350
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p350 p92 n133

theorem c103561 (m : Model) : m.v 37 ≤ m.v 29 → ¬ m.v 37 ≤ m.v 21 → False := by
  intro p350 n267
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p350 p227 n267

theorem c103570 (m : Model) : ¬ m.v 37 ≤ m.v 19 → m.v 37 ≤ m.v 31 → False := by
  intro n2949 p3380
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  exact neg_trans p3380 p255 n2949

theorem c103571 (m : Model) : ¬ m.v 37 ≤ m.v 23 → m.v 37 ≤ m.v 31 → False := by
  intro n3232 p3380
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p3380 p253 n3232

theorem c103586 (m : Model) : m.v 37 ≤ m.v 92 → ¬ m.v 37 ≤ m.v 20 → False := by
  intro p1162 n269
  have p926 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99789 m tmp)
  exact neg_trans p1162 p926 n269

theorem c103587 (m : Model) : m.v 37 ≤ m.v 92 → ¬ m.v 37 ≤ m.v 28 → False := by
  intro p1162 n352
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p1162 p72 n352

theorem c103592 (m : Model) : m.v 37 ≤ m.v 93 → ¬ m.v 37 ≤ m.v 21 → False := by
  intro p1125 n267
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p1125 p928 n267

theorem c103593 (m : Model) : m.v 37 ≤ m.v 93 → ¬ m.v 37 ≤ m.v 29 → False := by
  intro p1125 n350
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p1125 p86 n350

theorem c103695 (m : Model) : ¬ m.v 39 ≤ m.v 11 → m.v 39 ≤ m.v 15 → False := by
  intro n2653 p161
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p161 p124 n2653

theorem c103710 (m : Model) : ¬ m.v 39 ≤ m.v 10 → m.v 39 ≤ m.v 23 → False := by
  intro n2431 p295
  have p67 : m.v 23 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99644 m tmp)
  exact neg_trans p295 p67 n2431

theorem c103729 (m : Model) : ¬ m.v 39 ≤ m.v 10 → m.v 39 ≤ m.v 31 → False := by
  intro n2431 p376
  have p2320 : m.v 31 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99661 m tmp)
  exact neg_trans p376 p2320 n2431

theorem c103731 (m : Model) : ¬ m.v 39 ≤ m.v 15 → m.v 39 ≤ m.v 31 → False := by
  intro n161 p376
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p376 p120 n161

theorem c103755 (m : Model) : m.v 39 ≤ m.v 95 → ¬ m.v 39 ≤ m.v 31 → False := by
  intro p1129 n376
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p1129 p114 n376

theorem c103758 (m : Model) : m.v 39 ≤ m.v 156 → ¬ m.v 39 ≤ m.v 12 → False := by
  intro p1606 n163
  have p914 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99817 m tmp)
  exact neg_trans p1606 p914 n163

theorem c103762 (m : Model) : ¬ m.v 39 ≤ m.v 10 → m.v 39 ≤ m.v 159 → False := by
  intro n2431 p1499
  have p1210 : m.v 159 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99689 m tmp)
  exact neg_trans p1499 p1210 n2431

theorem c103763 (m : Model) : ¬ m.v 39 ≤ m.v 11 → m.v 39 ≤ m.v 159 → False := by
  intro n2653 p1499
  have p1062 : m.v 159 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99621 m tmp)
  exact neg_trans p1499 p1062 n2653

theorem c103764 (m : Model) : m.v 39 ≤ m.v 159 → ¬ m.v 39 ≤ m.v 15 → False := by
  intro p1499 n161
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p1499 p920 n161

theorem c103766 (m : Model) : m.v 39 ≤ m.v 159 → ¬ m.v 39 ≤ m.v 23 → False := by
  intro p1499 n295
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p1499 p249 n295

theorem c103767 (m : Model) : m.v 39 ≤ m.v 159 → ¬ m.v 39 ≤ m.v 31 → False := by
  intro p1499 n376
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p1499 p247 n376

theorem c103797 (m : Model) : m.v 46 ≤ m.v 28 → ¬ m.v 46 ≤ m.v 12 → False := by
  intro p3319 n2801
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  exact neg_trans p3319 p78 n2801

theorem c103802 (m : Model) : m.v 46 ≤ m.v 29 → ¬ m.v 46 ≤ m.v 13 → False := by
  intro p392 n176
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p392 p92 n176

theorem c103807 (m : Model) : ¬ m.v 46 ≤ m.v 14 → m.v 46 ≤ m.v 30 → False := by
  intro n174 p390
  have p106 : m.v 30 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99657 m tmp)
  exact neg_trans p390 p106 n174

theorem c103812 (m : Model) : ¬ m.v 46 ≤ m.v 15 → m.v 46 ≤ m.v 31 → False := by
  intro n2936 p3454
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p3454 p120 n2936

theorem c103848 (m : Model) : m.v 46 ≤ m.v 158 → ¬ m.v 46 ≤ m.v 30 → False := by
  intro p1534 n390
  have p234 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99613 m tmp)
  exact neg_trans p1534 p234 n390

theorem c103856 (m : Model) : ¬ m.v 47 ≤ m.v 10 → m.v 47 ≤ m.v 15 → False := by
  intro n2505 p188
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p188 p69 n2505

theorem c103857 (m : Model) : ¬ m.v 47 ≤ m.v 11 → m.v 47 ≤ m.v 15 → False := by
  intro n2727 p188
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p188 p124 n2727

theorem c103878 (m : Model) : m.v 47 ≤ m.v 28 → ¬ m.v 47 ≤ m.v 12 → False := by
  intro p3356 n2838
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  exact neg_trans p3356 p78 n2838

theorem c103883 (m : Model) : m.v 47 ≤ m.v 29 → ¬ m.v 47 ≤ m.v 13 → False := by
  intro p406 n190
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p406 p92 n190

theorem c103893 (m : Model) : ¬ m.v 47 ≤ m.v 15 → m.v 47 ≤ m.v 31 → False := by
  intro n188 p404
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p404 p120 n188

theorem c103894 (m : Model) : ¬ m.v 47 ≤ m.v 19 → m.v 47 ≤ m.v 31 → False := by
  intro n3097 p404
  have p255 : m.v 31 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99581 m tmp)
  exact neg_trans p404 p255 n3097

theorem c103895 (m : Model) : m.v 47 ≤ m.v 31 → ¬ m.v 47 ≤ m.v 23 → False := by
  intro p404 n323
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p404 p253 n323

theorem c103914 (m : Model) : m.v 47 ≤ m.v 95 → ¬ m.v 47 ≤ m.v 15 → False := by
  intro p1166 n188
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p1166 p116 n188

theorem c103916 (m : Model) : m.v 47 ≤ m.v 95 → ¬ m.v 47 ≤ m.v 23 → False := by
  intro p1166 n323
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p1166 p932 n323

theorem c103920 (m : Model) : m.v 47 ≤ m.v 157 → ¬ m.v 47 ≤ m.v 13 → False := by
  intro p1608 n190
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p1608 p916 n190

theorem c103928 (m : Model) : m.v 47 ≤ m.v 159 → ¬ m.v 47 ≤ m.v 23 → False := by
  intro p1536 n323
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p1536 p249 n323

theorem c103937 (m : Model) : m.v 55 ≤ m.v 15 → ¬ m.v 55 ≤ m.v 10 → False := by
  intro p201 n2542
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p201 p69 n2542

theorem c103938 (m : Model) : m.v 55 ≤ m.v 15 → ¬ m.v 55 ≤ m.v 11 → False := by
  intro p201 n2764
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p201 p124 n2764

theorem c104000 (m : Model) : m.v 55 ≤ m.v 158 → ¬ m.v 55 ≤ m.v 11 → False := by
  intro p1610 n2764
  have p1025 : m.v 158 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99676 m tmp)
  exact neg_trans p1610 p1025 n2764

theorem c104001 (m : Model) : m.v 55 ≤ m.v 158 → ¬ m.v 55 ≤ m.v 14 → False := by
  intro p1610 n203
  have p918 : m.v 158 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99677 m tmp)
  exact neg_trans p1610 p918 n203

theorem c104002 (m : Model) : m.v 55 ≤ m.v 158 → ¬ m.v 55 ≤ m.v 19 → False := by
  intro p1610 n3134
  have p238 : m.v 158 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99615 m tmp)
  exact neg_trans p1610 p238 n3134

theorem c104003 (m : Model) : m.v 55 ≤ m.v 158 → ¬ m.v 55 ≤ m.v 22 → False := by
  intro p1610 n339
  have p236 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99614 m tmp)
  exact neg_trans p1610 p236 n339

theorem c104004 (m : Model) : m.v 55 ≤ m.v 158 → ¬ m.v 55 ≤ m.v 30 → False := by
  intro p1610 n420
  have p234 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99613 m tmp)
  exact neg_trans p1610 p234 n420

theorem c104009 (m : Model) : m.v 55 ≤ m.v 159 → ¬ m.v 55 ≤ m.v 23 → False := by
  intro p1573 n337
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p1573 p249 n337

theorem c104035 (m : Model) : m.v 19 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := by
  intro p2233 n1493
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  exact neg_trans p4 p2233 n1493

theorem c104036 (m : Model) : m.v 19 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := by
  intro p2270 n1530
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  exact neg_trans p4 p2270 n1530

theorem c104038 (m : Model) : m.v 19 ≤ m.v 15 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p2344 n1604
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  exact neg_trans p4 p2344 n1604

theorem c104051 (m : Model) : m.v 83 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 12 → False := by
  intro p1123 n1493
  have p24 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99809 m tmp)
  exact neg_trans p1123 p24 n1493

theorem c104052 (m : Model) : m.v 83 ≤ m.v 21 → ¬ m.v 83 ≤ m.v 13 → False := by
  intro p1160 n1530
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p1160 p38 n1530

theorem c104054 (m : Model) : m.v 83 ≤ m.v 23 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p1234 n1604
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p1234 p65 n1604

theorem c104057 (m : Model) : m.v 83 ≤ m.v 29 → ¬ m.v 83 ≤ m.v 13 → False := by
  intro p1012 n1530
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p1012 p92 n1530

theorem c104058 (m : Model) : m.v 83 ≤ m.v 29 → ¬ m.v 83 ≤ m.v 21 → False := by
  intro p1012 n1160
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p1012 p227 n1160

theorem c104061 (m : Model) : m.v 83 ≤ m.v 31 → ¬ m.v 83 ≤ m.v 15 → False := by
  intro p1086 n1604
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p1086 p120 n1604

theorem c104062 (m : Model) : m.v 83 ≤ m.v 31 → ¬ m.v 83 ≤ m.v 23 → False := by
  intro p1086 n1234
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p1086 p253 n1234

theorem c104069 (m : Model) : ¬ m.v 83 ≤ m.v 15 → m.v 83 ≤ m.v 87 → False := by
  intro n1604 p524
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact neg_trans p524 p61 n1604

theorem c104117 (m : Model) : m.v 11 ≤ m.v 111 → ¬ m.v 84 ≤ m.v 111 → False := by
  intro p1986 n3209
  have p1481 : m.v 84 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99822 m tmp)
  exact neg_trans p1481 p1986 n3209

theorem c104134 (m : Model) : m.v 12 ≤ m.v 87 → ¬ m.v 84 ≤ m.v 87 → False := by
  intro p1702 n560
  have p20 : m.v 84 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99807 m tmp)
  exact neg_trans p20 p1702 n560

theorem c104153 (m : Model) : m.v 19 ≤ m.v 13 → ¬ m.v 84 ≤ m.v 13 → False := by
  intro p2270 n1641
  have p1111 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99831 m tmp)
  exact neg_trans p1111 p2270 n1641

theorem c104155 (m : Model) : m.v 19 ≤ m.v 15 → ¬ m.v 84 ≤ m.v 15 → False := by
  intro p2344 n1715
  have p1111 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99831 m tmp)
  exact neg_trans p1111 p2344 n1715

theorem c104168 (m : Model) : m.v 20 ≤ m.v 13 → ¬ m.v 84 ≤ m.v 13 → False := by
  intro p2381 n1641
  have p18 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99806 m tmp)
  exact neg_trans p18 p2381 n1641

theorem c104170 (m : Model) : ¬ m.v 84 ≤ m.v 15 → m.v 20 ≤ m.v 15 → False := by
  intro n1715 p2455
  have p18 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99806 m tmp)
  exact neg_trans p18 p2455 n1715

theorem c104178 (m : Model) : m.v 20 ≤ m.v 85 → ¬ m.v 84 ≤ m.v 85 → False := by
  intro p1258 n536
  have p18 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99806 m tmp)
  exact neg_trans p18 p1258 n536

theorem c104180 (m : Model) : m.v 20 ≤ m.v 87 → ¬ m.v 84 ≤ m.v 87 → False := by
  intro p1332 n560
  have p18 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99806 m tmp)
  exact neg_trans p18 p1332 n560

theorem c104199 (m : Model) : m.v 84 ≤ m.v 21 → ¬ m.v 84 ≤ m.v 13 → False := by
  intro p1271 n1641
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p1271 p38 n1641

theorem c104201 (m : Model) : ¬ m.v 84 ≤ m.v 15 → m.v 84 ≤ m.v 23 → False := by
  intro n1715 p1345
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p1345 p65 n1715

theorem c104286 (m : Model) : m.v 19 ≤ m.v 165 → ¬ m.v 85 ≤ m.v 165 → False := by
  intro p1840 n528
  have p1148 : m.v 85 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99799 m tmp)
  exact neg_trans p1148 p1840 n528

theorem c104307 (m : Model) : m.v 21 ≤ m.v 86 → ¬ m.v 85 ≤ m.v 86 → False := by
  intro p1369 n572
  have p32 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99761 m tmp)
  exact neg_trans p32 p1369 n572

theorem c104308 (m : Model) : m.v 21 ≤ m.v 87 → ¬ m.v 85 ≤ m.v 87 → False := by
  intro p1406 n584
  have p32 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99761 m tmp)
  exact neg_trans p32 p1406 n584

theorem c104309 (m : Model) : m.v 21 ≤ m.v 101 → ¬ m.v 85 ≤ m.v 101 → False := by
  intro p964 n532
  have p32 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99761 m tmp)
  exact neg_trans p32 p964 n532

theorem c104334 (m : Model) : ¬ m.v 85 ≤ m.v 23 → m.v 85 ≤ m.v 87 → False := by
  intro n1419 p584
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p584 p59 n1419

theorem c104429 (m : Model) : ¬ m.v 86 ≤ m.v 23 → m.v 22 ≤ m.v 23 → False := by
  intro n1456 p342
  have p46 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99700 m tmp)
  exact neg_trans p46 p342 n1456

theorem c104510 (m : Model) : ¬ m.v 87 ≤ m.v 47 → m.v 15 ≤ m.v 47 → False := by
  intro n1019 p189
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact neg_trans p61 p189 n1019

theorem c104542 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 87 ≤ m.v 167 → False := by
  intro p1914 n552
  have p1222 : m.v 87 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99692 m tmp)
  exact neg_trans p1222 p1914 n552

theorem c104562 (m : Model) : m.v 23 ≤ m.v 84 → ¬ m.v 87 ≤ m.v 84 → False := by
  intro p1344 n559
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p59 p1344 n559

theorem c104564 (m : Model) : m.v 23 ≤ m.v 86 → ¬ m.v 87 ≤ m.v 86 → False := by
  intro p1455 n595
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p59 p1455 n595

theorem c104580 (m : Model) : m.v 23 ≤ m.v 303 → ¬ m.v 87 ≤ m.v 303 → False := by
  intro p1622 n2362
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p59 p1622 n2362

theorem c104584 (m : Model) : ¬ m.v 87 ≤ m.v 20 → m.v 87 ≤ m.v 84 → False := by
  intro n1333 p559
  have p18 : m.v 84 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99806 m tmp)
  exact neg_trans p559 p18 n1333

theorem c104586 (m : Model) : ¬ m.v 87 ≤ m.v 21 → m.v 87 ≤ m.v 85 → False := by
  intro n1407 p583
  have p32 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99761 m tmp)
  exact neg_trans p583 p32 n1407

theorem c104643 (m : Model) : m.v 12 ≤ m.v 93 → ¬ m.v 92 ≤ m.v 93 → False := by
  intro p1850 n609
  have p74 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99769 m tmp)
  exact neg_trans p74 p1850 n609

theorem c104644 (m : Model) : m.v 12 ≤ m.v 94 → ¬ m.v 92 ≤ m.v 94 → False := by
  intro p1887 n622
  have p74 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99769 m tmp)
  exact neg_trans p74 p1887 n622

theorem c104645 (m : Model) : m.v 12 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p1924 n635
  have p74 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99769 m tmp)
  exact neg_trans p74 p1924 n635

theorem c104682 (m : Model) : ¬ m.v 92 ≤ m.v 37 → m.v 20 ≤ m.v 37 → False := by
  intro n1163 p270
  have p926 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99789 m tmp)
  exact neg_trans p926 p270 n1163

theorem c104691 (m : Model) : m.v 20 ≤ m.v 103 → ¬ m.v 92 ≤ m.v 103 → False := by
  intro p1075 n633
  have p926 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99789 m tmp)
  exact neg_trans p926 p1075 n633

theorem c104700 (m : Model) : m.v 20 ≤ m.v 231 → ¬ m.v 92 ≤ m.v 231 → False := by
  intro p1581 n629
  have p926 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99789 m tmp)
  exact neg_trans p926 p1581 n629

theorem c104702 (m : Model) : ¬ m.v 92 ≤ m.v 303 → m.v 20 ≤ m.v 303 → False := by
  intro n2730 p1768
  have p926 : m.v 92 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99789 m tmp)
  exact neg_trans p926 p1768 n2730

theorem c104704 (m : Model) : m.v 28 ≤ m.v 13 → ¬ m.v 92 ≤ m.v 13 → False := by
  intro p2603 n1863
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p2603 n1863

theorem c104710 (m : Model) : ¬ m.v 92 ≤ m.v 37 → m.v 28 ≤ m.v 37 → False := by
  intro n1163 p353
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p353 n1163

theorem c104715 (m : Model) : m.v 28 ≤ m.v 93 → ¬ m.v 92 ≤ m.v 93 → False := by
  intro p1260 n609
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p1260 n609

theorem c104717 (m : Model) : m.v 28 ≤ m.v 95 → ¬ m.v 92 ≤ m.v 95 → False := by
  intro p1334 n635
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p1334 n635

theorem c104718 (m : Model) : m.v 28 ≤ m.v 101 → ¬ m.v 92 ≤ m.v 101 → False := by
  intro p1149 n607
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p1149 n607

theorem c104720 (m : Model) : m.v 28 ≤ m.v 103 → ¬ m.v 92 ≤ m.v 103 → False := by
  intro p1223 n633
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p1223 n633

theorem c104734 (m : Model) : ¬ m.v 92 ≤ m.v 303 → m.v 28 ≤ m.v 303 → False := by
  intro n2730 p1990
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p72 p1990 n2730

theorem c104757 (m : Model) : m.v 10 ≤ m.v 101 → ¬ m.v 93 ≤ m.v 101 → False := by
  intro p1616 n605
  have p1506 : m.v 93 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99774 m tmp)
  exact neg_trans p1506 p1616 n605

theorem c104769 (m : Model) : m.v 11 ≤ m.v 101 → ¬ m.v 93 ≤ m.v 101 → False := by
  intro p1838 n605
  have p90 : m.v 93 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99719 m tmp)
  exact neg_trans p90 p1838 n605

theorem c104783 (m : Model) : ¬ m.v 93 ≤ m.v 15 → m.v 13 ≤ m.v 15 → False := by
  intro n2011 p193
  have p88 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99718 m tmp)
  exact neg_trans p88 p193 n2011

theorem c104795 (m : Model) : m.v 13 ≤ m.v 94 → ¬ m.v 93 ≤ m.v 94 → False := by
  intro p1961 n648
  have p88 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99718 m tmp)
  exact neg_trans p88 p1961 n648

theorem c104796 (m : Model) : m.v 13 ≤ m.v 95 → ¬ m.v 93 ≤ m.v 95 → False := by
  intro p1998 n661
  have p88 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99718 m tmp)
  exact neg_trans p88 p1998 n661

theorem c104806 (m : Model) : m.v 13 ≤ m.v 229 → ¬ m.v 93 ≤ m.v 229 → False := by
  intro p1100 n601
  have p88 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99718 m tmp)
  exact neg_trans p88 p1100 n601

theorem c104840 (m : Model) : m.v 21 ≤ m.v 101 → ¬ m.v 93 ≤ m.v 101 → False := by
  intro p964 n605
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p928 p964 n605

theorem c104841 (m : Model) : m.v 21 ≤ m.v 110 → ¬ m.v 93 ≤ m.v 110 → False := by
  intro p1040 n646
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p928 p1040 n646

theorem c104842 (m : Model) : m.v 21 ≤ m.v 111 → ¬ m.v 93 ≤ m.v 111 → False := by
  intro p1077 n659
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p928 p1077 n659

theorem c104859 (m : Model) : ¬ m.v 93 ≤ m.v 28 → m.v 29 ≤ m.v 28 → False := by
  intro n1261 p354
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p354 n1261

theorem c104867 (m : Model) : m.v 29 ≤ m.v 92 → ¬ m.v 93 ≤ m.v 92 → False := by
  intro p1273 n608
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1273 n608

theorem c104868 (m : Model) : m.v 29 ≤ m.v 94 → ¬ m.v 93 ≤ m.v 94 → False := by
  intro p1371 n648
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1371 n648

theorem c104869 (m : Model) : m.v 29 ≤ m.v 95 → ¬ m.v 93 ≤ m.v 95 → False := by
  intro p1408 n661
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1408 n661

theorem c104870 (m : Model) : m.v 29 ≤ m.v 101 → ¬ m.v 93 ≤ m.v 101 → False := by
  intro p1112 n605
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1112 n605

theorem c104871 (m : Model) : m.v 29 ≤ m.v 110 → ¬ m.v 93 ≤ m.v 110 → False := by
  intro p1188 n646
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1188 n646

theorem c104872 (m : Model) : m.v 29 ≤ m.v 111 → ¬ m.v 93 ≤ m.v 111 → False := by
  intro p1225 n659
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1225 n659

theorem c104873 (m : Model) : m.v 29 ≤ m.v 156 → ¬ m.v 93 ≤ m.v 156 → False := by
  intro p1643 n2383
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p86 p1643 n2383

theorem c104889 (m : Model) : ¬ m.v 93 ≤ m.v 15 → m.v 93 ≤ m.v 31 → False := by
  intro n2011 p1422
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p1422 p120 n2011

theorem c104895 (m : Model) : ¬ m.v 93 ≤ m.v 14 → m.v 93 ≤ m.v 94 → False := by
  intro n1974 p648
  have p102 : m.v 94 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99655 m tmp)
  exact neg_trans p648 p102 n1974

theorem c104898 (m : Model) : ¬ m.v 93 ≤ m.v 31 → m.v 93 ≤ m.v 95 → False := by
  intro n1422 p661
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p661 p114 n1422

theorem c104911 (m : Model) : m.v 10 ≤ m.v 110 → ¬ m.v 94 ≤ m.v 110 → False := by
  intro p1727 n644
  have p1543 : m.v 94 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99726 m tmp)
  exact neg_trans p1543 p1727 n644

theorem c104923 (m : Model) : m.v 11 ≤ m.v 110 → ¬ m.v 94 ≤ m.v 110 → False := by
  intro p1949 n644
  have p104 : m.v 94 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99656 m tmp)
  exact neg_trans p104 p1949 n644

theorem c104992 (m : Model) : m.v 22 ≤ m.v 110 → ¬ m.v 94 ≤ m.v 110 → False := by
  intro p1003 n644
  have p930 : m.v 94 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99723 m tmp)
  exact neg_trans p930 p1003 n644

theorem c105013 (m : Model) : ¬ m.v 94 ≤ m.v 31 → m.v 30 ≤ m.v 31 → False := by
  intro n1459 p423
  have p100 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99654 m tmp)
  exact neg_trans p100 p423 n1459

theorem c105019 (m : Model) : m.v 30 ≤ m.v 92 → ¬ m.v 94 ≤ m.v 92 → False := by
  intro p1310 n621
  have p100 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99654 m tmp)
  exact neg_trans p100 p1310 n621

theorem c105023 (m : Model) : m.v 30 ≤ m.v 110 → ¬ m.v 94 ≤ m.v 110 → False := by
  intro p1151 n644
  have p100 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99654 m tmp)
  exact neg_trans p100 p1151 n644

theorem c105035 (m : Model) : m.v 30 ≤ m.v 239 → ¬ m.v 94 ≤ m.v 239 → False := by
  intro p2187 n2927
  have p100 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99654 m tmp)
  exact neg_trans p100 p2187 n2927

theorem c105048 (m : Model) : ¬ m.v 94 ≤ m.v 15 → m.v 94 ≤ m.v 95 → False := by
  intro n2048 p674
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p674 p116 n2048

theorem c105061 (m : Model) : m.v 10 ≤ m.v 103 → ¬ m.v 95 ≤ m.v 103 → False := by
  intro p1690 n631
  have p1580 : m.v 95 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99660 m tmp)
  exact neg_trans p1580 p1690 n631

theorem c105063 (m : Model) : m.v 10 ≤ m.v 111 → ¬ m.v 95 ≤ m.v 111 → False := by
  intro p1764 n657
  have p1580 : m.v 95 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99660 m tmp)
  exact neg_trans p1580 p1764 n657

theorem c105073 (m : Model) : m.v 11 ≤ m.v 103 → ¬ m.v 95 ≤ m.v 103 → False := by
  intro p1912 n631
  have p118 : m.v 95 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99602 m tmp)
  exact neg_trans p118 p1912 n631

theorem c105075 (m : Model) : m.v 11 ≤ m.v 111 → ¬ m.v 95 ≤ m.v 111 → False := by
  intro p1986 n657
  have p118 : m.v 95 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99602 m tmp)
  exact neg_trans p118 p1986 n657

theorem c105079 (m : Model) : m.v 11 ≤ m.v 231 → ¬ m.v 95 ≤ m.v 231 → False := by
  intro p1322 n627
  have p118 : m.v 95 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99602 m tmp)
  exact neg_trans p118 p1322 n627

theorem c105084 (m : Model) : ¬ m.v 95 ≤ m.v 13 → m.v 15 ≤ m.v 13 → False := by
  intro n1999 p192
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p116 p192 n1999

theorem c105090 (m : Model) : ¬ m.v 95 ≤ m.v 47 → m.v 15 ≤ m.v 47 → False := by
  intro n1167 p189
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p116 p189 n1167

theorem c105092 (m : Model) : m.v 15 ≤ m.v 83 → ¬ m.v 95 ≤ m.v 83 → False := by
  intro p1603 n521
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p116 p1603 n521

theorem c105096 (m : Model) : m.v 15 ≤ m.v 92 → ¬ m.v 95 ≤ m.v 92 → False := by
  intro p1936 n634
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p116 p1936 n634

theorem c105108 (m : Model) : m.v 15 ≤ m.v 231 → ¬ m.v 95 ≤ m.v 231 → False := by
  intro p1104 n627
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p116 p1104 n627

theorem c105125 (m : Model) : m.v 19 ≤ m.v 231 → ¬ m.v 95 ≤ m.v 231 → False := by
  intro p1692 n627
  have p1074 : m.v 95 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99625 m tmp)
  exact neg_trans p1074 p1692 n627

theorem c105142 (m : Model) : m.v 23 ≤ m.v 103 → ¬ m.v 95 ≤ m.v 103 → False := by
  intro p968 n631
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p932 p968 n631

theorem c105143 (m : Model) : m.v 23 ≤ m.v 111 → ¬ m.v 95 ≤ m.v 111 → False := by
  intro p1005 n657
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p932 p1005 n657

theorem c105151 (m : Model) : m.v 23 ≤ m.v 231 → ¬ m.v 95 ≤ m.v 231 → False := by
  intro p1474 n627
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p932 p1474 n627

theorem c105167 (m : Model) : ¬ m.v 95 ≤ m.v 47 → m.v 31 ≤ m.v 47 → False := by
  intro n1167 p405
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p405 n1167

theorem c105171 (m : Model) : m.v 31 ≤ m.v 92 → ¬ m.v 95 ≤ m.v 92 → False := by
  intro p1347 n634
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p1347 n634

theorem c105172 (m : Model) : m.v 31 ≤ m.v 93 → ¬ m.v 95 ≤ m.v 93 → False := by
  intro p1421 n660
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p1421 n660

theorem c105174 (m : Model) : m.v 31 ≤ m.v 103 → ¬ m.v 95 ≤ m.v 103 → False := by
  intro p1116 n631
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p1116 n631

theorem c105175 (m : Model) : m.v 31 ≤ m.v 111 → ¬ m.v 95 ≤ m.v 111 → False := by
  intro p1153 n657
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p1153 n657

theorem c105183 (m : Model) : m.v 31 ≤ m.v 229 → ¬ m.v 95 ≤ m.v 229 → False := by
  intro p2126 n2866
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p114 p2126 n2866

theorem c105195 (m : Model) : ¬ m.v 95 ≤ m.v 12 → m.v 95 ≤ m.v 92 → False := by
  intro n1925 p634
  have p74 : m.v 92 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99769 m tmp)
  exact neg_trans p634 p74 n1925

theorem c105196 (m : Model) : ¬ m.v 95 ≤ m.v 28 → m.v 95 ≤ m.v 92 → False := by
  intro n1335 p634
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p634 p72 n1335

theorem c105254 (m : Model) : ¬ m.v 101 ≤ m.v 21 → m.v 101 ≤ m.v 93 → False := by
  intro n965 p604
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p604 p928 n965

theorem c105375 (m : Model) : ¬ m.v 103 ≤ m.v 23 → m.v 103 ≤ m.v 87 → False := by
  intro n969 p555
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p555 p59 n969

theorem c105389 (m : Model) : ¬ m.v 103 ≤ m.v 15 → m.v 103 ≤ m.v 95 → False := by
  intro n157 p630
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p630 p116 n157

theorem c105390 (m : Model) : ¬ m.v 103 ≤ m.v 23 → m.v 103 ≤ m.v 95 → False := by
  intro n969 p630
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p630 p932 n969

theorem c105391 (m : Model) : ¬ m.v 103 ≤ m.v 31 → m.v 103 ≤ m.v 95 → False := by
  intro n1117 p630
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p630 p114 n1117

theorem c105451 (m : Model) : ¬ m.v 110 ≤ m.v 14 → m.v 110 ≤ m.v 94 → False := by
  intro n170 p643
  have p102 : m.v 94 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99655 m tmp)
  exact neg_trans p643 p102 n170

theorem c105453 (m : Model) : ¬ m.v 110 ≤ m.v 30 → m.v 110 ≤ m.v 94 → False := by
  intro n1152 p643
  have p100 : m.v 94 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99654 m tmp)
  exact neg_trans p643 p100 n1152

theorem c105484 (m : Model) : m.v 111 ≤ m.v 29 → ¬ m.v 111 ≤ m.v 13 → False := by
  intro p1226 n186
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p1226 p92 n186

theorem c105488 (m : Model) : m.v 111 ≤ m.v 31 → ¬ m.v 111 ≤ m.v 15 → False := by
  intro p1154 n184
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p1154 p120 n184

theorem c105504 (m : Model) : ¬ m.v 111 ≤ m.v 15 → m.v 111 ≤ m.v 87 → False := by
  intro n184 p579
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact neg_trans p579 p61 n184

theorem c105505 (m : Model) : ¬ m.v 111 ≤ m.v 23 → m.v 111 ≤ m.v 87 → False := by
  intro n1006 p579
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p579 p59 n1006

theorem c105511 (m : Model) : ¬ m.v 111 ≤ m.v 13 → m.v 111 ≤ m.v 93 → False := by
  intro n186 p658
  have p88 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99718 m tmp)
  exact neg_trans p658 p88 n186

theorem c105512 (m : Model) : ¬ m.v 111 ≤ m.v 21 → m.v 111 ≤ m.v 93 → False := by
  intro n1078 p658
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p658 p928 n1078

theorem c105520 (m : Model) : ¬ m.v 111 ≤ m.v 23 → m.v 111 ≤ m.v 95 → False := by
  intro n1006 p656
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p656 p932 n1006

theorem c105521 (m : Model) : ¬ m.v 111 ≤ m.v 31 → m.v 111 ≤ m.v 95 → False := by
  intro n1154 p656
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p656 p114 n1154

theorem c105524 (m : Model) : ¬ m.v 111 ≤ m.v 13 → m.v 111 ≤ m.v 157 → False := by
  intro n186 p2348
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p2348 p916 n186

theorem c105642 (m : Model) : ¬ m.v 156 ≤ m.v 167 → m.v 12 ≤ m.v 167 → False := by
  intro n760 p1063
  have p914 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99817 m tmp)
  exact neg_trans p914 p1063 n760

theorem c105645 (m : Model) : ¬ m.v 156 ≤ m.v 231 → m.v 12 ≤ m.v 231 → False := by
  intro n756 p1211
  have p914 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99817 m tmp)
  exact neg_trans p914 p1211 n756

theorem c105673 (m : Model) : m.v 20 ≤ m.v 83 → ¬ m.v 156 ≤ m.v 83 → False := by
  intro p1122 n481
  have p210 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99733 m tmp)
  exact neg_trans p210 p1122 n481

theorem c105680 (m : Model) : m.v 20 ≤ m.v 157 → ¬ m.v 156 ≤ m.v 157 → False := by
  intro p1852 n738
  have p210 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99733 m tmp)
  exact neg_trans p210 p1852 n738

theorem c105682 (m : Model) : ¬ m.v 156 ≤ m.v 159 → m.v 20 ≤ m.v 159 → False := by
  intro n762 p1926
  have p210 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99733 m tmp)
  exact neg_trans p210 p1926 n762

theorem c105691 (m : Model) : ¬ m.v 156 ≤ m.v 231 → m.v 20 ≤ m.v 231 → False := by
  intro n756 p1581
  have p210 : m.v 156 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99733 m tmp)
  exact neg_trans p210 p1581 n756

theorem c105704 (m : Model) : m.v 28 ≤ m.v 83 → ¬ m.v 156 ≤ m.v 83 → False := by
  intro p974 n481
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p974 n481

theorem c105705 (m : Model) : m.v 28 ≤ m.v 84 → ¬ m.v 156 ≤ m.v 84 → False := by
  intro p937 n479
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p937 n479

theorem c105712 (m : Model) : m.v 28 ≤ m.v 157 → ¬ m.v 156 ≤ m.v 157 → False := by
  intro p1630 n738
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p1630 n738

theorem c105713 (m : Model) : m.v 28 ≤ m.v 158 → ¬ m.v 156 ≤ m.v 158 → False := by
  intro p1667 n750
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p1667 n750

theorem c105714 (m : Model) : m.v 28 ≤ m.v 159 → ¬ m.v 156 ≤ m.v 159 → False := by
  intro p1704 n762
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p1704 n762

theorem c105717 (m : Model) : ¬ m.v 156 ≤ m.v 167 → m.v 28 ≤ m.v 167 → False := by
  intro n760 p1593
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p208 p1593 n760

theorem c105727 (m : Model) : m.v 156 ≤ m.v 29 → ¬ m.v 156 ≤ m.v 21 → False := by
  intro p1644 n1866
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p1644 p227 n1866

theorem c105738 (m : Model) : ¬ m.v 156 ≤ m.v 31 → m.v 156 ≤ m.v 95 → False := by
  intro n1718 p2458
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p2458 p114 n1718

theorem c105751 (m : Model) : m.v 10 ≤ m.v 165 → ¬ m.v 157 ≤ m.v 165 → False := by
  intro p1246 n734
  have p1136 : m.v 157 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99795 m tmp)
  exact neg_trans p1136 p1246 n734

theorem c105763 (m : Model) : m.v 11 ≤ m.v 229 → ¬ m.v 157 ≤ m.v 229 → False := by
  intro p1248 n730
  have p988 : m.v 157 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99777 m tmp)
  exact neg_trans p988 p1248 n730

theorem c105789 (m : Model) : m.v 13 ≤ m.v 174 → ¬ m.v 157 ≤ m.v 174 → False := by
  intro p1028 n772
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p916 p1028 n772

theorem c105790 (m : Model) : ¬ m.v 157 ≤ m.v 175 → m.v 13 ≤ m.v 175 → False := by
  intro n784 p1065
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p916 p1065 n784

theorem c105791 (m : Model) : m.v 13 ≤ m.v 229 → ¬ m.v 157 ≤ m.v 229 → False := by
  intro p1100 n730
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p916 p1100 n730

theorem c105792 (m : Model) : m.v 13 ≤ m.v 238 → ¬ m.v 157 ≤ m.v 238 → False := by
  intro p1176 n768
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p916 p1176 n768

theorem c105793 (m : Model) : ¬ m.v 157 ≤ m.v 239 → m.v 13 ≤ m.v 239 → False := by
  intro n780 p1213
  have p916 : m.v 157 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99776 m tmp)
  exact neg_trans p916 p1213 n780

theorem c105800 (m : Model) : m.v 19 ≤ m.v 165 → ¬ m.v 157 ≤ m.v 165 → False := by
  intro p1840 n734
  have p225 : m.v 157 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99670 m tmp)
  exact neg_trans p225 p1840 n734

theorem c105806 (m : Model) : m.v 19 ≤ m.v 229 → ¬ m.v 157 ≤ m.v 229 → False := by
  intro p1618 n730
  have p225 : m.v 157 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99670 m tmp)
  exact neg_trans p225 p1618 n730

theorem c105829 (m : Model) : m.v 21 ≤ m.v 158 → ¬ m.v 157 ≤ m.v 158 → False := by
  intro p1963 n774
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  exact neg_trans p223 p1963 n774

theorem c105830 (m : Model) : ¬ m.v 157 ≤ m.v 159 → m.v 21 ≤ m.v 159 → False := by
  intro n786 p2000
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  exact neg_trans p223 p2000 n786

theorem c105838 (m : Model) : m.v 21 ≤ m.v 238 → ¬ m.v 157 ≤ m.v 238 → False := by
  intro p1546 n768
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  exact neg_trans p223 p1546 n768

theorem c105839 (m : Model) : ¬ m.v 157 ≤ m.v 239 → m.v 21 ≤ m.v 239 → False := by
  intro n780 p1583
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  exact neg_trans p223 p1583 n780

theorem c105847 (m : Model) : ¬ m.v 157 ≤ m.v 28 → m.v 29 ≤ m.v 28 → False := by
  intro n1631 p354
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p354 n1631

theorem c105850 (m : Model) : ¬ m.v 157 ≤ m.v 37 → m.v 29 ≤ m.v 37 → False := by
  intro n1496 p351
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p351 n1496

theorem c105853 (m : Model) : m.v 29 ≤ m.v 83 → ¬ m.v 157 ≤ m.v 83 → False := by
  intro p1011 n493
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p1011 n493

theorem c105854 (m : Model) : m.v 29 ≤ m.v 85 → ¬ m.v 157 ≤ m.v 85 → False := by
  intro p940 n491
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p940 n491

theorem c105862 (m : Model) : m.v 29 ≤ m.v 158 → ¬ m.v 157 ≤ m.v 158 → False := by
  intro p1741 n774
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p1741 n774

theorem c105863 (m : Model) : m.v 29 ≤ m.v 159 → ¬ m.v 157 ≤ m.v 159 → False := by
  intro p1778 n786
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p1778 n786

theorem c105864 (m : Model) : m.v 29 ≤ m.v 165 → ¬ m.v 157 ≤ m.v 165 → False := by
  intro p1482 n734
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p1482 n734

theorem c105865 (m : Model) : m.v 29 ≤ m.v 174 → ¬ m.v 157 ≤ m.v 174 → False := by
  intro p1558 n772
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p1558 n772

theorem c105866 (m : Model) : ¬ m.v 157 ≤ m.v 175 → m.v 29 ≤ m.v 175 → False := by
  intro n784 p1595
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p221 p1595 n784

theorem c105877 (m : Model) : ¬ m.v 157 ≤ m.v 23 → m.v 157 ≤ m.v 31 → False := by
  intro n2014 p1792
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p1792 p253 n2014

theorem c105888 (m : Model) : ¬ m.v 157 ≤ m.v 28 → m.v 157 ≤ m.v 156 → False := by
  intro n1631 p737
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p737 p208 n1631

theorem c105891 (m : Model) : ¬ m.v 157 ≤ m.v 23 → m.v 157 ≤ m.v 159 → False := by
  intro n2014 p786
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p786 p249 n2014

theorem c105892 (m : Model) : ¬ m.v 157 ≤ m.v 31 → m.v 157 ≤ m.v 159 → False := by
  intro n1792 p786
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p786 p247 n1792

theorem c105902 (m : Model) : m.v 10 ≤ m.v 174 → ¬ m.v 158 ≤ m.v 174 → False := by
  intro p1357 n770
  have p1173 : m.v 158 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99749 m tmp)
  exact neg_trans p1173 p1357 n770

theorem c105907 (m : Model) : m.v 11 ≤ m.v 55 → ¬ m.v 158 ≤ m.v 55 → False := by
  intro p2763 n1611
  have p1025 : m.v 158 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99676 m tmp)
  exact neg_trans p1025 p2763 n1611

theorem c105914 (m : Model) : m.v 11 ≤ m.v 238 → ¬ m.v 158 ≤ m.v 238 → False := by
  intro p1359 n766
  have p1025 : m.v 158 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99676 m tmp)
  exact neg_trans p1025 p1359 n766

theorem c105937 (m : Model) : m.v 14 ≤ m.v 174 → ¬ m.v 158 ≤ m.v 174 → False := by
  intro p991 n770
  have p918 : m.v 158 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99677 m tmp)
  exact neg_trans p918 p991 n770

theorem c105940 (m : Model) : m.v 14 ≤ m.v 238 → ¬ m.v 158 ≤ m.v 238 → False := by
  intro p1139 n766
  have p918 : m.v 158 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99677 m tmp)
  exact neg_trans p918 p1139 n766

theorem c105947 (m : Model) : ¬ m.v 158 ≤ m.v 55 → m.v 19 ≤ m.v 55 → False := by
  intro n1611 p3133
  have p238 : m.v 158 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99615 m tmp)
  exact neg_trans p238 p3133 n1611

theorem c105951 (m : Model) : m.v 19 ≤ m.v 174 → ¬ m.v 158 ≤ m.v 174 → False := by
  intro p1951 n770
  have p238 : m.v 158 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99615 m tmp)
  exact neg_trans p238 p1951 n770

theorem c105957 (m : Model) : m.v 19 ≤ m.v 238 → ¬ m.v 158 ≤ m.v 238 → False := by
  intro p1729 n766
  have p238 : m.v 158 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99615 m tmp)
  exact neg_trans p238 p1729 n766

theorem c105986 (m : Model) : m.v 22 ≤ m.v 238 → ¬ m.v 158 ≤ m.v 238 → False := by
  intro p1509 n766
  have p236 : m.v 158 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99614 m tmp)
  exact neg_trans p236 p1509 n766

theorem c106014 (m : Model) : m.v 30 ≤ m.v 174 → ¬ m.v 158 ≤ m.v 174 → False := by
  intro p1521 n770
  have p234 : m.v 158 ≤ m.v 30 := Classical.byContradiction (fun tmp => c99613 m tmp)
  exact neg_trans p234 p1521 n770

theorem c106036 (m : Model) : ¬ m.v 158 ≤ m.v 28 → m.v 158 ≤ m.v 156 → False := by
  intro n1668 p749
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p749 p208 n1668

theorem c106038 (m : Model) : ¬ m.v 158 ≤ m.v 29 → m.v 158 ≤ m.v 157 → False := by
  intro n1742 p773
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p773 p221 n1742

theorem c106039 (m : Model) : ¬ m.v 158 ≤ m.v 23 → m.v 158 ≤ m.v 159 → False := by
  intro n2051 p798
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p798 p249 n2051

theorem c106040 (m : Model) : ¬ m.v 158 ≤ m.v 31 → m.v 158 ≤ m.v 159 → False := by
  intro n1829 p798
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p798 p247 n1829

theorem c106041 (m : Model) : m.v 10 ≤ m.v 39 → ¬ m.v 159 ≤ m.v 39 → False := by
  intro p2430 n1500
  have p1210 : m.v 159 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99689 m tmp)
  exact neg_trans p1210 p2430 n1500

theorem c106049 (m : Model) : m.v 10 ≤ m.v 167 → ¬ m.v 159 ≤ m.v 167 → False := by
  intro p1320 n758
  have p1210 : m.v 159 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99689 m tmp)
  exact neg_trans p1210 p1320 n758

theorem c106051 (m : Model) : m.v 10 ≤ m.v 175 → ¬ m.v 159 ≤ m.v 175 → False := by
  intro p1394 n782
  have p1210 : m.v 159 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99689 m tmp)
  exact neg_trans p1210 p1394 n782

theorem c106053 (m : Model) : m.v 11 ≤ m.v 39 → ¬ m.v 159 ≤ m.v 39 → False := by
  intro p2652 n1500
  have p1062 : m.v 159 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99621 m tmp)
  exact neg_trans p1062 p2652 n1500

theorem c106061 (m : Model) : m.v 11 ≤ m.v 231 → ¬ m.v 159 ≤ m.v 231 → False := by
  intro p1322 n754
  have p1062 : m.v 159 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99621 m tmp)
  exact neg_trans p1062 p1322 n754

theorem c106063 (m : Model) : m.v 11 ≤ m.v 239 → ¬ m.v 159 ≤ m.v 239 → False := by
  intro p1396 n778
  have p1062 : m.v 159 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99621 m tmp)
  exact neg_trans p1062 p1396 n778

theorem c106072 (m : Model) : ¬ m.v 159 ≤ m.v 47 → m.v 15 ≤ m.v 47 → False := by
  intro n1537 p189
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p189 n1537

theorem c106073 (m : Model) : ¬ m.v 159 ≤ m.v 55 → m.v 15 ≤ m.v 55 → False := by
  intro n1574 p202
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p202 n1574

theorem c106074 (m : Model) : m.v 15 ≤ m.v 83 → ¬ m.v 159 ≤ m.v 83 → False := by
  intro p1603 n517
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p1603 n517

theorem c106084 (m : Model) : ¬ m.v 159 ≤ m.v 167 → m.v 15 ≤ m.v 167 → False := by
  intro n758 p956
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p956 n758

theorem c106085 (m : Model) : ¬ m.v 159 ≤ m.v 175 → m.v 15 ≤ m.v 175 → False := by
  intro n782 p993
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p993 n782

theorem c106087 (m : Model) : m.v 15 ≤ m.v 231 → ¬ m.v 159 ≤ m.v 231 → False := by
  intro p1104 n754
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p1104 n754

theorem c106088 (m : Model) : m.v 15 ≤ m.v 239 → ¬ m.v 159 ≤ m.v 239 → False := by
  intro p1141 n778
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p920 p1141 n778

theorem c106098 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 159 ≤ m.v 167 → False := by
  intro p1914 n758
  have p251 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99579 m tmp)
  exact neg_trans p251 p1914 n758

theorem c106100 (m : Model) : m.v 19 ≤ m.v 175 → ¬ m.v 159 ≤ m.v 175 → False := by
  intro p1988 n782
  have p251 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99579 m tmp)
  exact neg_trans p251 p1988 n782

theorem c106104 (m : Model) : m.v 19 ≤ m.v 231 → ¬ m.v 159 ≤ m.v 231 → False := by
  intro p1692 n754
  have p251 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99579 m tmp)
  exact neg_trans p251 p1692 n754

theorem c106106 (m : Model) : m.v 19 ≤ m.v 239 → ¬ m.v 159 ≤ m.v 239 → False := by
  intro p1766 n778
  have p251 : m.v 159 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99579 m tmp)
  exact neg_trans p251 p1766 n778

theorem c106117 (m : Model) : ¬ m.v 159 ≤ m.v 83 → m.v 23 ≤ m.v 83 → False := by
  intro n517 p1233
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p1233 n517

theorem c106124 (m : Model) : m.v 23 ≤ m.v 156 → ¬ m.v 159 ≤ m.v 156 → False := by
  intro p1939 n761
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p1939 n761

theorem c106125 (m : Model) : m.v 23 ≤ m.v 157 → ¬ m.v 159 ≤ m.v 157 → False := by
  intro p2013 n785
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p2013 n785

theorem c106126 (m : Model) : m.v 23 ≤ m.v 158 → ¬ m.v 159 ≤ m.v 158 → False := by
  intro p2050 n797
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p2050 n797

theorem c106129 (m : Model) : ¬ m.v 159 ≤ m.v 167 → m.v 23 ≤ m.v 167 → False := by
  intro n758 p292
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p292 n758

theorem c106133 (m : Model) : ¬ m.v 159 ≤ m.v 231 → m.v 23 ≤ m.v 231 → False := by
  intro n754 p1474
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p1474 n754

theorem c106134 (m : Model) : ¬ m.v 159 ≤ m.v 239 → m.v 23 ≤ m.v 239 → False := by
  intro n778 p1511
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p249 p1511 n778

theorem c106149 (m : Model) : ¬ m.v 159 ≤ m.v 47 → m.v 31 ≤ m.v 47 → False := by
  intro n1537 p405
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p405 n1537

theorem c106151 (m : Model) : ¬ m.v 159 ≤ m.v 83 → m.v 31 ≤ m.v 83 → False := by
  intro n517 p1085
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p1085 n517

theorem c106152 (m : Model) : ¬ m.v 159 ≤ m.v 87 → m.v 31 ≤ m.v 87 → False := by
  intro n515 p944
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p944 n515

theorem c106159 (m : Model) : m.v 31 ≤ m.v 156 → ¬ m.v 159 ≤ m.v 156 → False := by
  intro p1717 n761
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p1717 n761

theorem c106160 (m : Model) : m.v 31 ≤ m.v 157 → ¬ m.v 159 ≤ m.v 157 → False := by
  intro p1791 n785
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p1791 n785

theorem c106162 (m : Model) : ¬ m.v 159 ≤ m.v 167 → m.v 31 ≤ m.v 167 → False := by
  intro n758 p1486
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p1486 n758

theorem c106163 (m : Model) : ¬ m.v 159 ≤ m.v 175 → m.v 31 ≤ m.v 175 → False := by
  intro n782 p1523
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p1523 n782

theorem c106165 (m : Model) : m.v 31 ≤ m.v 229 → ¬ m.v 159 ≤ m.v 229 → False := by
  intro p2126 n3236
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p2126 n3236

theorem c106167 (m : Model) : ¬ m.v 159 ≤ m.v 231 → m.v 31 ≤ m.v 231 → False := by
  intro n754 p373
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p247 p373 n754

theorem c106184 (m : Model) : m.v 159 ≤ m.v 156 → ¬ m.v 159 ≤ m.v 28 → False := by
  intro p761 n1705
  have p208 : m.v 156 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99732 m tmp)
  exact neg_trans p761 p208 n1705

theorem c106186 (m : Model) : ¬ m.v 159 ≤ m.v 29 → m.v 159 ≤ m.v 157 → False := by
  intro n1779 p785
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p785 p221 n1779

theorem c106251 (m : Model) : ¬ m.v 165 ≤ m.v 23 → m.v 165 ≤ m.v 159 → False := by
  intro n2125 p3385
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p3385 p249 n2125

theorem c106300 (m : Model) : ¬ m.v 166 ≤ m.v 12 → m.v 166 ≤ m.v 156 → False := by
  intro n1027 p747
  have p914 : m.v 156 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99817 m tmp)
  exact neg_trans p747 p914 n1027

theorem c106308 (m : Model) : ¬ m.v 166 ≤ m.v 14 → m.v 166 ≤ m.v 158 → False := by
  intro n955 p745
  have p918 : m.v 158 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99677 m tmp)
  exact neg_trans p745 p918 n955

theorem c106374 (m : Model) : m.v 167 ≤ m.v 159 → ¬ m.v 167 ≤ m.v 15 → False := by
  intro p757 n957
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p757 p920 n957

theorem c106377 (m : Model) : ¬ m.v 167 ≤ m.v 31 → m.v 167 ≤ m.v 159 → False := by
  intro n1487 p757
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p757 p247 n1487

theorem c106457 (m : Model) : m.v 175 ≤ m.v 29 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro p1596 n321
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p1596 p227 n321

theorem c106481 (m : Model) : m.v 175 ≤ m.v 93 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro p2336 n321
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p2336 p928 n321

theorem c106486 (m : Model) : m.v 175 ≤ m.v 95 → ¬ m.v 175 ≤ m.v 23 → False := by
  intro p2264 n319
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p2264 p932 n319

theorem c106500 (m : Model) : m.v 175 ≤ m.v 159 → ¬ m.v 175 ≤ m.v 15 → False := by
  intro p781 n994
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p781 p920 n994

theorem c106503 (m : Model) : m.v 175 ≤ m.v 159 → ¬ m.v 175 ≤ m.v 31 → False := by
  intro p781 n1524
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p781 p247 n1524

theorem c106512 (m : Model) : m.v 183 ≤ m.v 22 → ¬ m.v 183 ≤ m.v 14 → False := by
  intro p335 n1068
  have p52 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99703 m tmp)
  exact neg_trans p335 p52 n1068

theorem c106515 (m : Model) : m.v 183 ≤ m.v 23 → ¬ m.v 183 ≤ m.v 15 → False := by
  intro p333 n1031
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p333 p65 n1031

theorem c106544 (m : Model) : m.v 183 ≤ m.v 94 → ¬ m.v 183 ≤ m.v 22 → False := by
  intro p2338 n335
  have p930 : m.v 94 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99723 m tmp)
  exact neg_trans p2338 p930 n335

theorem c106549 (m : Model) : m.v 183 ≤ m.v 95 → ¬ m.v 183 ≤ m.v 23 → False := by
  intro p2301 n333
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p2301 p932 n333

theorem c106582 (m : Model) : m.v 229 ≤ m.v 29 → ¬ m.v 229 ≤ m.v 19 → False := by
  intro p346 n1619
  have p229 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99672 m tmp)
  exact neg_trans p346 p229 n1619

theorem c106629 (m : Model) : m.v 229 ≤ m.v 159 → ¬ m.v 229 ≤ m.v 31 → False := by
  intro p3237 n2127
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p3237 p247 n2127

theorem c106692 (m : Model) : m.v 230 ≤ m.v 159 → ¬ m.v 230 ≤ m.v 31 → False := by
  intro p3274 n2164
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p3274 p247 n2164

theorem c106700 (m : Model) : m.v 231 ≤ m.v 23 → ¬ m.v 231 ≤ m.v 15 → False := by
  intro p1475 n1105
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p1475 p65 n1105

theorem c106731 (m : Model) : ¬ m.v 231 ≤ m.v 29 → m.v 231 ≤ m.v 93 → False := by
  intro n2114 p2854
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p2854 p86 n2114

theorem c106736 (m : Model) : ¬ m.v 231 ≤ m.v 15 → m.v 231 ≤ m.v 95 → False := by
  intro n1105 p626
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p626 p116 n1105

theorem c106738 (m : Model) : ¬ m.v 231 ≤ m.v 23 → m.v 231 ≤ m.v 95 → False := by
  intro n1475 p626
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p626 p932 n1475

theorem c106752 (m : Model) : ¬ m.v 231 ≤ m.v 15 → m.v 231 ≤ m.v 159 → False := by
  intro n1105 p753
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p753 p920 n1105

theorem c106754 (m : Model) : ¬ m.v 231 ≤ m.v 23 → m.v 231 ≤ m.v 159 → False := by
  intro n1475 p753
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p753 p249 n1475

theorem c106818 (m : Model) : m.v 238 ≤ m.v 159 → ¬ m.v 238 ≤ m.v 31 → False := by
  intro p3311 n2201
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p3311 p247 n2201

theorem c106873 (m : Model) : m.v 239 ≤ m.v 157 → ¬ m.v 239 ≤ m.v 29 → False := by
  intro p779 n402
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p779 p221 n402

theorem c106878 (m : Model) : ¬ m.v 239 ≤ m.v 15 → m.v 239 ≤ m.v 159 → False := by
  intro n1142 p777
  have p920 : m.v 159 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99622 m tmp)
  exact neg_trans p777 p920 n1142

theorem c106880 (m : Model) : ¬ m.v 239 ≤ m.v 23 → m.v 239 ≤ m.v 159 → False := by
  intro n1512 p777
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p777 p249 n1512

theorem c106881 (m : Model) : m.v 239 ≤ m.v 159 → ¬ m.v 239 ≤ m.v 31 → False := by
  intro p777 n400
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p777 p247 n400

theorem c106998 (m : Model) : m.v 303 ≤ m.v 93 → ¬ m.v 303 ≤ m.v 29 → False := by
  intro p2657 n1917
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p2657 p86 n1917

theorem c107080 (m : Model) : ¬ m.v 30 = m.v 86 → m.v 15 ≤ m.v 83 → m.v 23 ≤ m.v 83 → m.v 15 ≤ m.v 19 → ¬ m.v 30 = m.v 83 → m.hi 119 → False := by
  intro n947 p1603 p1233 p2343 n1047 p181
  have n1183 : ¬ m.v 19 = m.v 86 := (fun tmp => c99752 m tmp)
  have n1035 : ¬ m.v 19 = m.v 94 := (fun tmp => c99751 m tmp)
  have n1171 : ¬ m.v 10 = m.v 158 := (fun tmp => c99748 m tmp)
  have n1023 : ¬ m.v 11 = m.v 158 := (fun tmp => c99747 m tmp)
  have n922 : ¬ m.v 14 = m.v 158 := (fun tmp => c99687 m tmp)
  have n1553 : ¬ m.v 11 = m.v 86 := (fun tmp => c99783 m tmp)
  have n2293 : ¬ m.v 11 = m.v 22 := (fun tmp => c99782 m tmp)
  have n934 : ¬ m.v 22 = m.v 94 := (fun tmp => c99629 m tmp)
  have n2281 : ¬ m.v 10 = m.v 30 := (fun tmp => c99750 m tmp)
  have n1541 : ¬ m.v 10 = m.v 94 := (fun tmp => c99781 m tmp)
  exact c99469 m p181 n1047 n1183 n1035 n1171 n1023 n922 n1553 n2293 n934 n2281 n1541 p1233 p2343 n947 p1603

theorem c107081 (m : Model) : ¬ m.v 30 = m.v 86 → ¬ m.v 83 ≤ m.v 14 → ¬ m.v 22 = m.v 83 → ¬ m.v 30 = m.v 83 → False := by
  intro n947 n1567 n1195 n1047
  have n1183 : ¬ m.v 19 = m.v 86 := (fun tmp => c99752 m tmp)
  have n1035 : ¬ m.v 19 = m.v 94 := (fun tmp => c99751 m tmp)
  have n1171 : ¬ m.v 10 = m.v 158 := (fun tmp => c99748 m tmp)
  have n1023 : ¬ m.v 11 = m.v 158 := (fun tmp => c99747 m tmp)
  have n922 : ¬ m.v 14 = m.v 158 := (fun tmp => c99687 m tmp)
  have n1553 : ¬ m.v 11 = m.v 86 := (fun tmp => c99783 m tmp)
  have n2293 : ¬ m.v 11 = m.v 22 := (fun tmp => c99782 m tmp)
  have n934 : ¬ m.v 22 = m.v 94 := (fun tmp => c99629 m tmp)
  have n2281 : ¬ m.v 10 = m.v 30 := (fun tmp => c99750 m tmp)
  have n1541 : ¬ m.v 10 = m.v 94 := (fun tmp => c99781 m tmp)
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  exact c99470 m n1567 n1195 n1047 n1183 n1035 n1171 n1023 n922 n1553 n2293 n934 n2281 n1541 p4 n947

theorem c107085 (m : Model) : ¬ m.v 30 = m.v 86 → m.v 13 = m.v 19 → ¬ m.v 12 = m.v 23 → ¬ m.v 10 = m.v 39 → ¬ m.v 12 = m.v 87 → ¬ m.v 10 = m.v 103 → m.v 39 ≤ m.v 10 → m.v 39 ≤ m.v 12 → m.v 39 ≤ m.v 15 → ¬ m.v 83 ≤ m.v 103 → ¬ m.v 13 ≤ m.v 14 → ¬ m.v 14 ≤ m.v 15 → ¬ m.v 30 = m.v 83 → ¬ m.v 28 = m.v 83 → m.v 23 ≤ m.v 83 → ¬ m.v 15 = m.v 84 → ¬ m.v 23 = m.v 84 → ¬ m.v 83 ≤ m.v 87 → ¬ m.v 12 ≤ m.v 13 → ¬ m.v 39 = m.v 84 → ¬ m.v 39 = m.v 87 → m.v 166 ≤ m.v 83 → ¬ m.v 28 = m.v 84 → m.v 103 ≤ m.v 167 → False := by
  intro n947 p2268 n2441 n2429 n1701 n1689 p2431 p163 p161 n3024 n179 n206 n1047 n973 p1233 n1713 n1343 n524 n138 n1094 n985 p2618 n936 p550
  have n1171 : ¬ m.v 10 = m.v 158 := (fun tmp => c99748 m tmp)
  have n1023 : ¬ m.v 11 = m.v 158 := (fun tmp => c99747 m tmp)
  have n922 : ¬ m.v 14 = m.v 158 := (fun tmp => c99687 m tmp)
  have n2293 : ¬ m.v 11 = m.v 22 := (fun tmp => c99782 m tmp)
  have n1183 : ¬ m.v 19 = m.v 86 := (fun tmp => c99752 m tmp)
  have n1553 : ¬ m.v 11 = m.v 86 := (fun tmp => c99783 m tmp)
  have n1035 : ¬ m.v 19 = m.v 94 := (fun tmp => c99751 m tmp)
  have n2281 : ¬ m.v 10 = m.v 30 := (fun tmp => c99750 m tmp)
  have n1541 : ¬ m.v 10 = m.v 94 := (fun tmp => c99781 m tmp)
  have n1479 : ¬ m.v 11 = m.v 84 := (fun tmp => c99840 m tmp)
  have n2219 : ¬ m.v 11 = m.v 20 := (fun tmp => c99839 m tmp)
  have n1467 : ¬ m.v 10 = m.v 92 := (fun tmp => c99838 m tmp)
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  have n1109 : ¬ m.v 19 = m.v 84 := (fun tmp => c99830 m tmp)
  have n2207 : ¬ m.v 10 = m.v 28 := (fun tmp => c99828 m tmp)
  have n1097 : ¬ m.v 10 = m.v 156 := (fun tmp => c99826 m tmp)
  have n912 : ¬ m.v 12 = m.v 156 := (fun tmp => c99685 m tmp)
  have n961 : ¬ m.v 19 = m.v 92 := (fun tmp => c99829 m tmp)
  have n949 : ¬ m.v 11 = m.v 156 := (fun tmp => c99825 m tmp)
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact c99479 m p2268 n2441 n1701 n2429 p2431 n1689 p2618 p163 p161 n3024 n179 n206 n1171 n1023 n922 n2293 n1183 n1553 n1047 n973 n1035 n2281 n1541 p1233 n1713 n1343 n524 n1479 n2219 n1467 p4 n1109 n2207 n1097 n912 n961 n949 n138 p932 n1094 n985 n947 n936 p550

theorem c107086 (m : Model) : m.v 31 = m.v 87 → m.v 15 ≤ m.v 83 → m.v 166 ≤ m.v 119 → m.hi 679 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p948 p1603 p2462 p287 n272
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact c99480 m n272 p1603 p932 p948 p2462 p287

theorem c107087 (m : Model) : m.v 13 ≤ m.v 83 → ¬ m.v 30 = m.v 86 → ¬ m.v 13 ≤ m.v 22 → ¬ m.v 13 ≤ m.v 30 → ¬ m.v 13 ≤ m.v 14 → False := by
  intro p1529 n947 n2479 n2701 n179
  have n1553 : ¬ m.v 11 = m.v 86 := (fun tmp => c99783 m tmp)
  have n1183 : ¬ m.v 19 = m.v 86 := (fun tmp => c99752 m tmp)
  have n1035 : ¬ m.v 19 = m.v 94 := (fun tmp => c99751 m tmp)
  have n1541 : ¬ m.v 10 = m.v 94 := (fun tmp => c99781 m tmp)
  have n934 : ¬ m.v 22 = m.v 94 := (fun tmp => c99629 m tmp)
  have n922 : ¬ m.v 14 = m.v 158 := (fun tmp => c99687 m tmp)
  have n2293 : ¬ m.v 11 = m.v 22 := (fun tmp => c99782 m tmp)
  have n2281 : ¬ m.v 10 = m.v 30 := (fun tmp => c99750 m tmp)
  have n1171 : ¬ m.v 10 = m.v 158 := (fun tmp => c99748 m tmp)
  have n1023 : ¬ m.v 11 = m.v 158 := (fun tmp => c99747 m tmp)
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  exact c99481 m p1529 n947 n2479 n2701 n179 n1553 n1183 n1035 n1541 n934 n922 n2293 n2281 n1171 n1023 p4

theorem c107089 (m : Model) : ¬ m.v 39 = m.v 87 → ¬ m.v 23 = m.v 84 → m.v 39 ≤ m.v 10 → ¬ m.v 20 ≤ m.v 15 → ¬ m.v 39 = m.v 84 → ¬ m.v 15 = m.v 20 → ¬ m.v 10 = m.v 103 → ¬ m.v 12 = m.v 87 → ¬ m.v 10 = m.v 39 → ¬ m.v 12 = m.v 23 → m.v 39 ≤ m.v 15 → ¬ m.v 15 = m.v 84 → False := by
  intro n985 n1343 p2431 n2455 n1094 n2453 n1689 n1701 n2429 n2441 p161 n1713
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact c99484 m n2455 n2453 p2431 p161 n1094 n1343 n1689 n1701 n2429 n2441 n985 p65 p61 n1713

theorem c107098 (m : Model) : m.v 95 ≤ m.v 229 → ¬ m.hi 1253 → m.v 87 = m.v 101 → False := by
  intro p2866 n597 p3240
  have n730 : ¬ m.v 157 ≤ m.v 229 := (fun tmp => c785 m n597 tmp)
  have p729 : m.v 229 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n730 tmp)
  have n738 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c793 m n597 tmp)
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
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n2682 : ¬ m.v 229 ≤ m.v 111 := (fun tmp => neg_trans p2866 tmp n657)
  have n2532 : ¬ m.v 157 ≤ m.v 95 := (fun tmp => neg_trans tmp p2866 n730)
  have n2349 : ¬ m.v 157 ≤ m.v 111 := (fun tmp => neg_trans p729 tmp n2682)
  have p2353 : m.v 111 = m.v 157 := Classical.byContradiction (fun tmp => c99873 m n2532 tmp n738 p3240)
  exact neg_eq_right p2353 n2349

theorem c107099 (m : Model) : ¬ m.v 157 ≤ m.v 95 → ¬ m.v 156 ≤ m.v 157 → m.v 87 = m.v 101 → False := by
  intro n2532 n738 p3240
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
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have p656 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n657 tmp)
  have n2349 : ¬ m.v 157 ≤ m.v 111 := (fun tmp => neg_trans tmp p656 n2532)
  have p2353 : m.v 111 = m.v 157 := Classical.byContradiction (fun tmp => c99873 m n2532 tmp n738 p3240)
  exact neg_eq_right p2353 n2349

theorem c107100 (m : Model) : ¬ m.v 111 ≤ m.v 229 → ¬ m.v 95 = m.v 229 → m.v 87 = m.v 101 → False := by
  intro n2681 n2871 p3240
  have n2613 : ¬ m.v 111 = m.v 231 := (fun tmp => c99870 m tmp p3240)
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
  have n2686 : ¬ m.v 111 = m.v 229 := (fun tmp => neg_eq_left tmp n2681)
  have n2755 : ¬ m.v 103 ≤ m.v 229 := (fun tmp => neg_trans p695 tmp n2681)
  have p2760 : m.v 103 = m.v 229 := Classical.byContradiction (fun tmp => c7327 m n2588 n2600 n2613 n2661 n2673 n2686 n2735 n2747 tmp n2846 n2858 n2871 n3363 n3375 n3388)
  exact neg_eq_left p2760 n2755

theorem c107102 (m : Model) : ¬ m.v 159 ≤ m.v 230 → ¬ m.v 183 = m.v 231 → ¬ m.v 174 = m.v 239 → ¬ m.v 175 = m.v 247 → ¬ m.v 159 = m.v 375 → ¬ m.v 166 = m.v 231 → ¬ m.v 167 = m.v 247 → ¬ m.v 159 = m.v 311 → ¬ m.v 158 = m.v 167 → ¬ m.v 158 = m.v 231 → ¬ m.v 158 = m.v 175 → ¬ m.v 158 = m.v 239 → ¬ m.v 157 = m.v 375 → ¬ m.v 158 = m.v 375 → ¬ m.v 102 = m.v 231 → ¬ m.v 102 = m.v 167 → ¬ m.v 156 = m.v 311 → ¬ m.v 158 = m.v 311 → ¬ m.v 94 = m.v 311 → ¬ m.v 95 = m.v 311 → ¬ m.v 87 = m.v 311 → ¬ m.v 92 = m.v 311 → ¬ m.v 84 = m.v 311 → ¬ m.v 86 = m.v 311 → ¬ m.v 94 = m.v 103 → ¬ m.v 94 = m.v 231 → ¬ m.v 94 = m.v 159 → ¬ m.v 156 = m.v 247 → ¬ m.v 157 = m.v 247 → ¬ m.v 174 = m.v 247 → ¬ m.v 166 = m.v 247 → ¬ m.v 102 = m.v 247 → ¬ m.v 87 = m.v 247 → ¬ m.v 92 = m.v 247 → ¬ m.v 86 = m.v 247 → ¬ m.v 83 = m.v 247 → ¬ m.v 103 = m.v 247 → ¬ m.v 103 = m.v 183 → ¬ m.v 156 = m.v 183 → ¬ m.v 157 = m.v 183 → ¬ m.v 183 = m.v 230 → ¬ m.v 102 = m.v 183 → ¬ m.v 94 = m.v 183 → ¬ m.v 95 = m.v 183 → ¬ m.v 119 = m.v 158 → ¬ m.v 119 = m.v 230 → ¬ m.v 119 = m.v 166 → ¬ m.v 183 = m.v 238 → m.v 119 ≤ m.v 230 → m.v 229 ≤ m.v 103 → m.v 103 ≤ m.v 229 → ¬ m.hi 1263 → m.v 87 = m.v 101 → False := by
  intro n3273 n3020 n3155 n3081 n3069 n3154 n3007 n2995 n3413 n3265 n3450 n3302 n3143 n3106 n2784 n2562 n3142 n3032 n2662 n2625 n2403 n2772 n2550 n2440 n3412 n2895 n2561 n3253 n3290 n3118 n3044 n2674 n2292 n2883 n2329 n2549 n2637 n2415 n3401 n3438 n3057 n2452 n2341 n2304 n2354 n2687 n2465 n3131 p2683 p2756 p2755 n649 p3240
  have n623 : ¬ m.hi 1255 := (fun tmp => c808 m tmp n649)
  have n610 : ¬ m.hi 1254 := (fun tmp => c795 m tmp n623)
  have n597 : ¬ m.hi 1253 := (fun tmp => c781 m tmp n610)
  have n2866 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => c107098 m tmp n597 p3240)
  have n2871 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n2866)
  have n812 : ¬ m.hi 1839 := (fun tmp => c99848 m tmp n2871 p3240)
  have n799 : ¬ m.hi 1838 := (fun tmp => c917 m tmp n812)
  have n862 : ¬ m.v 229 ≤ m.v 230 := (fun tmp => c929 m n799 tmp)
  have n2792 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => neg_trans p2756 tmp n862)
  have n2797 : ¬ m.v 103 = m.v 230 := (fun tmp => neg_eq_left tmp n2792)
  have n858 : ¬ m.v 230 ≤ m.v 238 := (fun tmp => c925 m n799 tmp)
  have p857 : m.v 238 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total n858 tmp)
  have n688 : ¬ m.hi 1327 := (fun tmp => c876 m tmp n812)
  have n675 : ¬ m.hi 1326 := (fun tmp => c863 m tmp n688)
  have n807 : ¬ m.v 166 ≤ m.v 174 := (fun tmp => c871 m n675 tmp)
  have n636 : ¬ m.hi 1262 := (fun tmp => c822 m tmp n649)
  have n774 : ¬ m.v 157 ≤ m.v 158 := (fun tmp => c834 m n636 tmp)
  have p773 : m.v 158 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n774 tmp)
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
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n738 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c793 m n597 tmp)
  have p2532 : m.v 157 ≤ m.v 95 := Classical.byContradiction (fun tmp => c107099 m tmp n738 p3240)
  have n2753 : ¬ m.v 87 ≤ m.v 157 := (fun tmp => neg_trans tmp p2532 n520)
  have n2790 : ¬ m.v 87 ≤ m.v 158 := (fun tmp => neg_trans tmp p773 n2753)
  have n2796 : ¬ m.v 87 = m.v 158 := (fun tmp => neg_eq_left tmp n2790)
  have n742 : ¬ m.v 158 ≤ m.v 230 := (fun tmp => c799 m n610 tmp)
  have n3186 : ¬ m.v 157 ≤ m.v 230 := (fun tmp => neg_trans p773 tmp n742)
  have n2903 : ¬ m.v 95 ≤ m.v 230 := (fun tmp => neg_trans p2532 tmp n3186)
  have n2908 : ¬ m.v 95 = m.v 230 := (fun tmp => neg_eq_left tmp n2903)
  have n2568 : ¬ m.v 95 ≤ m.v 158 := (fun tmp => neg_trans p2532 tmp n774)
  have n2574 : ¬ m.v 95 = m.v 158 := (fun tmp => neg_eq_left tmp n2568)
  have n752 : ¬ m.v 167 ≤ m.v 231 := (fun tmp => c810 m n623 tmp)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have n329 : ¬ m.hi 695 := (fun tmp => c99857 m tmp p3240)
  have n596 : ¬ m.v 86 ≤ m.v 87 := (fun tmp => c638 m n329 tmp)
  have n3258 : ¬ m.v 86 ≤ m.v 103 := (fun tmp => neg_trans tmp p555 n596)
  have n3264 : ¬ m.v 86 = m.v 103 := (fun tmp => neg_eq_left tmp n3258)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have p551 : m.v 167 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have n2888 : ¬ m.v 86 ≤ m.v 167 := (fun tmp => neg_trans tmp p551 n596)
  have n2894 : ¬ m.v 86 = m.v 167 := (fun tmp => neg_eq_left tmp n2888)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have n3147 : ¬ m.v 86 ≤ m.v 95 := (fun tmp => neg_trans tmp p519 n596)
  have n3153 : ¬ m.v 86 = m.v 95 := (fun tmp => neg_eq_left tmp n3147)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have p515 : m.v 159 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n516 tmp)
  have n2777 : ¬ m.v 86 ≤ m.v 159 := (fun tmp => neg_trans tmp p515 n596)
  have n2783 : ¬ m.v 86 = m.v 159 := (fun tmp => neg_eq_left tmp n2777)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n607 : ¬ m.v 92 ≤ m.v 101 := (fun tmp => c650 m n343 tmp)
  have p606 : m.v 101 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n607 tmp)
  have p3049 : m.v 87 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3234 p606 tmp)
  have n592 : ¬ m.v 87 ≤ m.v 119 := (fun tmp => c634 m n329 tmp)
  have n3394 : ¬ m.v 92 ≤ m.v 119 := (fun tmp => neg_trans p3049 tmp n592)
  have n3400 : ¬ m.v 92 = m.v 119 := (fun tmp => neg_eq_left tmp n3394)
  have n3246 : ¬ m.v 84 ≤ m.v 119 := (fun tmp => neg_trans p559 tmp n592)
  have n3252 : ¬ m.v 84 = m.v 119 := (fun tmp => neg_eq_left tmp n3246)
  have n3135 : ¬ m.v 83 ≤ m.v 119 := (fun tmp => neg_trans p523 tmp n592)
  have n3141 : ¬ m.v 83 = m.v 119 := (fun tmp => neg_eq_left tmp n3135)
  have n588 : ¬ m.v 87 ≤ m.v 183 := (fun tmp => c630 m n329 tmp)
  have n2876 : ¬ m.v 84 ≤ m.v 183 := (fun tmp => neg_trans p559 tmp n588)
  have n2882 : ¬ m.v 84 = m.v 183 := (fun tmp => neg_eq_left tmp n2876)
  have n2765 : ¬ m.v 83 ≤ m.v 183 := (fun tmp => neg_trans p523 tmp n588)
  have n2771 : ¬ m.v 83 = m.v 183 := (fun tmp => neg_eq_left tmp n2765)
  have p3235 : m.v 101 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p3240 tmp)
  have n273 : ¬ m.hi 678 := (fun tmp => c571 m tmp n287)
  have n538 : ¬ m.v 102 ≤ m.v 166 := (fun tmp => c573 m n273 tmp)
  have p537 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total n538 tmp)
  have n424 : ¬ m.hi 814 := (fun tmp => c727 m tmp n437)
  have n687 : ¬ m.v 101 ≤ m.v 102 := (fun tmp => c739 m n424 tmp)
  have n2483 : ¬ m.v 101 ≤ m.v 166 := (fun tmp => neg_trans tmp p537 n687)
  have n2901 : ¬ m.v 87 ≤ m.v 166 := (fun tmp => neg_trans p3235 tmp n2483)
  have n2907 : ¬ m.v 87 = m.v 166 := (fun tmp => neg_eq_left tmp n2901)
  have n3271 : ¬ m.v 87 ≤ m.v 102 := (fun tmp => neg_trans p3235 tmp n687)
  have n3277 : ¬ m.v 87 = m.v 102 := (fun tmp => neg_eq_left tmp n3271)
  have n3278 : ¬ m.v 159 = m.v 230 := (fun tmp => neg_eq_left tmp n3273)
  have n3310 : ¬ m.v 159 ≤ m.v 238 := (fun tmp => neg_trans tmp p857 n3273)
  have n2314 : ¬ m.v 159 ≤ m.v 119 := (fun tmp => neg_trans tmp p2683 n3273)
  have n3315 : ¬ m.v 159 = m.v 238 := (fun tmp => neg_eq_left tmp n3310)
  have n2317 : ¬ m.v 119 = m.v 159 := (fun tmp => neg_eq_right tmp n2314)
  have p3166 : m.v 87 = m.v 94 := Classical.byContradiction (fun tmp => c7321 m n2292 n2304 n2317 n2329 n2341 n2354 n2549 n2561 n2574 n2771 n2783 n2796 n3141 n3153 tmp)
  have n3167 : ¬ m.v 167 = m.v 230 := (fun tmp => c6468 m p3166 tmp)
  have n3168 : ¬ m.v 175 = m.v 238 := (fun tmp => c6469 m p3166 tmp)
  have p3426 : m.v 159 = m.v 166 := Classical.byContradiction (fun tmp => c7333 m n2995 n3007 n3020 n3032 n3044 n3057 n3142 n3154 n3167 n3253 n3265 n3278 n3401 n3413 tmp)
  have p3422 : m.v 166 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_eq_right p3426 tmp)
  have n3425 : ¬ m.v 95 = m.v 102 := (fun tmp => c7098 m tmp p3426)
  have n3458 : ¬ m.v 159 ≤ m.v 174 := (fun tmp => neg_trans p3422 tmp n807)
  have p2650 : m.v 119 = m.v 231 := Classical.byContradiction (fun tmp => c7328 m n2625 n2637 tmp n2662 n2674 n2687 n2772 n2784 n2797 n2883 n2895 n2908 n3400 n3412 n3425)
  have n3463 : ¬ m.v 159 = m.v 174 := (fun tmp => neg_eq_left tmp n3458)
  have p2646 : m.v 119 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2650 tmp)
  have p3094 : m.v 183 = m.v 239 := Classical.byContradiction (fun tmp => c7334 m n3069 n3081 tmp n3106 n3118 n3131 n3143 n3155 n3168 n3290 n3302 n3315 n3438 n3450 n3463)
  have n2425 : ¬ m.v 167 ≤ m.v 119 := (fun tmp => neg_trans tmp p2646 n752)
  have n2428 : ¬ m.v 119 = m.v 167 := (fun tmp => neg_eq_right tmp n2425)
  have p2575 : m.v 103 = m.v 166 := Classical.byContradiction (fun tmp => c7324 m n2403 n2415 n2428 n2440 n2452 n2465 n2550 n2562 tmp n2882 n2894 n2907 n3252 n3264 n3277)
  have p2570 : m.v 103 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_eq_left p2575 tmp)
  have p2571 : m.v 166 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_eq_right p2575 tmp)
  have p3089 : m.v 229 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_trans p2756 p2570 tmp)
  have p3088 : m.v 166 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p2571 p2755 tmp)
  have n3085 : ¬ m.outer 1262 := (fun tmp => c6283 m p3094 tmp p3089)
  exact c6284 m p3094 n3085 p3088

theorem c107103 (m : Model) : m.v 175 = m.v 231 → m.v 103 = m.v 229 → ¬ m.v 157 ≤ m.v 111 → m.v 87 = m.v 101 → False := by
  intro p2983 p2760 n2349 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have p2348 : m.v 111 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total tmp n2349)
  have p783 : m.v 175 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p573 p2348 tmp)
  have n649 : ¬ m.hi 1263 := (fun tmp => c845 m tmp p783)
  have n776 : ¬ m.v 175 ≤ m.v 239 := (fun tmp => c838 m n649 tmp)
  have p775 : m.v 239 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total n776 tmp)
  have n329 : ¬ m.hi 695 := (fun tmp => c99857 m tmp p3240)
  have n586 : ¬ m.v 119 ≤ m.v 183 := (fun tmp => c628 m n329 tmp)
  have p585 : m.v 183 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total n586 tmp)
  have n636 : ¬ m.hi 1262 := (fun tmp => c822 m tmp n649)
  have n764 : ¬ m.v 174 ≤ m.v 238 := (fun tmp => c824 m n636 tmp)
  have p763 : m.v 238 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total n764 tmp)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have n623 : ¬ m.hi 1255 := (fun tmp => c808 m tmp n649)
  have n610 : ¬ m.hi 1254 := (fun tmp => c795 m tmp n623)
  have n597 : ¬ m.hi 1253 := (fun tmp => c781 m tmp n610)
  have n738 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c793 m n597 tmp)
  have p2532 : m.v 157 ≤ m.v 95 := Classical.byContradiction (fun tmp => c107099 m tmp n738 p3240)
  have p2754 : m.v 157 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p2532 p519 tmp)
  have n2752 : ¬ m.outer 751 := (fun tmp => c5463 m p2760 tmp p2754)
  have n2758 : ¬ m.v 238 ≤ m.v 119 := (fun tmp => c5466 m p2760 n2752 tmp)
  have p2757 : m.v 119 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n2758)
  have p2535 : m.v 119 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_trans p2757 p763 tmp)
  have p847 : m.v 183 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_trans p585 p2535 tmp)
  have n714 : ¬ m.hi 1399 := (fun tmp => c913 m tmp p847)
  have n850 : ¬ m.v 174 ≤ m.v 175 := (fun tmp => c916 m n714 tmp)
  have n3151 : ¬ m.v 174 ≤ m.v 239 := (fun tmp => neg_trans tmp p775 n850)
  have n3155 : ¬ m.v 174 = m.v 239 := (fun tmp => neg_eq_left tmp n3151)
  have n766 : ¬ m.v 158 ≤ m.v 238 := (fun tmp => c826 m n636 tmp)
  have p765 : m.v 238 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_total n766 tmp)
  have p2350 : m.v 119 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_trans p2757 p765 tmp)
  have p795 : m.v 183 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_trans p585 p2350 tmp)
  have n662 : ¬ m.hi 1271 := (fun tmp => c858 m tmp p795)
  have n788 : ¬ m.v 183 ≤ m.v 247 := (fun tmp => c851 m n662 tmp)
  have p787 : m.v 247 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_total n788 tmp)
  have n846 : ¬ m.v 175 ≤ m.v 183 := (fun tmp => c912 m n714 tmp)
  have n3077 : ¬ m.v 175 ≤ m.v 247 := (fun tmp => neg_trans tmp p787 n846)
  have n3081 : ¬ m.v 175 = m.v 247 := (fun tmp => neg_eq_left tmp n3077)
  have n794 : ¬ m.v 159 ≤ m.v 183 := (fun tmp => c857 m n662 tmp)
  have p793 : m.v 183 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n794 tmp)
  have n840 : ¬ m.v 183 ≤ m.v 375 := (fun tmp => c906 m n714 tmp)
  have n3065 : ¬ m.v 159 ≤ m.v 375 := (fun tmp => neg_trans p793 tmp n840)
  have n3069 : ¬ m.v 159 = m.v 375 := (fun tmp => neg_eq_left tmp n3065)
  have n752 : ¬ m.v 167 ≤ m.v 231 := (fun tmp => c810 m n623 tmp)
  have p751 : m.v 231 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total n752 tmp)
  have n740 : ¬ m.v 166 ≤ m.v 230 := (fun tmp => c797 m n610 tmp)
  have p739 : m.v 230 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total n740 tmp)
  have n2866 : ¬ m.v 95 ≤ m.v 229 := (fun tmp => c107098 m tmp n597 p3240)
  have n2871 : ¬ m.v 95 = m.v 229 := (fun tmp => neg_eq_left tmp n2866)
  have n812 : ¬ m.hi 1839 := (fun tmp => c99848 m tmp n2871 p3240)
  have n799 : ¬ m.hi 1838 := (fun tmp => c917 m tmp n812)
  have n858 : ¬ m.v 230 ≤ m.v 238 := (fun tmp => c925 m n799 tmp)
  have p857 : m.v 238 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total n858 tmp)
  have p2965 : m.v 238 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_trans p857 p739 tmp)
  have p2461 : m.v 119 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_trans p2757 p2965 tmp)
  have p834 : m.v 183 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_trans p585 p2461 tmp)
  have n701 : ¬ m.hi 1335 := (fun tmp => c900 m tmp p834)
  have n837 : ¬ m.v 166 ≤ m.v 167 := (fun tmp => c903 m n701 tmp)
  have n3149 : ¬ m.v 166 ≤ m.v 231 := (fun tmp => neg_trans tmp p751 n837)
  have n3154 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_left tmp n3149)
  have n833 : ¬ m.v 167 ≤ m.v 183 := (fun tmp => c899 m n701 tmp)
  have n3003 : ¬ m.v 167 ≤ m.v 247 := (fun tmp => neg_trans tmp p787 n833)
  have n3007 : ¬ m.v 167 = m.v 247 := (fun tmp => neg_eq_left tmp n3003)
  have n827 : ¬ m.v 183 ≤ m.v 311 := (fun tmp => c893 m n701 tmp)
  have n2991 : ¬ m.v 159 ≤ m.v 311 := (fun tmp => neg_trans p793 tmp n827)
  have n2995 : ¬ m.v 159 = m.v 311 := (fun tmp => neg_eq_left tmp n2991)
  have n758 : ¬ m.v 159 ≤ m.v 167 := (fun tmp => c816 m n623 tmp)
  have p757 : m.v 167 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n758 tmp)
  have n798 : ¬ m.v 158 ≤ m.v 159 := (fun tmp => c861 m n662 tmp)
  have n3408 : ¬ m.v 158 ≤ m.v 167 := (fun tmp => neg_trans tmp p757 n798)
  have n3413 : ¬ m.v 158 = m.v 167 := (fun tmp => neg_eq_left tmp n3408)
  have n754 : ¬ m.v 159 ≤ m.v 231 := (fun tmp => c812 m n623 tmp)
  have p753 : m.v 231 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n754 tmp)
  have n3260 : ¬ m.v 158 ≤ m.v 231 := (fun tmp => neg_trans tmp p753 n798)
  have n3265 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_left tmp n3260)
  have n782 : ¬ m.v 159 ≤ m.v 175 := (fun tmp => c844 m n649 tmp)
  have p781 : m.v 175 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n782 tmp)
  have n3445 : ¬ m.v 158 ≤ m.v 175 := (fun tmp => neg_trans tmp p781 n798)
  have n3450 : ¬ m.v 158 = m.v 175 := (fun tmp => neg_eq_left tmp n3445)
  have n778 : ¬ m.v 159 ≤ m.v 239 := (fun tmp => c840 m n649 tmp)
  have p777 : m.v 239 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n778 tmp)
  have n3297 : ¬ m.v 158 ≤ m.v 239 := (fun tmp => neg_trans tmp p777 n798)
  have n3302 : ¬ m.v 158 = m.v 239 := (fun tmp => neg_eq_left tmp n3297)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n382 : ¬ m.hi 750 := (fun tmp => c684 m tmp n396)
  have n638 : ¬ m.v 110 ≤ m.v 238 := (fun tmp => c686 m n382 tmp)
  have p637 : m.v 238 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n638 tmp)
  have p723 : m.v 119 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p2757 p637 tmp)
  have n464 : ¬ m.hi 887 := (fun tmp => c777 m tmp p723)
  have n718 : ¬ m.v 111 ≤ m.v 375 := (fun tmp => c772 m n464 tmp)
  have n3139 : ¬ m.v 157 ≤ m.v 375 := (fun tmp => neg_trans p2348 tmp n718)
  have n3143 : ¬ m.v 157 = m.v 375 := (fun tmp => neg_eq_left tmp n3139)
  have n716 : ¬ m.v 119 ≤ m.v 375 := (fun tmp => c770 m n464 tmp)
  have n3102 : ¬ m.v 158 ≤ m.v 375 := (fun tmp => neg_trans p2350 tmp n716)
  have n3106 : ¬ m.v 158 = m.v 375 := (fun tmp => neg_eq_left tmp n3102)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have p624 : m.v 231 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n625 tmp)
  have n424 : ¬ m.hi 814 := (fun tmp => c727 m tmp n437)
  have n683 : ¬ m.v 102 ≤ m.v 110 := (fun tmp => c735 m n424 tmp)
  have p682 : m.v 110 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total n683 tmp)
  have p2595 : m.v 238 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p637 p682 tmp)
  have p710 : m.v 119 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p2757 p2595 tmp)
  have n450 : ¬ m.hi 823 := (fun tmp => c764 m tmp p710)
  have n713 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c767 m n450 tmp)
  have n2779 : ¬ m.v 102 ≤ m.v 231 := (fun tmp => neg_trans tmp p624 n713)
  have n2784 : ¬ m.v 102 = m.v 231 := (fun tmp => neg_eq_left tmp n2779)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n550 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c587 m n287 tmp)
  have p549 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n550 tmp)
  have n2557 : ¬ m.v 102 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n713)
  have n2562 : ¬ m.v 102 = m.v 167 := (fun tmp => neg_eq_left tmp n2557)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have p737 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n738 tmp)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p583 tmp n516)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p583 tmp n520)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p523 tmp n580)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have p551 : m.v 167 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have p2521 : m.v 167 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p551 p3234 tmp)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => c4885 m tmp p2521)
  have p3099 : m.v 111 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p579 p523 tmp)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p3099 tmp n651)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n576 : ¬ m.v 87 ≤ m.v 175 := (fun tmp => c617 m n315 tmp)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p523 tmp n576)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_right tmp n2349)
  have n2753 : ¬ m.v 87 ≤ m.v 157 := (fun tmp => neg_trans tmp p2532 n520)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => neg_eq_left tmp n2753)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p579 tmp n651)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have n582 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c623 m n315 tmp)
  have p581 : m.v 111 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n582 tmp)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans p581 tmp n651)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n659)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n657)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n605 : ¬ m.v 93 ≤ m.v 101 := (fun tmp => c648 m n343 tmp)
  have n3124 : ¬ m.v 93 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n605)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_right tmp n3124)
  have n3383 : ¬ m.v 101 ≤ m.v 95 := (fun tmp => neg_trans p3234 tmp n520)
  have n2235 : ¬ m.v 101 ≤ m.v 157 := (fun tmp => neg_trans tmp p2532 n3383)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => c99874 m tmp n2235 p3240)
  have p2537 : m.v 95 = m.v 157 := Classical.byContradiction (fun tmp => c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 tmp n2734 n2746 n2759 n3104 n3116 n3129)
  have p2531 : m.v 95 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_eq_left p2537 tmp)
  have p2457 : m.v 95 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p2531 p737 tmp)
  have p2346 : m.v 103 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p630 p2457 tmp)
  have n705 : ¬ m.v 103 ≤ m.v 311 := (fun tmp => c759 m n450 tmp)
  have n3137 : ¬ m.v 156 ≤ m.v 311 := (fun tmp => neg_trans p2346 tmp n705)
  have n3142 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_left tmp n3137)
  have n703 : ¬ m.v 119 ≤ m.v 311 := (fun tmp => c757 m n450 tmp)
  have n3028 : ¬ m.v 158 ≤ m.v 311 := (fun tmp => neg_trans p2350 tmp n703)
  have n3032 : ¬ m.v 158 = m.v 311 := (fun tmp => neg_eq_left tmp n3028)
  have n640 : ¬ m.v 94 ≤ m.v 238 := (fun tmp => c688 m n382 tmp)
  have p639 : m.v 238 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_total n640 tmp)
  have p671 : m.v 119 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p2757 p639 tmp)
  have n2658 : ¬ m.v 94 ≤ m.v 311 := (fun tmp => neg_trans p671 tmp n703)
  have n2662 : ¬ m.v 94 = m.v 311 := (fun tmp => neg_eq_left tmp n2658)
  have n768 : ¬ m.v 157 ≤ m.v 238 := (fun tmp => c828 m n636 tmp)
  have p767 : m.v 238 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n768 tmp)
  have p2941 : m.v 238 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p767 p2532 tmp)
  have p669 : m.v 119 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p2757 p2941 tmp)
  have n2621 : ¬ m.v 95 ≤ m.v 311 := (fun tmp => neg_trans p669 tmp n703)
  have n2625 : ¬ m.v 95 = m.v 311 := (fun tmp => neg_eq_left tmp n2621)
  have n592 : ¬ m.v 87 ≤ m.v 119 := (fun tmp => c634 m n329 tmp)
  have p591 : m.v 119 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have n2399 : ¬ m.v 87 ≤ m.v 311 := (fun tmp => neg_trans p591 tmp n703)
  have n2403 : ¬ m.v 87 = m.v 311 := (fun tmp => neg_eq_left tmp n2399)
  have n607 : ¬ m.v 92 ≤ m.v 101 := (fun tmp => c650 m n343 tmp)
  have p606 : m.v 101 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n607 tmp)
  have p3049 : m.v 87 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3234 p606 tmp)
  have p3395 : m.v 119 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p591 p3049 tmp)
  have n2767 : ¬ m.v 92 ≤ m.v 311 := (fun tmp => neg_trans p3395 tmp n703)
  have n2772 : ¬ m.v 92 = m.v 311 := (fun tmp => neg_eq_left tmp n2767)
  have p3247 : m.v 119 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p591 p559 tmp)
  have n2545 : ¬ m.v 84 ≤ m.v 311 := (fun tmp => neg_trans p3247 tmp n703)
  have n2550 : ¬ m.v 84 = m.v 311 := (fun tmp => neg_eq_left tmp n2545)
  have n594 : ¬ m.v 86 ≤ m.v 119 := (fun tmp => c636 m n329 tmp)
  have p593 : m.v 119 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have n2436 : ¬ m.v 86 ≤ m.v 311 := (fun tmp => neg_trans p593 tmp n703)
  have n2440 : ¬ m.v 86 = m.v 311 := (fun tmp => neg_eq_left tmp n2436)
  have n410 : ¬ m.hi 759 := (fun tmp => c722 m tmp p671)
  have n674 : ¬ m.v 94 ≤ m.v 95 := (fun tmp => c725 m n410 tmp)
  have n3406 : ¬ m.v 94 ≤ m.v 103 := (fun tmp => neg_trans tmp p630 n674)
  have n3412 : ¬ m.v 94 = m.v 103 := (fun tmp => neg_eq_left tmp n3406)
  have n627 : ¬ m.v 95 ≤ m.v 231 := (fun tmp => c673 m n369 tmp)
  have p626 : m.v 231 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n627 tmp)
  have n2890 : ¬ m.v 94 ≤ m.v 231 := (fun tmp => neg_trans tmp p626 n674)
  have n2895 : ¬ m.v 94 = m.v 231 := (fun tmp => neg_eq_left tmp n2890)
  have n514 : ¬ m.v 95 ≤ m.v 159 := (fun tmp => c544 m n246 tmp)
  have p513 : m.v 159 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n514 tmp)
  have n2555 : ¬ m.v 94 ≤ m.v 159 := (fun tmp => neg_trans tmp p513 n674)
  have n2561 : ¬ m.v 94 = m.v 159 := (fun tmp => neg_eq_left tmp n2555)
  have n666 : ¬ m.v 95 ≤ m.v 247 := (fun tmp => c717 m n410 tmp)
  have n3248 : ¬ m.v 156 ≤ m.v 247 := (fun tmp => neg_trans p2457 tmp n666)
  have n3253 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_left tmp n3248)
  have n3285 : ¬ m.v 157 ≤ m.v 247 := (fun tmp => neg_trans p2531 tmp n666)
  have n3290 : ¬ m.v 157 = m.v 247 := (fun tmp => neg_eq_left tmp n3285)
  have n664 : ¬ m.v 119 ≤ m.v 247 := (fun tmp => c715 m n410 tmp)
  have n3114 : ¬ m.v 174 ≤ m.v 247 := (fun tmp => neg_trans p2535 tmp n664)
  have n3118 : ¬ m.v 174 = m.v 247 := (fun tmp => neg_eq_left tmp n3114)
  have n3040 : ¬ m.v 166 ≤ m.v 247 := (fun tmp => neg_trans p2461 tmp n664)
  have n3044 : ¬ m.v 166 = m.v 247 := (fun tmp => neg_eq_left tmp n3040)
  have n2670 : ¬ m.v 102 ≤ m.v 247 := (fun tmp => neg_trans p710 tmp n664)
  have n2674 : ¬ m.v 102 = m.v 247 := (fun tmp => neg_eq_left tmp n2670)
  have n2288 : ¬ m.v 87 ≤ m.v 247 := (fun tmp => neg_trans p591 tmp n664)
  have n2292 : ¬ m.v 87 = m.v 247 := (fun tmp => neg_eq_left tmp n2288)
  have n2878 : ¬ m.v 92 ≤ m.v 247 := (fun tmp => neg_trans p3395 tmp n664)
  have n2883 : ¬ m.v 92 = m.v 247 := (fun tmp => neg_eq_left tmp n2878)
  have n2325 : ¬ m.v 86 ≤ m.v 247 := (fun tmp => neg_trans p593 tmp n664)
  have n2329 : ¬ m.v 86 = m.v 247 := (fun tmp => neg_eq_left tmp n2325)
  have p3136 : m.v 119 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p591 p523 tmp)
  have n2543 : ¬ m.v 83 ≤ m.v 247 := (fun tmp => neg_trans p3136 tmp n664)
  have n2549 : ¬ m.v 83 = m.v 247 := (fun tmp => neg_eq_left tmp n2543)
  have n862 : ¬ m.v 229 ≤ m.v 230 := (fun tmp => c929 m n799 tmp)
  have p861 : m.v 230 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total n862 tmp)
  have p2756 : m.v 229 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_eq_right p2760 tmp)
  have p2793 : m.v 230 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p861 p2756 tmp)
  have p2683 : m.v 119 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p2757 p857 tmp)
  have p708 : m.v 119 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p2683 p2793 tmp)
  have n2633 : ¬ m.v 103 ≤ m.v 247 := (fun tmp => neg_trans p708 tmp n664)
  have n2637 : ¬ m.v 103 = m.v 247 := (fun tmp => neg_eq_left tmp n2633)
  have n3128 : ¬ m.v 238 ≤ m.v 183 := (fun tmp => neg_trans tmp p585 n2758)
  have n3054 : ¬ m.v 230 ≤ m.v 183 := (fun tmp => neg_trans p857 tmp n3128)
  have n2411 : ¬ m.v 103 ≤ m.v 183 := (fun tmp => neg_trans p2793 tmp n3054)
  have n2415 : ¬ m.v 103 = m.v 183 := (fun tmp => neg_eq_left tmp n2411)
  have n750 : ¬ m.v 156 ≤ m.v 158 := (fun tmp => c807 m n610 tmp)
  have p749 : m.v 158 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n750 tmp)
  have p3175 : m.v 238 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p765 p749 tmp)
  have n3396 : ¬ m.v 156 ≤ m.v 183 := (fun tmp => neg_trans p3175 tmp n3128)
  have n3401 : ¬ m.v 156 = m.v 183 := (fun tmp => neg_eq_left tmp n3396)
  have n3433 : ¬ m.v 157 ≤ m.v 183 := (fun tmp => neg_trans p767 tmp n3128)
  have n3438 : ¬ m.v 157 = m.v 183 := (fun tmp => neg_eq_left tmp n3433)
  have n3057 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_right tmp n3054)
  have n2448 : ¬ m.v 102 ≤ m.v 183 := (fun tmp => neg_trans p2595 tmp n3128)
  have n2452 : ¬ m.v 102 = m.v 183 := (fun tmp => neg_eq_left tmp n2448)
  have n2337 : ¬ m.v 94 ≤ m.v 183 := (fun tmp => neg_trans p639 tmp n3128)
  have n2341 : ¬ m.v 94 = m.v 183 := (fun tmp => neg_eq_left tmp n2337)
  have n670 : ¬ m.v 95 ≤ m.v 119 := (fun tmp => neg_trans p2941 tmp n2758)
  have n2300 : ¬ m.v 95 ≤ m.v 183 := (fun tmp => neg_trans tmp p585 n670)
  have n2304 : ¬ m.v 95 = m.v 183 := (fun tmp => neg_eq_left tmp n2300)
  have n2351 : ¬ m.v 158 ≤ m.v 119 := (fun tmp => neg_trans p765 tmp n2758)
  have n2354 : ¬ m.v 119 = m.v 158 := (fun tmp => neg_eq_right tmp n2351)
  have n2684 : ¬ m.v 230 ≤ m.v 119 := (fun tmp => neg_trans p857 tmp n2758)
  have n2687 : ¬ m.v 119 = m.v 230 := (fun tmp => neg_eq_right tmp n2684)
  have n2462 : ¬ m.v 166 ≤ m.v 119 := (fun tmp => neg_trans p2965 tmp n2758)
  have n2465 : ¬ m.v 119 = m.v 166 := (fun tmp => neg_eq_right tmp n2462)
  have n3131 : ¬ m.v 183 = m.v 238 := (fun tmp => neg_eq_right tmp n3128)
  have n2792 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => neg_trans p2756 tmp n862)
  have p2755 : m.v 103 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_eq_left p2760 tmp)
  have n2458 : ¬ m.v 156 ≤ m.v 95 := (fun tmp => neg_trans tmp p2531 n738)
  have n2347 : ¬ m.v 156 ≤ m.v 103 := (fun tmp => neg_trans tmp p630 n2458)
  have n2352 : ¬ m.v 103 = m.v 156 := (fun tmp => neg_eq_right tmp n2347)
  have n2463 : ¬ m.v 95 = m.v 156 := (fun tmp => neg_eq_right tmp n2458)
  have n126 : ¬ m.hi 165 := (fun tmp => c269 m tmp n259)
  have n85 : ¬ m.hi 101 := (fun tmp => c127 m tmp n126)
  have n128 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c130 m n85 tmp)
  have p127 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n128 tmp)
  have n1495 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans p127 tmp n2235)
  have n1501 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1495)
  have n3050 : ¬ m.v 92 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n607)
  have n3055 : ¬ m.v 87 = m.v 92 := (fun tmp => neg_eq_right tmp n3050)
  have n153 : ¬ m.hi 167 := (fun tmp => c300 m tmp n287)
  have n290 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c304 m n153 tmp)
  have p289 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n290 tmp)
  have n397 : ¬ m.hi 303 := (fun tmp => c460 m tmp n437)
  have n316 : ¬ m.hi 239 := (fun tmp => c418 m tmp n397)
  have n288 : ¬ m.hi 231 := (fun tmp => c389 m tmp n316)
  have n377 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c397 m n288 tmp)
  have p376 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n377 tmp)
  have p1487 : m.v 167 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p289 p376 tmp)
  have n1488 : ¬ m.v 29 = m.v 165 := (fun tmp => c2366 m tmp p1487)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have p969 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => c105375 m tmp p555)
  have p1475 : m.v 231 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p624 p969 tmp)
  have n1476 : ¬ m.v 21 = m.v 229 := (fun tmp => c2340 m tmp p1475)
  have n1112 : ¬ m.v 29 ≤ m.v 101 := (fun tmp => c104870 m tmp n605)
  have n180 : ¬ m.hi 175 := (fun tmp => c330 m tmp n315)
  have n318 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c334 m n180 tmp)
  have p317 : m.v 175 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n318 tmp)
  have n405 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c427 m n316 tmp)
  have p404 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n405 tmp)
  have p1524 : m.v 175 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p317 p404 tmp)
  have n1525 : ¬ m.v 28 = m.v 165 := (fun tmp => c2456 m tmp p1524)
  have p1006 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => c105505 m tmp p579)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have p1512 : m.v 239 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p650 p1006 tmp)
  have n1513 : ¬ m.v 20 = m.v 229 := (fun tmp => c2430 m tmp p1512)
  have n633 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c679 m n369 tmp)
  have n2333 : ¬ m.v 92 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n633)
  have n2339 : ¬ m.v 92 = m.v 167 := (fun tmp => neg_eq_left tmp n2333)
  have n2226 : ¬ m.v 95 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n631)
  have n2230 : ¬ m.v 95 = m.v 167 := (fun tmp => neg_eq_left tmp n2226)
  have n558 : ¬ m.v 84 ≤ m.v 103 := (fun tmp => c595 m n287 tmp)
  have p557 : m.v 103 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n558 tmp)
  have n2321 : ¬ m.v 84 ≤ m.v 231 := (fun tmp => neg_trans p557 tmp n625)
  have n2327 : ¬ m.v 84 = m.v 231 := (fun tmp => neg_eq_left tmp n2321)
  have n2214 : ¬ m.v 87 ≤ m.v 231 := (fun tmp => neg_trans p555 tmp n625)
  have n2218 : ¬ m.v 87 = m.v 231 := (fun tmp => neg_eq_left tmp n2214)
  have n445 : ¬ m.v 39 ≤ m.v 47 := (fun tmp => c469 m n397 tmp)
  have p444 : m.v 47 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n445 tmp)
  have p1635 : m.v 175 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p317 p444 tmp)
  have n1636 : ¬ m.v 28 = m.v 157 := (fun tmp => c2726 m tmp p1635)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have p2435 : m.v 303 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p689 p581 tmp)
  have n2438 : ¬ m.v 83 = m.v 231 := (fun tmp => c4679 m tmp p2435)
  have p1623 : m.v 303 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p689 p1006 tmp)
  have n1624 : ¬ m.v 19 = m.v 229 := (fun tmp => c2700 m tmp p1623)
  have p575 : m.v 175 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n576 tmp)
  have p2447 : m.v 175 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p575 p3234 tmp)
  have n2450 : ¬ m.v 92 = m.v 159 := (fun tmp => c4705 m tmp p2447)
  have n3036 : ¬ m.v 84 ≤ m.v 95 := (fun tmp => neg_trans p559 tmp n520)
  have n3042 : ¬ m.v 84 = m.v 95 := (fun tmp => neg_eq_left tmp n3036)
  have n2666 : ¬ m.v 84 ≤ m.v 159 := (fun tmp => neg_trans p559 tmp n516)
  have n2672 : ¬ m.v 84 = m.v 159 := (fun tmp => neg_eq_left tmp n2666)
  have n3024 : ¬ m.v 83 ≤ m.v 103 := (fun tmp => neg_trans p523 tmp n556)
  have n3030 : ¬ m.v 83 = m.v 103 := (fun tmp => neg_eq_left tmp n3024)
  have n2654 : ¬ m.v 83 ≤ m.v 167 := (fun tmp => neg_trans p523 tmp n552)
  have n2660 : ¬ m.v 83 = m.v 167 := (fun tmp => neg_eq_left tmp n2654)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n2960 : ¬ m.v 20 ≤ m.v 29 := (fun tmp => c101947 m tmp n272)
  have n2959 : ¬ m.v 20 = m.v 29 := (fun tmp => neg_eq_left tmp n2960)
  have n1852 : ¬ m.v 20 ≤ m.v 157 := (fun tmp => c102008 m tmp n272)
  have n1858 : ¬ m.v 20 = m.v 157 := (fun tmp => neg_eq_left tmp n1852)
  have n268 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c279 m n126 tmp)
  have n2948 : ¬ m.v 19 ≤ m.v 37 := (fun tmp => c102140 m tmp n268)
  have n2947 : ¬ m.v 19 = m.v 37 := (fun tmp => neg_eq_left tmp n2948)
  have n964 : ¬ m.v 21 ≤ m.v 101 := (fun tmp => c104309 m tmp n532)
  have n1406 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n964)
  have n528 : ¬ m.v 85 ≤ m.v 165 := (fun tmp => c560 m n259 tmp)
  have n1840 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => c104286 m tmp n528)
  have n1846 : ¬ m.v 19 = m.v 165 := (fun tmp => neg_eq_left tmp n1840)
  have p2979 : m.v 175 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2983 tmp)
  have n2971 : ¬ m.v 21 = m.v 28 := (fun tmp => c6017 m tmp p2983)
  have n3017 : ¬ m.v 231 ≤ m.v 183 := (fun tmp => neg_trans p2979 tmp n846)
  have n3020 : ¬ m.v 183 = m.v 231 := (fun tmp => neg_eq_right tmp n3017)
  have p3273 : m.v 159 ≤ m.v 230 := Classical.byContradiction (fun tmp => c107102 m tmp n3020 n3155 n3081 n3069 n3154 n3007 n2995 n3413 n3265 n3450 n3302 n3143 n3106 n2784 n2562 n3142 n3032 n2662 n2625 n2403 n2772 n2550 n2440 n3412 n2895 n2561 n3253 n3290 n3118 n3044 n2674 n2292 n2883 n2329 n2549 n2637 n2415 n3401 n3438 n3057 n2452 n2341 n2304 n2354 n2687 n2465 n3131 p2683 p2756 p2755 n649 p3240)
  have n2239 : ¬ m.v 103 ≤ m.v 159 := (fun tmp => neg_trans tmp p3273 n2792)
  have n2243 : ¬ m.v 103 = m.v 159 := (fun tmp => neg_eq_left tmp n2239)
  have p2685 : m.v 87 = m.v 156 := Classical.byContradiction (fun tmp => c7318 m n2218 n2230 n2243 n2327 n2339 n2352 n2438 n2450 n2463 n2660 n2672 tmp n3030 n3042 n3055)
  have p2680 : m.v 156 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p2685 tmp)
  have p2273 : m.v 156 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p2680 p3234 tmp)
  have n1865 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => neg_trans tmp p2680 n1406)
  have n1643 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => neg_trans tmp p2273 n1112)
  have n1532 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => neg_trans tmp p2273 n128)
  have n1871 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n1865)
  have n1649 : ¬ m.v 29 = m.v 156 := (fun tmp => neg_eq_left tmp n1643)
  have n1538 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1532)
  exact c7301 m n1476 n1488 n1501 n1513 n1525 n1538 n1624 n1636 n1649 n1846 n1858 n1871 n2947 n2959 n2971


end RectangularCircumradii.Signed.Eight
