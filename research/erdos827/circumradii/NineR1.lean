import NineR0

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c281881 (m : Model) : m.v 22 ≤ m.v 34 → ¬ m.v 31 ≤ m.v 34 → False := by
  intro p6186 n611
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p341 p6186 n611

theorem c281882 (m : Model) : m.v 22 ≤ m.v 35 → ¬ m.v 31 ≤ m.v 35 → False := by
  intro p6232 n626
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p341 p6232 n626

theorem c281902 (m : Model) : m.v 22 ≤ m.v 285 → ¬ m.v 31 ≤ m.v 285 → False := by
  intro p2953 n590
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p341 p2953 n590

theorem c281904 (m : Model) : m.v 22 ≤ m.v 287 → ¬ m.v 31 ≤ m.v 287 → False := by
  intro p3045 n620
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p341 p3045 n620

theorem c281970 (m : Model) : m.v 31 ≤ m.v 103 → ¬ m.v 31 ≤ m.v 102 → False := by
  intro p1923 n1969
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p1923 p889 n1969

theorem c281974 (m : Model) : m.v 31 ≤ m.v 113 → False := by
  intro p2416
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  have n581 : ¬ m.v 31 ≤ m.v 32 := (fun tmp => c277308 m tmp)
  exact neg_trans p2416 p116 n581

theorem c281975 (m : Model) : m.v 31 = m.v 113 → False := by
  intro p2424
  have n2416 : ¬ m.v 31 ≤ m.v 113 := (fun tmp => c281974 m tmp)
  exact neg_eq_left p2424 n2416

theorem c281976 (m : Model) : ¬ m.v 113 ≤ m.v 31 → False := by
  intro n2417
  have n2416 : ¬ m.v 31 ≤ m.v 113 := (fun tmp => c281974 m tmp)
  exact neg_total n2416 n2417

theorem c281978 (m : Model) : m.v 31 ≤ m.v 114 → m.v 114 ≤ m.v 112 → False := by
  intro p2462 p1115
  have n101 : ¬ m.v 31 ≤ m.v 112 := (fun tmp => c277238 m tmp)
  exact neg_trans p2462 p1115 n101

theorem c281995 (m : Model) : m.v 31 ≤ m.v 122 → False := by
  intro p2232
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  have n579 : ¬ m.v 31 ≤ m.v 41 := (fun tmp => c277307 m tmp)
  exact neg_trans p2232 p179 n579

theorem c281996 (m : Model) : m.v 31 = m.v 122 → False := by
  intro p2240
  have n2232 : ¬ m.v 31 ≤ m.v 122 := (fun tmp => c281995 m tmp)
  exact neg_eq_left p2240 n2232

theorem c281997 (m : Model) : ¬ m.v 122 ≤ m.v 31 → False := by
  intro n2233
  have n2232 : ¬ m.v 31 ≤ m.v 122 := (fun tmp => c281995 m tmp)
  exact neg_total n2232 n2233

theorem c282018 (m : Model) : m.v 31 ≤ m.v 194 → False := by
  intro p3106
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  have n581 : ¬ m.v 31 ≤ m.v 32 := (fun tmp => c277308 m tmp)
  exact neg_trans p3106 p350 n581

theorem c282019 (m : Model) : m.v 31 = m.v 194 → False := by
  intro p3114
  have n3106 : ¬ m.v 31 ≤ m.v 194 := (fun tmp => c282018 m tmp)
  exact neg_eq_left p3114 n3106

theorem c282020 (m : Model) : ¬ m.v 194 ≤ m.v 31 → False := by
  intro n3107
  have n3106 : ¬ m.v 31 ≤ m.v 194 := (fun tmp => c282018 m tmp)
  exact neg_total n3106 n3107

theorem c282042 (m : Model) : m.v 31 ≤ m.v 203 → False := by
  intro p2922
  have p411 : m.v 203 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277474 m tmp)
  have n579 : ¬ m.v 31 ≤ m.v 41 := (fun tmp => c277307 m tmp)
  exact neg_trans p2922 p411 n579

theorem c282043 (m : Model) : m.v 31 = m.v 203 → False := by
  intro p2930
  have n2922 : ¬ m.v 31 ≤ m.v 203 := (fun tmp => c282042 m tmp)
  exact neg_eq_left p2930 n2922

theorem c282093 (m : Model) : m.v 31 ≤ m.v 286 → ¬ m.v 31 ≤ m.v 376 → False := by
  intro p605 n3783
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p605 p1696 n3783

theorem c282267 (m : Model) : m.v 12 ≤ m.v 51 → ¬ m.v 32 ≤ m.v 51 → False := by
  intro p5343 n640
  have p124 : m.v 32 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277429 m tmp)
  exact neg_trans p124 p5343 n640

theorem c282328 (m : Model) : m.v 14 ≤ m.v 33 → ¬ m.v 32 ≤ m.v 33 → False := by
  intro p5358 n642
  have p122 : m.v 32 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277441 m tmp)
  exact neg_trans p122 p5358 n642

theorem c282340 (m : Model) : m.v 14 ≤ m.v 102 → ¬ m.v 32 ≤ m.v 102 → False := by
  intro p2935 n2015
  have p122 : m.v 32 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277441 m tmp)
  exact neg_trans p122 p2935 n2015

theorem c282351 (m : Model) : m.v 14 ≤ m.v 294 → ¬ m.v 32 ≤ m.v 294 → False := by
  intro p2265 n636
  have p122 : m.v 32 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277441 m tmp)
  exact neg_trans p122 p2265 n636

theorem c282366 (m : Model) : m.v 21 ≤ m.v 15 → ¬ m.v 32 ≤ m.v 15 → False := by
  intro p4592 n5374
  have p358 : m.v 32 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277449 m tmp)
  exact neg_trans p358 p4592 n5374

theorem c282373 (m : Model) : m.v 21 ≤ m.v 34 → ¬ m.v 32 ≤ m.v 34 → False := by
  intro p389 n658
  have p358 : m.v 32 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277449 m tmp)
  exact neg_trans p358 p389 n658

theorem c282414 (m : Model) : m.v 22 ≤ m.v 51 → ¬ m.v 32 ≤ m.v 51 → False := by
  intro p6539 n640
  have p6095 : m.v 32 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280562 m tmp)
  exact neg_trans p6095 p6539 n640

theorem c282433 (m : Model) : m.v 23 ≤ m.v 15 → ¬ m.v 32 ≤ m.v 15 → False := by
  intro p4914 n5374
  have p356 : m.v 32 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277459 m tmp)
  exact neg_trans p356 p4914 n5374

theorem c282440 (m : Model) : m.v 23 ≤ m.v 34 → ¬ m.v 32 ≤ m.v 34 → False := by
  intro p6324 n658
  have p356 : m.v 32 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277459 m tmp)
  exact neg_trans p356 p6324 n658

theorem c282464 (m : Model) : m.v 23 ≤ m.v 296 → ¬ m.v 32 ≤ m.v 296 → False := by
  intro p3047 n668
  have p356 : m.v 32 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277459 m tmp)
  exact neg_trans p356 p3047 n668

theorem c282489 (m : Model) : m.v 31 ≤ m.v 51 → ¬ m.v 32 ≤ m.v 51 → False := by
  intro p6999 n640
  have p580 : m.v 32 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277464 m tmp)
  exact neg_trans p580 p6999 n640

theorem c282505 (m : Model) : m.v 31 ≤ m.v 294 → ¬ m.v 32 ≤ m.v 294 → False := by
  intro p4013 n636
  have p580 : m.v 32 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277464 m tmp)
  exact neg_trans p580 p4013 n636

theorem c282516 (m : Model) : m.v 32 ≤ m.v 33 → m.v 33 ≤ m.v 194 → False := by
  intro p642 p3306
  have n351 : ¬ m.v 32 ≤ m.v 194 := (fun tmp => c277270 m tmp)
  exact neg_trans p642 p3306 n351

theorem c282548 (m : Model) : m.v 32 ≤ m.v 104 → m.v 104 ≤ m.v 41 → False := by
  intro p1926 p1973
  have n577 : ¬ m.v 32 ≤ m.v 41 := (fun tmp => c277306 m tmp)
  exact neg_trans p1926 p1973 n577

theorem c282549 (m : Model) : m.v 32 ≤ m.v 104 → ¬ m.v 32 ≤ m.v 102 → False := by
  intro p1926 n2015
  have p903 : m.v 104 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277477 m tmp)
  exact neg_trans p1926 p903 n2015

theorem c282563 (m : Model) : m.v 32 ≤ m.v 122 → False := by
  intro p2186
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  have n577 : ¬ m.v 32 ≤ m.v 41 := (fun tmp => c277306 m tmp)
  exact neg_trans p2186 p179 n577

theorem c282564 (m : Model) : m.v 32 = m.v 122 → False := by
  intro p2194
  have n2186 : ¬ m.v 32 ≤ m.v 122 := (fun tmp => c282563 m tmp)
  exact neg_eq_left p2194 n2186

theorem c282565 (m : Model) : ¬ m.v 122 ≤ m.v 32 → False := by
  intro n2187
  have n2186 : ¬ m.v 32 ≤ m.v 122 := (fun tmp => c282563 m tmp)
  exact neg_total n2186 n2187

theorem c282597 (m : Model) : m.v 32 ≤ m.v 203 → False := by
  intro p2876
  have p411 : m.v 203 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277474 m tmp)
  have n577 : ¬ m.v 32 ≤ m.v 41 := (fun tmp => c277306 m tmp)
  exact neg_trans p2876 p411 n577

theorem c282598 (m : Model) : m.v 32 = m.v 203 → False := by
  intro p2884
  have n2876 : ¬ m.v 32 ≤ m.v 203 := (fun tmp => c282597 m tmp)
  exact neg_eq_left p2884 n2876

theorem c282637 (m : Model) : m.v 32 ≤ m.v 286 → ¬ m.v 32 ≤ m.v 376 → False := by
  intro p4074 n3645
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p4074 p1696 n3645

theorem c282646 (m : Model) : m.v 32 ≤ m.v 287 → ¬ m.v 32 ≤ m.v 377 → False := by
  intro p4120 n3691
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p4120 p1710 n3691

theorem c282654 (m : Model) : m.v 32 ≤ m.v 294 → ¬ m.v 32 ≤ m.v 296 → False := by
  intro p636 n668
  have p1790 : m.v 294 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277526 m tmp)
  exact neg_trans p636 p1790 n668

theorem c282671 (m : Model) : m.v 32 ≤ m.v 296 → m.v 296 ≤ m.v 113 → False := by
  intro p668 p1184
  have n117 : ¬ m.v 32 ≤ m.v 113 := (fun tmp => c277246 m tmp)
  exact neg_trans p668 p1184 n117

theorem c282747 (m : Model) : m.v 33 ≤ m.v 21 → ¬ m.v 33 ≤ m.v 11 → False := by
  intro p373 n4562
  have p14 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277419 m tmp)
  exact neg_trans p373 p14 n4562

theorem c282748 (m : Model) : m.v 33 ≤ m.v 21 → ¬ m.v 33 ≤ m.v 12 → False := by
  intro p373 n140
  have p12 : m.v 21 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277427 m tmp)
  exact neg_trans p373 p12 n140

theorem c282763 (m : Model) : m.v 33 ≤ m.v 31 → ¬ m.v 33 ≤ m.v 22 → False := by
  intro p595 n6141
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p595 p341 n6141

theorem c282779 (m : Model) : m.v 33 ≤ m.v 41 → ¬ m.v 33 ≤ m.v 31 → False := by
  intro p7029 n595
  have p578 : m.v 41 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277465 m tmp)
  exact neg_trans p7029 p578 n595

theorem c282800 (m : Model) : m.v 33 ≤ m.v 113 → ¬ m.v 33 ≤ m.v 112 → False := by
  intro p2616 n2478
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p2616 p1100 n2478

theorem c282809 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 11 → False := by
  intro p3306 n4562
  have p2216 : m.v 194 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277940 m tmp)
  exact neg_trans p3306 p2216 n4562

theorem c282810 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 12 → False := by
  intro p3306 n140
  have p1986 : m.v 194 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278466 m tmp)
  exact neg_trans p3306 p1986 n140

theorem c282812 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 21 → False := by
  intro p3306 n373
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  exact neg_trans p3306 p354 n373

theorem c282815 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 31 → False := by
  intro p3306 n595
  have p3107 : m.v 194 ≤ m.v 31 := Classical.byContradiction (fun tmp => c282020 m tmp)
  exact neg_trans p3306 p3107 n595

theorem c282816 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 32 → False := by
  intro p3306 n641
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p3306 p350 n641

theorem c282817 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 102 → False := by
  intro p3306 n2061
  have p897 : m.v 194 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277481 m tmp)
  exact neg_trans p3306 p897 n2061

theorem c282818 (m : Model) : m.v 33 ≤ m.v 194 → ¬ m.v 33 ≤ m.v 113 → False := by
  intro p3306 n2616
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p3306 p893 n2616

theorem c282825 (m : Model) : m.v 33 ≤ m.v 284 → ¬ m.v 33 ≤ m.v 31 → False := by
  intro p4044 n595
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  exact neg_trans p4044 p574 n595

theorem c282834 (m : Model) : m.v 33 ≤ m.v 285 → ¬ m.v 33 ≤ m.v 286 → False := by
  intro p588 n4166
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  exact neg_trans p588 p1732 n4166

theorem c282922 (m : Model) : m.v 34 ≤ m.v 41 → ¬ m.v 34 ≤ m.v 31 → False := by
  intro p7075 n610
  have p578 : m.v 41 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277465 m tmp)
  exact neg_trans p7075 p578 n610

theorem c282968 (m : Model) : m.v 34 ≤ m.v 284 → ¬ m.v 34 ≤ m.v 31 → False := by
  intro p4090 n610
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  exact neg_trans p4090 p574 n610

theorem c282975 (m : Model) : m.v 34 ≤ m.v 284 → ¬ m.v 34 ≤ m.v 295 → False := by
  intro p4090 n650
  have p1702 : m.v 284 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277502 m tmp)
  exact neg_trans p4090 p1702 n650

theorem c282994 (m : Model) : m.v 34 ≤ m.v 294 → ¬ m.v 34 ≤ m.v 295 → False := by
  intro p4320 n650
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  exact neg_trans p4320 p1775 n650

theorem c283049 (m : Model) : m.v 35 ≤ m.v 31 → ¬ m.v 35 ≤ m.v 12 → False := by
  intro p625 n172
  have p108 : m.v 31 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277428 m tmp)
  exact neg_trans p625 p108 n172

theorem c283051 (m : Model) : m.v 35 ≤ m.v 31 → ¬ m.v 35 ≤ m.v 21 → False := by
  intro p625 n403
  have p343 : m.v 31 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277448 m tmp)
  exact neg_trans p625 p343 n403

theorem c283052 (m : Model) : m.v 35 ≤ m.v 31 → ¬ m.v 35 ≤ m.v 22 → False := by
  intro p625 n6233
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p625 p341 n6233

theorem c283056 (m : Model) : m.v 35 ≤ m.v 32 → ¬ m.v 35 ≤ m.v 14 → False := by
  intro p673 n5451
  have p122 : m.v 32 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277441 m tmp)
  exact neg_trans p673 p122 n5451

theorem c283164 (m : Model) : m.v 35 ≤ m.v 377 → ¬ m.v 35 ≤ m.v 386 → False := by
  intro p3557 n3603
  have p1844 : m.v 377 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277565 m tmp)
  exact neg_trans p3557 p1844 n3603

theorem c283316 (m : Model) : m.v 21 ≤ m.v 24 → ¬ m.v 41 ≤ m.v 24 → False := by
  intro p376 n6570
  have p6080 : m.v 41 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280015 m tmp)
  exact neg_trans p6080 p376 n6570

theorem c283346 (m : Model) : m.v 22 ≤ m.v 24 → ¬ m.v 41 ≤ m.v 24 → False := by
  intro p438 n6570
  have p419 : m.v 41 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277455 m tmp)
  exact neg_trans p419 p438 n6570

theorem c283352 (m : Model) : m.v 22 ≤ m.v 42 → ¬ m.v 41 ≤ m.v 42 → False := by
  intro p436 n737
  have p419 : m.v 41 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277455 m tmp)
  exact neg_trans p419 p436 n737

theorem c283382 (m : Model) : m.v 23 ≤ m.v 24 → ¬ m.v 41 ≤ m.v 24 → False := by
  intro p486 n6570
  have p417 : m.v 41 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277460 m tmp)
  exact neg_trans p417 p486 n6570

theorem c283388 (m : Model) : m.v 23 ≤ m.v 42 → ¬ m.v 41 ≤ m.v 42 → False := by
  intro p6554 n737
  have p417 : m.v 41 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277460 m tmp)
  exact neg_trans p417 p6554 n737

theorem c283417 (m : Model) : m.v 41 ≤ m.v 24 → m.v 24 ≤ m.v 203 → False := by
  intro p6570 p4042
  have n412 : ¬ m.v 41 ≤ m.v 203 := (fun tmp => c277278 m tmp)
  exact neg_trans p6570 p4042 n412

theorem c283434 (m : Model) : m.v 31 ≤ m.v 53 → ¬ m.v 41 ≤ m.v 53 → False := by
  intro p7091 n765
  have p578 : m.v 41 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277465 m tmp)
  exact neg_trans p578 p7091 n765

theorem c283468 (m : Model) : m.v 32 ≤ m.v 44 → ¬ m.v 41 ≤ m.v 44 → False := by
  intro p7106 n767
  have p576 : m.v 41 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277469 m tmp)
  exact neg_trans p576 p7106 n767

theorem c283480 (m : Model) : m.v 32 ≤ m.v 193 → ¬ m.v 41 ≤ m.v 193 → False := by
  intro p3122 n2938
  have p576 : m.v 41 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277469 m tmp)
  exact neg_trans p576 p3122 n2938

theorem c283499 (m : Model) : m.v 41 ≤ m.v 42 → m.v 42 ≤ m.v 122 → False := by
  intro p737 p2618
  have n180 : ¬ m.v 41 ≤ m.v 122 := (fun tmp => c277263 m tmp)
  exact neg_trans p737 p2618 n180

theorem c283545 (m : Model) : m.v 41 ≤ m.v 193 → m.v 193 ≤ m.v 122 → False := by
  intro p2938 p4549
  have n180 : ¬ m.v 41 ≤ m.v 122 := (fun tmp => c277263 m tmp)
  exact neg_trans p2938 p4549 n180

theorem c283546 (m : Model) : m.v 41 ≤ m.v 193 → m.v 193 ≤ m.v 203 → False := by
  intro p2938 p1398
  have n412 : ¬ m.v 41 ≤ m.v 203 := (fun tmp => c277278 m tmp)
  exact neg_trans p2938 p1398 n412

theorem c283582 (m : Model) : m.v 41 ≤ m.v 286 → ¬ m.v 41 ≤ m.v 376 → False := by
  intro p3798 n746
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p3798 p1696 n746

theorem c283588 (m : Model) : m.v 41 ≤ m.v 287 → ¬ m.v 41 ≤ m.v 377 → False := by
  intro p3844 n761
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p3844 p1710 n761

theorem c283601 (m : Model) : m.v 41 ≤ m.v 295 → ¬ m.v 41 ≤ m.v 376 → False := by
  intro p3660 n746
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p3660 p1694 n746

theorem c283610 (m : Model) : m.v 41 ≤ m.v 375 → m.v 375 ≤ m.v 203 → False := by
  intro p731 p1534
  have n412 : ¬ m.v 41 ≤ m.v 203 := (fun tmp => c277278 m tmp)
  exact neg_trans p731 p1534 n412

theorem c283680 (m : Model) : m.v 42 ≤ m.v 31 → ¬ m.v 42 ≤ m.v 22 → False := by
  intro p593 n435
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p593 p341 n435

theorem c283688 (m : Model) : m.v 42 ≤ m.v 32 → ¬ m.v 42 ≤ m.v 31 → False := by
  intro p7015 n593
  have p580 : m.v 32 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277464 m tmp)
  exact neg_trans p7015 p580 n593

theorem c283694 (m : Model) : m.v 42 ≤ m.v 41 → ¬ m.v 42 ≤ m.v 22 → False := by
  intro p736 n435
  have p419 : m.v 41 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277455 m tmp)
  exact neg_trans p736 p419 n435

theorem c283695 (m : Model) : m.v 42 ≤ m.v 41 → ¬ m.v 42 ≤ m.v 23 → False := by
  intro p736 n6555
  have p417 : m.v 41 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277460 m tmp)
  exact neg_trans p736 p417 n6555

theorem c283737 (m : Model) : m.v 42 ≤ m.v 203 → ¬ m.v 42 ≤ m.v 41 → False := by
  intro p3308 n736
  have p411 : m.v 203 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277474 m tmp)
  exact neg_trans p3308 p411 n736

theorem c283746 (m : Model) : m.v 42 ≤ m.v 284 → ¬ m.v 42 ≤ m.v 31 → False := by
  intro p3768 n593
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  exact neg_trans p3768 p574 n593

theorem c283835 (m : Model) : m.v 43 ≤ m.v 32 → ¬ m.v 43 ≤ m.v 31 → False := by
  intro p7061 n608
  have p580 : m.v 32 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277464 m tmp)
  exact neg_trans p7061 p580 n608

theorem c283893 (m : Model) : m.v 43 ≤ m.v 284 → ¬ m.v 43 ≤ m.v 31 → False := by
  intro p3814 n608
  have p574 : m.v 284 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277468 m tmp)
  exact neg_trans p3814 p574 n608

theorem c283901 (m : Model) : m.v 43 ≤ m.v 284 → ¬ m.v 43 ≤ m.v 376 → False := by
  intro p3814 n744
  have p1698 : m.v 284 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277504 m tmp)
  exact neg_trans p3814 p1698 n744

theorem c283921 (m : Model) : m.v 43 ≤ m.v 295 → ¬ m.v 43 ≤ m.v 376 → False := by
  intro p3570 n744
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p3570 p1694 n744

theorem c284024 (m : Model) : m.v 44 ≤ m.v 193 → ¬ m.v 44 ≤ m.v 103 → False := by
  intro p3076 n2156
  have p881 : m.v 193 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277485 m tmp)
  exact neg_trans p3076 p881 n2156

theorem c284025 (m : Model) : m.v 44 ≤ m.v 193 → ¬ m.v 44 ≤ m.v 112 → False := by
  intro p3076 n2386
  have p879 : m.v 193 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277493 m tmp)
  exact neg_trans p3076 p879 n2386

theorem c284067 (m : Model) : m.v 44 ≤ m.v 287 → ¬ m.v 44 ≤ m.v 386 → False := by
  intro p616 n791
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p616 p1738 n791

theorem c284172 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 11 → False := by
  intro p2986 n4884
  have p2216 : m.v 194 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277940 m tmp)
  exact neg_trans p2986 p2216 n4884

theorem c284174 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 14 → False := by
  intro p2986 n250
  have p1896 : m.v 194 ≤ m.v 14 := Classical.byContradiction (fun tmp => c279428 m tmp)
  exact neg_trans p2986 p1896 n250

theorem c284175 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 21 → False := by
  intro p2986 n6264
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  exact neg_trans p2986 p354 n6264

theorem c284177 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 23 → False := by
  intro p2986 n483
  have p352 : m.v 194 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277462 m tmp)
  exact neg_trans p2986 p352 n483

theorem c284179 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 32 → False := by
  intro p2986 n639
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p2986 p350 n639

theorem c284180 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 104 → False := by
  intro p2986 n2066
  have p895 : m.v 194 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277489 m tmp)
  exact neg_trans p2986 p895 n2066

theorem c284181 (m : Model) : m.v 51 ≤ m.v 194 → ¬ m.v 51 ≤ m.v 113 → False := by
  intro p2986 n2296
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p2986 p893 n2296

theorem c284187 (m : Model) : m.v 51 ≤ m.v 203 → ¬ m.v 51 ≤ m.v 23 → False := by
  intro p3170 n483
  have p413 : m.v 203 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277463 m tmp)
  exact neg_trans p3170 p413 n483

theorem c284200 (m : Model) : m.v 51 ≤ m.v 284 → ¬ m.v 51 ≤ m.v 32 → False := by
  intro p3630 n639
  have p572 : m.v 284 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277472 m tmp)
  exact neg_trans p3630 p572 n639

theorem c284353 (m : Model) : m.v 52 ≤ m.v 284 → ¬ m.v 52 ≤ m.v 32 → False := by
  intro p3676 n655
  have p572 : m.v 284 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277472 m tmp)
  exact neg_trans p3676 p572 n655

theorem c284360 (m : Model) : m.v 52 ≤ m.v 284 → ¬ m.v 52 ≤ m.v 376 → False := by
  intro p3676 n742
  have p1698 : m.v 284 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277504 m tmp)
  exact neg_trans p3676 p1698 n742

theorem c284365 (m : Model) : m.v 52 ≤ m.v 286 → ¬ m.v 52 ≤ m.v 376 → False := by
  intro p3586 n742
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p3586 p1696 n742

theorem c284368 (m : Model) : m.v 52 ≤ m.v 294 → ¬ m.v 52 ≤ m.v 295 → False := by
  intro p3908 n648
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  exact neg_trans p3908 p1775 n648

theorem c284517 (m : Model) : m.v 53 ≤ m.v 284 → ¬ m.v 53 ≤ m.v 377 → False := by
  intro p3722 n757
  have p1712 : m.v 284 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277505 m tmp)
  exact neg_trans p3722 p1712 n757

theorem c284521 (m : Model) : m.v 53 ≤ m.v 287 → ¬ m.v 53 ≤ m.v 377 → False := by
  intro p3588 n757
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p3588 p1710 n757

theorem c284537 (m : Model) : m.v 53 ≤ m.v 296 → ¬ m.v 53 ≤ m.v 467 → False := by
  intro p664 n837
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p664 p1782 n837

theorem c284557 (m : Model) : m.v 53 ≤ m.v 377 → ¬ m.v 53 ≤ m.v 467 → False := by
  intro p757 n837
  have p1840 : m.v 377 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277567 m tmp)
  exact neg_trans p757 p1840 n837

theorem c284936 (m : Model) : m.v 102 ≤ m.v 14 → ¬ m.v 102 ≤ m.v 13 → False := by
  intro p2936 n2890
  have p189 : m.v 14 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277433 m tmp)
  exact neg_trans p2936 p189 n2890

theorem c284937 (m : Model) : m.v 102 ≤ m.v 14 → m.v 14 ≤ m.v 103 → False := by
  intro p2936 p3119
  have n890 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c277291 m tmp)
  exact neg_trans p2936 p3119 n890

theorem c284940 (m : Model) : m.v 102 ≤ m.v 15 → m.v 15 ≤ m.v 104 → False := by
  intro p2982 p3303
  have n904 : ¬ m.v 102 ≤ m.v 104 := (fun tmp => c277299 m tmp)
  exact neg_trans p2982 p3303 n904

theorem c284941 (m : Model) : m.v 102 ≤ m.v 15 → m.v 15 ≤ m.v 112 → False := by
  intro p2982 p3625
  have n888 : ¬ m.v 102 ≤ m.v 112 := (fun tmp => c277290 m tmp)
  exact neg_trans p2982 p3625 n888

theorem c284942 (m : Model) : m.v 102 ≤ m.v 15 → m.v 15 ≤ m.v 113 → False := by
  intro p2982 p3763
  have n902 : ¬ m.v 102 ≤ m.v 113 := (fun tmp => c277298 m tmp)
  exact neg_trans p2982 p3763 n902

theorem c284952 (m : Model) : m.v 21 ≤ m.v 14 → ¬ m.v 102 ≤ m.v 14 → False := by
  intro p4546 n2936
  have p6 : m.v 102 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277450 m tmp)
  exact neg_trans p6 p4546 n2936

theorem c284953 (m : Model) : m.v 21 ≤ m.v 15 → ¬ m.v 102 ≤ m.v 15 → False := by
  intro p4592 n2982
  have p6 : m.v 102 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277450 m tmp)
  exact neg_trans p6 p4592 n2982

theorem c284967 (m : Model) : m.v 21 ≤ m.v 116 → ¬ m.v 102 ≤ m.v 116 → False := by
  intro p2138 n944
  have p6 : m.v 102 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277450 m tmp)
  exact neg_trans p6 p2138 n944

theorem c284991 (m : Model) : m.v 102 ≤ m.v 23 → ¬ m.v 102 ≤ m.v 14 → False := by
  intro p2246 n2936
  have p44 : m.v 23 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277440 m tmp)
  exact neg_trans p2246 p44 n2936

theorem c284993 (m : Model) : m.v 102 ≤ m.v 23 → m.v 23 ≤ m.v 103 → False := by
  intro p2246 p2429
  have n890 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c277291 m tmp)
  exact neg_trans p2246 p2429 n890

theorem c284995 (m : Model) : m.v 102 ≤ m.v 24 → m.v 24 ≤ m.v 103 → False := by
  intro p2292 p2475
  have n890 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c277291 m tmp)
  exact neg_trans p2292 p2475 n890

theorem c284997 (m : Model) : m.v 102 ≤ m.v 24 → m.v 24 ≤ m.v 193 → False := by
  intro p2292 p3628
  have n884 : ¬ m.v 102 ≤ m.v 193 := (fun tmp => c277288 m tmp)
  exact neg_trans p2292 p3628 n884

theorem c285011 (m : Model) : m.v 102 ≤ m.v 32 → ¬ m.v 102 ≤ m.v 14 → False := by
  intro p2016 n2936
  have p122 : m.v 32 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277441 m tmp)
  exact neg_trans p2016 p122 n2936

theorem c285013 (m : Model) : m.v 102 ≤ m.v 32 → ¬ m.v 102 ≤ m.v 23 → False := by
  intro p2016 n2246
  have p356 : m.v 32 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277459 m tmp)
  exact neg_trans p2016 p356 n2246

theorem c285019 (m : Model) : m.v 102 ≤ m.v 33 → m.v 33 ≤ m.v 113 → False := by
  intro p2062 p2616
  have n902 : ¬ m.v 102 ≤ m.v 113 := (fun tmp => c277298 m tmp)
  exact neg_trans p2062 p2616 n902

theorem c285021 (m : Model) : m.v 102 ≤ m.v 33 → m.v 33 ≤ m.v 194 → False := by
  intro p2062 p3306
  have n898 : ¬ m.v 102 ≤ m.v 194 := (fun tmp => c277296 m tmp)
  exact neg_trans p2062 p3306 n898

theorem c285032 (m : Model) : m.v 102 ≤ m.v 105 → m.v 105 ≤ m.v 112 → False := by
  intro p918 p6158
  have n888 : ¬ m.v 102 ≤ m.v 112 := (fun tmp => c277290 m tmp)
  exact neg_trans p918 p6158 n888

theorem c285035 (m : Model) : m.v 102 ≤ m.v 105 → m.v 105 ≤ m.v 194 → False := by
  intro p918 p5376
  have n898 : ¬ m.v 102 ≤ m.v 194 := (fun tmp => c277296 m tmp)
  exact neg_trans p918 p5376 n898

theorem c285063 (m : Model) : m.v 102 ≤ m.v 116 → m.v 116 ≤ m.v 113 → False := by
  intro p944 p1190
  have n902 : ¬ m.v 102 ≤ m.v 113 := (fun tmp => c277298 m tmp)
  exact neg_trans p944 p1190 n902

theorem c285072 (m : Model) : m.v 102 ≤ m.v 122 → False := by
  intro p6081
  have p957 : m.v 122 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277484 m tmp)
  have n890 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c277291 m tmp)
  exact neg_trans p6081 p957 n890

theorem c285073 (m : Model) : m.v 102 = m.v 122 → False := by
  intro p6089
  have n6081 : ¬ m.v 102 ≤ m.v 122 := (fun tmp => c285072 m tmp)
  exact neg_eq_left p6089 n6081

theorem c285108 (m : Model) : m.v 102 ≤ m.v 134 → m.v 134 ≤ m.v 113 → False := by
  intro p6357 p1188
  have n902 : ¬ m.v 102 ≤ m.v 113 := (fun tmp => c277298 m tmp)
  exact neg_trans p6357 p1188 n902

theorem c285150 (m : Model) : m.v 102 ≤ m.v 203 → False := by
  intro p5161
  have p953 : m.v 203 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277486 m tmp)
  have n890 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c277291 m tmp)
  exact neg_trans p5161 p953 n890

theorem c285151 (m : Model) : m.v 102 = m.v 203 → False := by
  intro p5169
  have n5161 : ¬ m.v 102 ≤ m.v 203 := (fun tmp => c285150 m tmp)
  exact neg_eq_left p5169 n5161

theorem c285218 (m : Model) : m.v 102 ≤ m.v 284 → False := by
  intro p4701
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  have n888 : ¬ m.v 102 ≤ m.v 112 := (fun tmp => c277290 m tmp)
  exact neg_trans p4701 p1094 n888

theorem c285219 (m : Model) : m.v 102 = m.v 284 → False := by
  intro p4709
  have n4701 : ¬ m.v 102 ≤ m.v 284 := (fun tmp => c285218 m tmp)
  exact neg_eq_left p4709 n4701

theorem c285278 (m : Model) : m.v 102 ≤ m.v 296 → m.v 296 ≤ m.v 113 → False := by
  intro p4977 p1184
  have n902 : ¬ m.v 102 ≤ m.v 113 := (fun tmp => c277298 m tmp)
  exact neg_trans p4977 p1184 n902

theorem c285312 (m : Model) : m.v 11 ≤ m.v 105 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro p59 n974
  have p26 : m.v 103 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277423 m tmp)
  exact neg_trans p26 p59 n974

theorem c285313 (m : Model) : m.v 11 ≤ m.v 106 → ¬ m.v 103 ≤ m.v 106 → False := by
  intro p75 n988
  have p26 : m.v 103 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277423 m tmp)
  exact neg_trans p26 p75 n988

theorem c285348 (m : Model) : m.v 12 ≤ m.v 105 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro p2966 n974
  have p2875 : m.v 103 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278301 m tmp)
  exact neg_trans p2875 p2966 n974

theorem c285349 (m : Model) : m.v 12 ≤ m.v 106 → ¬ m.v 103 ≤ m.v 106 → False := by
  intro p3012 n988
  have p2875 : m.v 103 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278301 m tmp)
  exact neg_trans p2875 p3012 n988

theorem c285378 (m : Model) : m.v 13 ≤ m.v 105 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro p3150 n974
  have p24 : m.v 103 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277437 m tmp)
  exact neg_trans p24 p3150 n974

theorem c285393 (m : Model) : m.v 13 ≤ m.v 204 → ¬ m.v 103 ≤ m.v 204 → False := by
  intro p2033 n968
  have p24 : m.v 103 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277437 m tmp)
  exact neg_trans p24 p2033 n968

theorem c285407 (m : Model) : m.v 103 ≤ m.v 15 → m.v 15 ≤ m.v 112 → False := by
  intro p3166 p3625
  have n886 : ¬ m.v 103 ≤ m.v 112 := (fun tmp => c277289 m tmp)
  exact neg_trans p3166 p3625 n886

theorem c285416 (m : Model) : m.v 21 ≤ m.v 15 → ¬ m.v 103 ≤ m.v 15 → False := by
  intro p4592 n3166
  have p2185 : m.v 103 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280070 m tmp)
  exact neg_trans p2185 p4592 n3166

theorem c285425 (m : Model) : m.v 21 ≤ m.v 105 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro p2276 n974
  have p2185 : m.v 103 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280070 m tmp)
  exact neg_trans p2185 p2276 n974

theorem c285426 (m : Model) : m.v 21 ≤ m.v 106 → ¬ m.v 103 ≤ m.v 106 → False := by
  intro p2322 n988
  have p2185 : m.v 103 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280070 m tmp)
  exact neg_trans p2185 p2322 n988

theorem c285436 (m : Model) : m.v 21 ≤ m.v 206 → ¬ m.v 103 ≤ m.v 206 → False := by
  intro p3689 n996
  have p2185 : m.v 103 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280070 m tmp)
  exact neg_trans p2185 p3689 n996

theorem c285447 (m : Model) : m.v 22 ≤ m.v 15 → ¬ m.v 103 ≤ m.v 15 → False := by
  intro p4776 n3166
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  exact neg_trans p22 p4776 n3166

theorem c285456 (m : Model) : m.v 22 ≤ m.v 105 → ¬ m.v 103 ≤ m.v 105 → False := by
  intro p2460 n974
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  exact neg_trans p22 p2460 n974

theorem c285457 (m : Model) : m.v 22 ≤ m.v 106 → ¬ m.v 103 ≤ m.v 106 → False := by
  intro p2506 n988
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  exact neg_trans p22 p2506 n988

theorem c285459 (m : Model) : m.v 22 ≤ m.v 123 → ¬ m.v 103 ≤ m.v 123 → False := by
  intro p2048 n972
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  exact neg_trans p22 p2048 n972

theorem c285486 (m : Model) : m.v 103 ≤ m.v 24 → m.v 24 ≤ m.v 193 → False := by
  intro p2476 p3628
  have n882 : ¬ m.v 103 ≤ m.v 193 := (fun tmp => c277287 m tmp)
  exact neg_trans p2476 p3628 n882

theorem c285499 (m : Model) : m.v 103 ≤ m.v 41 → m.v 41 ≤ m.v 193 → False := by
  intro p2019 p2938
  have n882 : ¬ m.v 103 ≤ m.v 193 := (fun tmp => c277287 m tmp)
  exact neg_trans p2019 p2938 n882

theorem c285502 (m : Model) : m.v 103 ≤ m.v 42 → m.v 42 ≤ m.v 193 → False := by
  intro p2065 p2984
  have n882 : ¬ m.v 103 ≤ m.v 193 := (fun tmp => c277287 m tmp)
  exact neg_trans p2065 p2984 n882

theorem c285512 (m : Model) : m.v 102 ≤ m.v 14 → ¬ m.v 103 ≤ m.v 14 → False := by
  intro p2936 n3120
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p2936 n3120

theorem c285513 (m : Model) : m.v 102 ≤ m.v 15 → ¬ m.v 103 ≤ m.v 15 → False := by
  intro p2982 n3166
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p2982 n3166

theorem c285516 (m : Model) : m.v 102 ≤ m.v 23 → ¬ m.v 103 ≤ m.v 23 → False := by
  intro p2246 n2430
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p2246 n2430

theorem c285517 (m : Model) : m.v 102 ≤ m.v 24 → ¬ m.v 103 ≤ m.v 24 → False := by
  intro p2292 n2476
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p2292 n2476

theorem c285527 (m : Model) : m.v 102 ≤ m.v 123 → ¬ m.v 103 ≤ m.v 123 → False := by
  intro p6127 n972
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p6127 n972

theorem c285529 (m : Model) : m.v 102 ≤ m.v 125 → ¬ m.v 103 ≤ m.v 125 → False := by
  intro p6219 n1000
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p6219 n1000

theorem c285539 (m : Model) : m.v 102 ≤ m.v 204 → ¬ m.v 103 ≤ m.v 204 → False := by
  intro p5207 n968
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p5207 n968

theorem c285541 (m : Model) : m.v 102 ≤ m.v 206 → ¬ m.v 103 ≤ m.v 206 → False := by
  intro p5299 n996
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p889 p5299 n996

theorem c285552 (m : Model) : m.v 103 ≤ m.v 105 → m.v 105 ≤ m.v 112 → False := by
  intro p974 p6158
  have n886 : ¬ m.v 103 ≤ m.v 112 := (fun tmp => c277289 m tmp)
  exact neg_trans p974 p6158 n886

theorem c285569 (m : Model) : m.v 103 ≤ m.v 113 → False := by
  intro p6096
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  have n960 : ¬ m.v 103 ≤ m.v 104 := (fun tmp => c277315 m tmp)
  exact neg_trans p6096 p899 n960

theorem c285570 (m : Model) : m.v 103 = m.v 113 → False := by
  intro p6104
  have n6096 : ¬ m.v 103 ≤ m.v 113 := (fun tmp => c285569 m tmp)
  exact neg_eq_left p6104 n6096

theorem c285571 (m : Model) : ¬ m.v 113 ≤ m.v 103 → False := by
  intro n6097
  have n6096 : ¬ m.v 103 ≤ m.v 113 := (fun tmp => c285569 m tmp)
  exact neg_total n6096 n6097

theorem c285635 (m : Model) : m.v 103 ≤ m.v 194 → False := by
  intro p5176
  have p895 : m.v 194 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277489 m tmp)
  have n960 : ¬ m.v 103 ≤ m.v 104 := (fun tmp => c277315 m tmp)
  exact neg_trans p5176 p895 n960

theorem c285636 (m : Model) : m.v 103 = m.v 194 → False := by
  intro p5184
  have n5176 : ¬ m.v 103 ≤ m.v 194 := (fun tmp => c285635 m tmp)
  exact neg_eq_left p5184 n5176

theorem c285637 (m : Model) : ¬ m.v 194 ≤ m.v 103 → False := by
  intro n5177
  have n5176 : ¬ m.v 103 ≤ m.v 194 := (fun tmp => c285635 m tmp)
  exact neg_total n5176 n5177

theorem c285709 (m : Model) : m.v 103 ≤ m.v 284 → False := by
  intro p4517
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  have n886 : ¬ m.v 103 ≤ m.v 112 := (fun tmp => c277289 m tmp)
  exact neg_trans p4517 p1094 n886

theorem c285710 (m : Model) : m.v 103 = m.v 284 → False := by
  intro p4525
  have n4517 : ¬ m.v 103 ≤ m.v 284 := (fun tmp => c285709 m tmp)
  exact neg_eq_left p4525 n4517

theorem c285800 (m : Model) : m.v 11 ≤ m.v 105 → ¬ m.v 104 ≤ m.v 105 → False := by
  intro p59 n1016
  have p42 : m.v 104 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277424 m tmp)
  exact neg_trans p42 p59 n1016

theorem c285802 (m : Model) : m.v 11 ≤ m.v 107 → ¬ m.v 104 ≤ m.v 107 → False := by
  intro p90 n1044
  have p42 : m.v 104 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277424 m tmp)
  exact neg_trans p42 p90 n1044

theorem c285836 (m : Model) : m.v 12 ≤ m.v 105 → ¬ m.v 104 ≤ m.v 105 → False := by
  intro p2966 n1016
  have p2921 : m.v 104 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278305 m tmp)
  exact neg_trans p2921 p2966 n1016

theorem c285838 (m : Model) : m.v 12 ≤ m.v 107 → ¬ m.v 104 ≤ m.v 107 → False := by
  intro p3058 n1044
  have p2921 : m.v 104 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278305 m tmp)
  exact neg_trans p2921 p3058 n1044

theorem c285866 (m : Model) : m.v 13 ≤ m.v 105 → ¬ m.v 104 ≤ m.v 105 → False := by
  intro p3150 n1016
  have p3105 : m.v 104 ≤ m.v 13 := Classical.byContradiction (fun tmp => c278858 m tmp)
  exact neg_trans p3105 p3150 n1016

theorem c285896 (m : Model) : m.v 14 ≤ m.v 105 → ¬ m.v 104 ≤ m.v 105 → False := by
  intro p3288 n1016
  have p40 : m.v 104 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277443 m tmp)
  exact neg_trans p40 p3288 n1016

theorem c285930 (m : Model) : m.v 21 ≤ m.v 15 → ¬ m.v 104 ≤ m.v 15 → False := by
  intro p4592 n3304
  have p2231 : m.v 104 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280076 m tmp)
  exact neg_trans p2231 p4592 n3304

theorem c285990 (m : Model) : m.v 23 ≤ m.v 15 → ¬ m.v 104 ≤ m.v 15 → False := by
  intro p4914 n3304
  have p38 : m.v 104 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277461 m tmp)
  exact neg_trans p38 p4914 n3304

theorem c286034 (m : Model) : m.v 104 ≤ m.v 41 → m.v 41 ≤ m.v 113 → False := by
  intro p1973 p2202
  have n900 : ¬ m.v 104 ≤ m.v 113 := (fun tmp => c277297 m tmp)
  exact neg_trans p1973 p2202 n900

theorem c286048 (m : Model) : m.v 102 ≤ m.v 15 → ¬ m.v 104 ≤ m.v 15 → False := by
  intro p2982 n3304
  have p903 : m.v 104 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277477 m tmp)
  exact neg_trans p903 p2982 n3304

theorem c286051 (m : Model) : m.v 102 ≤ m.v 24 → ¬ m.v 104 ≤ m.v 24 → False := by
  intro p2292 n2614
  have p903 : m.v 104 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277477 m tmp)
  exact neg_trans p903 p2292 n2614

theorem c286124 (m : Model) : m.v 104 ≤ m.v 105 → m.v 105 ≤ m.v 194 → False := by
  intro p1016 p5376
  have n896 : ¬ m.v 104 ≤ m.v 194 := (fun tmp => c277295 m tmp)
  exact neg_trans p1016 p5376 n896

theorem c286162 (m : Model) : m.v 104 ≤ m.v 134 → m.v 134 ≤ m.v 113 → False := by
  intro p1042 p1188
  have n900 : ¬ m.v 104 ≤ m.v 113 := (fun tmp => c277297 m tmp)
  exact neg_trans p1042 p1188 n900

theorem c286172 (m : Model) : m.v 104 ≤ m.v 193 → ¬ m.v 104 ≤ m.v 112 → False := by
  intro p5192 n6112
  have p879 : m.v 193 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277493 m tmp)
  exact neg_trans p5192 p879 n6112

theorem c286216 (m : Model) : m.v 104 ≤ m.v 284 → False := by
  intro p4471
  have p1092 : m.v 284 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277497 m tmp)
  have n900 : ¬ m.v 104 ≤ m.v 113 := (fun tmp => c277297 m tmp)
  exact neg_trans p4471 p1092 n900

theorem c286217 (m : Model) : m.v 104 = m.v 284 → False := by
  intro p4479
  have n4471 : ¬ m.v 104 ≤ m.v 284 := (fun tmp => c286216 m tmp)
  exact neg_eq_left p4479 n4471

theorem c286236 (m : Model) : m.v 104 ≤ m.v 296 → m.v 296 ≤ m.v 113 → False := by
  intro p4657 p1184
  have n900 : ¬ m.v 104 ≤ m.v 113 := (fun tmp => c277297 m tmp)
  exact neg_trans p4657 p1184 n900

theorem c286316 (m : Model) : m.v 105 ≤ m.v 104 → ¬ m.v 105 ≤ m.v 23 → False := by
  intro p1015 n2599
  have p38 : m.v 104 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277461 m tmp)
  exact neg_trans p1015 p38 n2599

theorem c286319 (m : Model) : m.v 105 ≤ m.v 112 → ¬ m.v 105 ≤ m.v 11 → False := by
  intro p6158 n58
  have p2860 : m.v 112 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277791 m tmp)
  exact neg_trans p6158 p2860 n58

theorem c286323 (m : Model) : m.v 105 ≤ m.v 112 → ¬ m.v 105 ≤ m.v 22 → False := by
  intro p6158 n2461
  have p1909 : m.v 112 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280651 m tmp)
  exact neg_trans p6158 p1909 n2461

theorem c286324 (m : Model) : m.v 105 ≤ m.v 112 → ¬ m.v 105 ≤ m.v 102 → False := by
  intro p6158 n917
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p6158 p887 n917

theorem c286325 (m : Model) : m.v 105 ≤ m.v 112 → ¬ m.v 105 ≤ m.v 103 → False := by
  intro p6158 n973
  have p885 : m.v 112 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277483 m tmp)
  exact neg_trans p6158 p885 n973

theorem c286352 (m : Model) : m.v 105 ≤ m.v 193 → ¬ m.v 105 ≤ m.v 102 → False := by
  intro p5238 n917
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p5238 p883 n917

theorem c286354 (m : Model) : m.v 105 ≤ m.v 193 → ¬ m.v 105 ≤ m.v 112 → False := by
  intro p5238 n6158
  have p879 : m.v 193 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277493 m tmp)
  exact neg_trans p5238 p879 n6158

theorem c286355 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 11 → False := by
  intro p5376 n58
  have p2216 : m.v 194 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277940 m tmp)
  exact neg_trans p5376 p2216 n58

theorem c286356 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 12 → False := by
  intro p5376 n2967
  have p1986 : m.v 194 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278466 m tmp)
  exact neg_trans p5376 p1986 n2967

theorem c286357 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 14 → False := by
  intro p5376 n3289
  have p1896 : m.v 194 ≤ m.v 14 := Classical.byContradiction (fun tmp => c279428 m tmp)
  exact neg_trans p5376 p1896 n3289

theorem c286358 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 21 → False := by
  intro p5376 n2277
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  exact neg_trans p5376 p354 n2277

theorem c286359 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 22 → False := by
  intro p5376 n2461
  have p3567 : m.v 194 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280686 m tmp)
  exact neg_trans p5376 p3567 n2461

theorem c286360 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 23 → False := by
  intro p5376 n2599
  have p352 : m.v 194 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277462 m tmp)
  exact neg_trans p5376 p352 n2599

theorem c286361 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 102 → False := by
  intro p5376 n917
  have p897 : m.v 194 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277481 m tmp)
  exact neg_trans p5376 p897 n917

theorem c286362 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 103 → False := by
  intro p5376 n973
  have p5177 : m.v 194 ≤ m.v 103 := Classical.byContradiction (fun tmp => c285637 m tmp)
  exact neg_trans p5376 p5177 n973

theorem c286363 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 104 → False := by
  intro p5376 n1015
  have p895 : m.v 194 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277489 m tmp)
  exact neg_trans p5376 p895 n1015

theorem c286364 (m : Model) : m.v 105 ≤ m.v 194 → ¬ m.v 105 ≤ m.v 113 → False := by
  intro p5376 n6296
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p5376 p893 n6296

theorem c286546 (m : Model) : m.v 107 ≤ m.v 103 → ¬ m.v 107 ≤ m.v 12 → False := by
  intro p1001 n3059
  have p2875 : m.v 103 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278301 m tmp)
  exact neg_trans p1001 p2875 n3059

theorem c286565 (m : Model) : m.v 107 ≤ m.v 112 → ¬ m.v 107 ≤ m.v 102 → False := by
  intro p6250 n945
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p6250 p887 n945

theorem c286593 (m : Model) : m.v 107 ≤ m.v 193 → ¬ m.v 107 ≤ m.v 102 → False := by
  intro p5330 n945
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p5330 p883 n945

theorem c286659 (m : Model) : m.v 11 ≤ m.v 115 → ¬ m.v 112 ≤ m.v 115 → False := by
  intro p2997 n1131
  have p2860 : m.v 112 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277791 m tmp)
  exact neg_trans p2860 p2997 n1131

theorem c286689 (m : Model) : m.v 12 ≤ m.v 115 → ¬ m.v 112 ≤ m.v 115 → False := by
  intro p153 n1131
  have p104 : m.v 112 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277431 m tmp)
  exact neg_trans p104 p153 n1131

theorem c286724 (m : Model) : m.v 13 ≤ m.v 114 → ¬ m.v 112 ≤ m.v 114 → False := by
  intro p3610 n1116
  have p102 : m.v 112 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277438 m tmp)
  exact neg_trans p102 p3610 n1116

theorem c286755 (m : Model) : m.v 21 ≤ m.v 15 → ¬ m.v 112 ≤ m.v 15 → False := by
  intro p4592 n3626
  have p1955 : m.v 112 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280102 m tmp)
  exact neg_trans p1955 p4592 n3626

theorem c286768 (m : Model) : m.v 21 ≤ m.v 115 → ¬ m.v 112 ≤ m.v 115 → False := by
  intro p2092 n1131
  have p1955 : m.v 112 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280102 m tmp)
  exact neg_trans p1955 p2092 n1131

theorem c286777 (m : Model) : m.v 21 ≤ m.v 286 → ¬ m.v 112 ≤ m.v 286 → False := by
  intro p3183 n1125
  have p1955 : m.v 112 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280102 m tmp)
  exact neg_trans p1955 p3183 n1125

theorem c286786 (m : Model) : m.v 22 ≤ m.v 15 → ¬ m.v 112 ≤ m.v 15 → False := by
  intro p4776 n3626
  have p1909 : m.v 112 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280651 m tmp)
  exact neg_trans p1909 p4776 n3626

theorem c286802 (m : Model) : m.v 22 ≤ m.v 196 → ¬ m.v 112 ≤ m.v 196 → False := by
  intro p3658 n4808
  have p1909 : m.v 112 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280651 m tmp)
  exact neg_trans p1909 p3658 n4808

theorem c286808 (m : Model) : m.v 22 ≤ m.v 286 → ¬ m.v 112 ≤ m.v 286 → False := by
  intro p2999 n1125
  have p1909 : m.v 112 ≤ m.v 22 := Classical.byContradiction (fun tmp => c280651 m tmp)
  exact neg_trans p1909 p2999 n1125

theorem c286817 (m : Model) : m.v 31 ≤ m.v 15 → ¬ m.v 112 ≤ m.v 15 → False := by
  intro p5236 n3626
  have p100 : m.v 112 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277466 m tmp)
  exact neg_trans p100 p5236 n3626

theorem c286829 (m : Model) : m.v 31 ≤ m.v 123 → ¬ m.v 112 ≤ m.v 123 → False := by
  intro p2278 n1114
  have p100 : m.v 112 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277466 m tmp)
  exact neg_trans p100 p2278 n1114

theorem c286867 (m : Model) : m.v 112 ≤ m.v 41 → m.v 41 ≤ m.v 193 → False := by
  intro p2249 p2938
  have n880 : ¬ m.v 112 ≤ m.v 193 := (fun tmp => c277286 m tmp)
  exact neg_trans p2249 p2938 n880

theorem c286869 (m : Model) : m.v 112 ≤ m.v 42 → m.v 42 ≤ m.v 193 → False := by
  intro p2295 p2984
  have n880 : ¬ m.v 112 ≤ m.v 193 := (fun tmp => c277286 m tmp)
  exact neg_trans p2295 p2984 n880

theorem c286877 (m : Model) : m.v 102 ≤ m.v 14 → ¬ m.v 112 ≤ m.v 14 → False := by
  intro p2936 n3580
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p887 p2936 n3580

theorem c286878 (m : Model) : m.v 102 ≤ m.v 15 → ¬ m.v 112 ≤ m.v 15 → False := by
  intro p2982 n3626
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p887 p2982 n3626

theorem c286906 (m : Model) : m.v 102 ≤ m.v 285 → ¬ m.v 112 ≤ m.v 285 → False := by
  intro p4747 n1110
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p887 p4747 n1110

theorem c286920 (m : Model) : m.v 103 ≤ m.v 42 → ¬ m.v 112 ≤ m.v 42 → False := by
  intro p2065 n2295
  have p885 : m.v 112 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277483 m tmp)
  exact neg_trans p885 p2065 n2295

theorem c286957 (m : Model) : m.v 112 ≤ m.v 105 → m.v 105 ≤ m.v 193 → False := by
  intro p6159 p5238
  have n880 : ¬ m.v 112 ≤ m.v 193 := (fun tmp => c277286 m tmp)
  exact neg_trans p6159 p5238 n880

theorem c286976 (m : Model) : m.v 112 ≤ m.v 123 → m.v 123 ≤ m.v 113 → False := by
  intro p1114 p7017
  have n1101 : ¬ m.v 112 ≤ m.v 113 := (fun tmp => c277323 m tmp)
  exact neg_trans p1114 p7017 n1101

theorem c287006 (m : Model) : m.v 112 ≤ m.v 194 → False := by
  intro p4716
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  have n1101 : ¬ m.v 112 ≤ m.v 113 := (fun tmp => c277323 m tmp)
  exact neg_trans p4716 p893 n1101

theorem c287007 (m : Model) : m.v 112 = m.v 194 → False := by
  intro p4724
  have n4716 : ¬ m.v 112 ≤ m.v 194 := (fun tmp => c287006 m tmp)
  exact neg_eq_left p4724 n4716

theorem c287008 (m : Model) : ¬ m.v 194 ≤ m.v 112 → False := by
  intro n4717
  have n4716 : ¬ m.v 112 ≤ m.v 194 := (fun tmp => c287006 m tmp)
  exact neg_total n4716 n4717

theorem c287026 (m : Model) : m.v 112 ≤ m.v 203 → False := by
  intro p4532
  have p949 : m.v 203 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277498 m tmp)
  have n1099 : ¬ m.v 112 ≤ m.v 122 := (fun tmp => c277322 m tmp)
  exact neg_trans p4532 p949 n1099

theorem c287027 (m : Model) : m.v 112 = m.v 203 → False := by
  intro p4540
  have n4532 : ¬ m.v 112 ≤ m.v 203 := (fun tmp => c287026 m tmp)
  exact neg_eq_left p4540 n4532

theorem c287044 (m : Model) : m.v 112 ≤ m.v 285 → m.v 285 ≤ m.v 113 → False := by
  intro p1110 p5639
  have n1101 : ¬ m.v 112 ≤ m.v 113 := (fun tmp => c277323 m tmp)
  exact neg_trans p1110 p5639 n1101

theorem c287176 (m : Model) : m.v 11 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p2951 n1161
  have p2906 : m.v 113 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277794 m tmp)
  exact neg_trans p2906 p2951 n1161

theorem c287182 (m : Model) : m.v 11 ≤ m.v 132 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro p3273 n1159
  have p2906 : m.v 113 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277794 m tmp)
  exact neg_trans p2906 p3273 n1159

theorem c287206 (m : Model) : m.v 12 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p137 n1161
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  exact neg_trans p120 p137 n1161

theorem c287212 (m : Model) : m.v 12 ≤ m.v 132 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro p3733 n1159
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  exact neg_trans p120 p3733 n1159

theorem c287224 (m : Model) : m.v 12 ≤ m.v 294 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro p2585 n1155
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  exact neg_trans p120 p2585 n1155

theorem c287272 (m : Model) : m.v 14 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p3748 n1161
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  exact neg_trans p118 p3748 n1161

theorem c287278 (m : Model) : m.v 14 ≤ m.v 132 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro p247 n1159
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  exact neg_trans p118 p247 n1159

theorem c287287 (m : Model) : m.v 14 ≤ m.v 294 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro p2265 n1155
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  exact neg_trans p118 p2265 n1155

theorem c287311 (m : Model) : m.v 21 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p2046 n1161
  have p2001 : m.v 113 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280109 m tmp)
  exact neg_trans p2001 p2046 n1161

theorem c287323 (m : Model) : m.v 21 ≤ m.v 294 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro p3275 n1155
  have p2001 : m.v 113 ≤ m.v 21 := Classical.byContradiction (fun tmp => c280109 m tmp)
  exact neg_trans p2001 p3275 n1155

theorem c287341 (m : Model) : m.v 23 ≤ m.v 132 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro p2050 n1159
  have p1911 : m.v 113 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281193 m tmp)
  exact neg_trans p1911 p2050 n1159

theorem c287351 (m : Model) : m.v 23 ≤ m.v 294 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro p2955 n1155
  have p1911 : m.v 113 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281193 m tmp)
  exact neg_trans p1911 p2955 n1155

theorem c287383 (m : Model) : m.v 31 ≤ m.v 296 → ¬ m.v 113 ≤ m.v 296 → False := by
  intro p4105 n1185
  have p2417 : m.v 113 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281976 m tmp)
  exact neg_trans p2417 p4105 n1185

theorem c287399 (m : Model) : m.v 32 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p2600 n1161
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  exact neg_trans p116 p2600 n1161

theorem c287402 (m : Model) : m.v 32 ≤ m.v 132 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro p2280 n1159
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  exact neg_trans p116 p2280 n1159

theorem c287427 (m : Model) : m.v 113 ≤ m.v 33 → m.v 33 ≤ m.v 194 → False := by
  intro p2617 p3306
  have n894 : ¬ m.v 113 ≤ m.v 194 := (fun tmp => c277294 m tmp)
  exact neg_trans p2617 p3306 n894

theorem c287433 (m : Model) : m.v 113 ≤ m.v 41 → m.v 41 ≤ m.v 194 → False := by
  intro p2203 p2892
  have n894 : ¬ m.v 113 ≤ m.v 194 := (fun tmp => c277294 m tmp)
  exact neg_trans p2203 p2892 n894

theorem c287435 (m : Model) : m.v 113 ≤ m.v 51 → m.v 51 ≤ m.v 194 → False := by
  intro p2297 p2986
  have n894 : ¬ m.v 113 ≤ m.v 194 := (fun tmp => c277294 m tmp)
  exact neg_trans p2297 p2986 n894

theorem c287446 (m : Model) : m.v 102 ≤ m.v 33 → ¬ m.v 113 ≤ m.v 33 → False := by
  intro p2062 n2617
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p901 p2062 n2617

theorem c287453 (m : Model) : m.v 102 ≤ m.v 115 → ¬ m.v 113 ≤ m.v 115 → False := by
  intro p930 n1176
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p901 p930 n1176

theorem c287458 (m : Model) : m.v 102 ≤ m.v 132 → ¬ m.v 113 ≤ m.v 132 → False := by
  intro p6265 n1159
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p901 p6265 n1159

theorem c287473 (m : Model) : m.v 102 ≤ m.v 294 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro p4885 n1155
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p901 p4885 n1155

theorem c287520 (m : Model) : m.v 104 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p6280 n1161
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p899 p6280 n1161

theorem c287521 (m : Model) : m.v 104 ≤ m.v 115 → ¬ m.v 113 ≤ m.v 115 → False := by
  intro p6326 n1176
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p899 p6326 n1176

theorem c287539 (m : Model) : m.v 104 ≤ m.v 294 → ¬ m.v 113 ≤ m.v 294 → False := by
  intro p4565 n1155
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p899 p4565 n1155

theorem c287549 (m : Model) : m.v 113 ≤ m.v 105 → m.v 105 ≤ m.v 194 → False := by
  intro p6297 p5376
  have n894 : ¬ m.v 113 ≤ m.v 194 := (fun tmp => c277294 m tmp)
  exact neg_trans p6297 p5376 n894

theorem c287564 (m : Model) : m.v 112 ≤ m.v 114 → ¬ m.v 113 ≤ m.v 114 → False := by
  intro p1116 n1161
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p1100 p1116 n1161

theorem c287584 (m : Model) : m.v 112 ≤ m.v 296 → ¬ m.v 113 ≤ m.v 296 → False := by
  intro p5715 n1185
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p1100 p5715 n1185

theorem c287628 (m : Model) : m.v 113 ≤ m.v 203 → False := by
  intro p4486
  have p949 : m.v 203 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277498 m tmp)
  have n1097 : ¬ m.v 113 ≤ m.v 122 := (fun tmp => c277321 m tmp)
  exact neg_trans p4486 p949 n1097

theorem c287629 (m : Model) : m.v 113 = m.v 203 → False := by
  intro p4494
  have n4486 : ¬ m.v 113 ≤ m.v 203 := (fun tmp => c287628 m tmp)
  exact neg_eq_left p4494 n4486

theorem c287658 (m : Model) : m.v 113 ≤ m.v 286 → ¬ m.v 113 ≤ m.v 376 → False := by
  intro p5684 n5255
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p5684 p1696 n5255

theorem c287662 (m : Model) : m.v 113 ≤ m.v 287 → ¬ m.v 113 ≤ m.v 296 → False := by
  intro p5730 n1185
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p5730 p1714 n1185

theorem c287686 (m : Model) : m.v 113 ≤ m.v 296 → m.v 296 ≤ m.v 194 → False := by
  intro p1185 p1477
  have n894 : ¬ m.v 113 ≤ m.v 194 := (fun tmp => c277294 m tmp)
  exact neg_trans p1185 p1477 n894

theorem c287691 (m : Model) : m.v 113 ≤ m.v 296 → ¬ m.v 113 ≤ m.v 467 → False := by
  intro p1185 n5533
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p1185 p1782 n5533

theorem c287764 (m : Model) : m.v 114 ≤ m.v 103 → ¬ m.v 114 ≤ m.v 102 → False := by
  intro p6143 n915
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p6143 p889 n915

theorem c287776 (m : Model) : m.v 114 ≤ m.v 112 → ¬ m.v 114 ≤ m.v 31 → False := by
  intro p1115 n2463
  have p100 : m.v 112 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277466 m tmp)
  exact neg_trans p1115 p100 n2463

theorem c287779 (m : Model) : m.v 114 ≤ m.v 113 → ¬ m.v 114 ≤ m.v 11 → False := by
  intro p1160 n2952
  have p2906 : m.v 113 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277794 m tmp)
  exact neg_trans p1160 p2906 n2952

theorem c287780 (m : Model) : m.v 114 ≤ m.v 113 → ¬ m.v 114 ≤ m.v 12 → False := by
  intro p1160 n136
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  exact neg_trans p1160 p120 n136

theorem c287781 (m : Model) : m.v 114 ≤ m.v 113 → ¬ m.v 114 ≤ m.v 13 → False := by
  intro p1160 n3611
  have p3565 : m.v 113 ≤ m.v 13 := Classical.byContradiction (fun tmp => c278882 m tmp)
  exact neg_trans p1160 p3565 n3611

theorem c287784 (m : Model) : m.v 114 ≤ m.v 113 → ¬ m.v 114 ≤ m.v 31 → False := by
  intro p1160 n2463
  have p2417 : m.v 113 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281976 m tmp)
  exact neg_trans p1160 p2417 n2463

theorem c287785 (m : Model) : m.v 114 ≤ m.v 113 → ¬ m.v 114 ≤ m.v 32 → False := by
  intro p1160 n2601
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  exact neg_trans p1160 p116 n2601

theorem c287789 (m : Model) : m.v 114 ≤ m.v 113 → ¬ m.v 114 ≤ m.v 112 → False := by
  intro p1160 n1115
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p1160 p1100 n1115

theorem c287799 (m : Model) : m.v 114 ≤ m.v 122 → ¬ m.v 114 ≤ m.v 112 → False := by
  intro p7032 n1115
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p7032 p1098 n1115

theorem c287806 (m : Model) : m.v 114 ≤ m.v 193 → ¬ m.v 114 ≤ m.v 102 → False := by
  intro p4778 n915
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p4778 p883 n915

theorem c287829 (m : Model) : m.v 114 ≤ m.v 284 → ¬ m.v 114 ≤ m.v 112 → False := by
  intro p5654 n1115
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p5654 p1094 n1115

theorem c287855 (m : Model) : m.v 114 ≤ m.v 294 → ¬ m.v 114 ≤ m.v 466 → False := by
  intro p1153 n5395
  have p1769 : m.v 294 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277529 m tmp)
  exact neg_trans p1153 p1769 n5395

theorem c287946 (m : Model) : m.v 115 ≤ m.v 122 → ¬ m.v 115 ≤ m.v 112 → False := by
  intro p7078 n1130
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p7078 p1098 n1130

theorem c287976 (m : Model) : m.v 115 ≤ m.v 284 → ¬ m.v 115 ≤ m.v 112 → False := by
  intro p5700 n1130
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p5700 p1094 n1130

theorem c287981 (m : Model) : m.v 115 ≤ m.v 284 → ¬ m.v 115 ≤ m.v 295 → False := by
  intro p5700 n1168
  have p1702 : m.v 284 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277502 m tmp)
  exact neg_trans p5700 p1702 n1168

theorem c288000 (m : Model) : m.v 115 ≤ m.v 294 → ¬ m.v 115 ≤ m.v 295 → False := by
  intro p5930 n1168
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  exact neg_trans p5930 p1775 n1168

theorem c288061 (m : Model) : m.v 116 ≤ m.v 103 → ¬ m.v 116 ≤ m.v 102 → False := by
  intro p6235 n943
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p6235 p889 n943

theorem c288077 (m : Model) : m.v 116 ≤ m.v 113 → ¬ m.v 116 ≤ m.v 12 → False := by
  intro p1190 n168
  have p120 : m.v 113 ≤ m.v 12 := Classical.byContradiction (fun tmp => c277432 m tmp)
  exact neg_trans p1190 p120 n168

theorem c288079 (m : Model) : m.v 116 ≤ m.v 113 → ¬ m.v 116 ≤ m.v 14 → False := by
  intro p1190 n3841
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  exact neg_trans p1190 p118 n3841

theorem c288083 (m : Model) : m.v 116 ≤ m.v 113 → ¬ m.v 116 ≤ m.v 102 → False := by
  intro p1190 n943
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p1190 p901 n943

theorem c288085 (m : Model) : m.v 116 ≤ m.v 113 → ¬ m.v 116 ≤ m.v 104 → False := by
  intro p1190 n6373
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p1190 p899 n6373

theorem c288096 (m : Model) : m.v 116 ≤ m.v 122 → ¬ m.v 116 ≤ m.v 112 → False := by
  intro p7124 n1145
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p7124 p1098 n1145

theorem c288097 (m : Model) : m.v 116 ≤ m.v 122 → ¬ m.v 116 ≤ m.v 113 → False := by
  intro p7124 n1190
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p7124 p1096 n1190

theorem c288103 (m : Model) : m.v 116 ≤ m.v 193 → ¬ m.v 116 ≤ m.v 102 → False := by
  intro p4870 n943
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p4870 p883 n943

theorem c288126 (m : Model) : m.v 116 ≤ m.v 284 → ¬ m.v 116 ≤ m.v 112 → False := by
  intro p5746 n1145
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p5746 p1094 n1145

theorem c288127 (m : Model) : m.v 116 ≤ m.v 284 → ¬ m.v 116 ≤ m.v 113 → False := by
  intro p5746 n1190
  have p1092 : m.v 284 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277497 m tmp)
  exact neg_trans p5746 p1092 n1190

theorem c288145 (m : Model) : m.v 116 ≤ m.v 287 → ¬ m.v 116 ≤ m.v 305 → False := by
  intro p1138 n1213
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1138 p1742 n1213

theorem c288174 (m : Model) : m.v 116 ≤ m.v 377 → ¬ m.v 116 ≤ m.v 386 → False := by
  intro p5167 n5213
  have p1844 : m.v 377 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277565 m tmp)
  exact neg_trans p5167 p1844 n5213

theorem c288404 (m : Model) : m.v 31 ≤ m.v 376 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p3783 n1260
  have p2233 : m.v 122 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281997 m tmp)
  exact neg_trans p2233 p3783 n1260

theorem c288405 (m : Model) : m.v 31 ≤ m.v 377 → ¬ m.v 122 ≤ m.v 377 → False := by
  intro p3829 n1275
  have p2233 : m.v 122 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281997 m tmp)
  exact neg_trans p2233 p3829 n1275

theorem c288435 (m : Model) : m.v 32 ≤ m.v 376 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p3645 n1260
  have p2187 : m.v 122 ≤ m.v 32 := Classical.byContradiction (fun tmp => c282565 m tmp)
  exact neg_trans p2187 p3645 n1260

theorem c288436 (m : Model) : m.v 32 ≤ m.v 377 → ¬ m.v 122 ≤ m.v 377 → False := by
  intro p3691 n1275
  have p2187 : m.v 122 ≤ m.v 32 := Classical.byContradiction (fun tmp => c282565 m tmp)
  exact neg_trans p2187 p3691 n1275

theorem c288443 (m : Model) : m.v 41 ≤ m.v 42 → ¬ m.v 122 ≤ m.v 42 → False := by
  intro p737 n2619
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  exact neg_trans p179 p737 n2619

theorem c288455 (m : Model) : m.v 41 ≤ m.v 193 → ¬ m.v 122 ≤ m.v 193 → False := by
  intro p2938 n4548
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  exact neg_trans p179 p2938 n4548

theorem c288470 (m : Model) : m.v 41 ≤ m.v 376 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p746 n1260
  have p179 : m.v 122 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277473 m tmp)
  exact neg_trans p179 p746 n1260

theorem c288610 (m : Model) : m.v 112 ≤ m.v 125 → ¬ m.v 122 ≤ m.v 125 → False := by
  intro p1144 n1281
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p1098 p1144 n1281

theorem c288612 (m : Model) : m.v 112 ≤ m.v 133 → ¬ m.v 122 ≤ m.v 133 → False := by
  intro p7047 n1264
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p1098 p7047 n1264

theorem c288613 (m : Model) : m.v 112 ≤ m.v 134 → ¬ m.v 122 ≤ m.v 134 → False := by
  intro p7093 n1279
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p1098 p7093 n1279

theorem c288627 (m : Model) : m.v 112 ≤ m.v 376 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p5393 n1260
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p1098 p5393 n1260

theorem c288628 (m : Model) : m.v 112 ≤ m.v 377 → ¬ m.v 122 ≤ m.v 377 → False := by
  intro p5439 n1275
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p1098 p5439 n1275

theorem c288645 (m : Model) : m.v 113 ≤ m.v 124 → ¬ m.v 122 ≤ m.v 124 → False := by
  intro p7062 n1266
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p1096 p7062 n1266

theorem c288646 (m : Model) : m.v 113 ≤ m.v 125 → ¬ m.v 122 ≤ m.v 125 → False := by
  intro p7108 n1281
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p1096 p7108 n1281

theorem c288664 (m : Model) : m.v 113 ≤ m.v 376 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p5255 n1260
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p1096 p5255 n1260

theorem c288665 (m : Model) : m.v 113 ≤ m.v 377 → ¬ m.v 122 ≤ m.v 377 → False := by
  intro p5301 n1275
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p1096 p5301 n1275

theorem c288709 (m : Model) : m.v 122 ≤ m.v 286 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p5408 n1260
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p5408 p1696 n1260

theorem c288714 (m : Model) : m.v 122 ≤ m.v 287 → ¬ m.v 122 ≤ m.v 377 → False := by
  intro p5454 n1275
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p5454 p1710 n1275

theorem c288725 (m : Model) : m.v 122 ≤ m.v 295 → ¬ m.v 122 ≤ m.v 376 → False := by
  intro p5270 n1260
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p5270 p1694 n1260

theorem c288729 (m : Model) : m.v 122 ≤ m.v 296 → ¬ m.v 122 ≤ m.v 377 → False := by
  intro p5316 n1275
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p5316 p1708 n1275

theorem c288732 (m : Model) : m.v 122 ≤ m.v 375 → m.v 375 ≤ m.v 203 → False := by
  intro p1245 p1534
  have n950 : ¬ m.v 122 ≤ m.v 203 := (fun tmp => c277310 m tmp)
  exact neg_trans p1245 p1534 n950

theorem c288796 (m : Model) : m.v 123 ≤ m.v 103 → ¬ m.v 123 ≤ m.v 22 → False := by
  intro p971 n2049
  have p22 : m.v 103 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277456 m tmp)
  exact neg_trans p971 p22 n2049

theorem c288820 (m : Model) : m.v 123 ≤ m.v 113 → ¬ m.v 123 ≤ m.v 112 → False := by
  intro p7017 n1113
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p7017 p1100 n1113

theorem c288839 (m : Model) : m.v 123 ≤ m.v 193 → ¬ m.v 123 ≤ m.v 103 → False := by
  intro p4594 n971
  have p881 : m.v 193 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277485 m tmp)
  exact neg_trans p4594 p881 n971

theorem c288862 (m : Model) : m.v 123 ≤ m.v 284 → ¬ m.v 123 ≤ m.v 112 → False := by
  intro p5378 n1113
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p5378 p1094 n1113

theorem c288864 (m : Model) : m.v 123 ≤ m.v 284 → ¬ m.v 123 ≤ m.v 122 → False := by
  intro p5378 n1250
  have p1090 : m.v 284 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277499 m tmp)
  exact neg_trans p5378 p1090 n1250

theorem c288869 (m : Model) : m.v 123 ≤ m.v 285 → ¬ m.v 123 ≤ m.v 286 → False := by
  intro p1106 n5500
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  exact neg_trans p1106 p1732 n5500

theorem c288870 (m : Model) : m.v 123 ≤ m.v 285 → ¬ m.v 123 ≤ m.v 287 → False := by
  intro p1106 n5546
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1106 p1746 n5546

theorem c288967 (m : Model) : m.v 124 ≤ m.v 113 → ¬ m.v 124 ≤ m.v 112 → False := by
  intro p7063 n1128
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p7063 p1100 n1128

theorem c288979 (m : Model) : m.v 124 ≤ m.v 122 → ¬ m.v 124 ≤ m.v 113 → False := by
  intro p1265 n7063
  have p1096 : m.v 122 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277495 m tmp)
  exact neg_trans p1265 p1096 n7063

theorem c289009 (m : Model) : m.v 124 ≤ m.v 284 → ¬ m.v 124 ≤ m.v 112 → False := by
  intro p5424 n1128
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p5424 p1094 n1128

theorem c289011 (m : Model) : m.v 124 ≤ m.v 284 → ¬ m.v 124 ≤ m.v 122 → False := by
  intro p5424 n1265
  have p1090 : m.v 284 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277499 m tmp)
  exact neg_trans p5424 p1090 n1265

theorem c289015 (m : Model) : m.v 124 ≤ m.v 284 → ¬ m.v 124 ≤ m.v 376 → False := by
  intro p5424 n1258
  have p1698 : m.v 284 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277504 m tmp)
  exact neg_trans p5424 p1698 n1258

theorem c289026 (m : Model) : m.v 124 ≤ m.v 286 → ¬ m.v 124 ≤ m.v 376 → False := by
  intro p1121 n1258
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p1121 p1696 n1258

theorem c289035 (m : Model) : m.v 124 ≤ m.v 295 → ¬ m.v 124 ≤ m.v 376 → False := by
  intro p5180 n1258
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p5180 p1694 n1258

theorem c289092 (m : Model) : m.v 125 ≤ m.v 103 → ¬ m.v 125 ≤ m.v 13 → False := by
  intro p999 n231
  have p24 : m.v 103 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277437 m tmp)
  exact neg_trans p999 p24 n231

theorem c289094 (m : Model) : m.v 125 ≤ m.v 103 → ¬ m.v 125 ≤ m.v 102 → False := by
  intro p999 n6220
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p999 p889 n6220

theorem c289117 (m : Model) : m.v 125 ≤ m.v 113 → ¬ m.v 125 ≤ m.v 112 → False := by
  intro p7109 n1143
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p7109 p1100 n1143

theorem c289159 (m : Model) : m.v 125 ≤ m.v 284 → ¬ m.v 125 ≤ m.v 112 → False := by
  intro p5470 n1143
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p5470 p1094 n1143

theorem c289166 (m : Model) : m.v 125 ≤ m.v 284 → ¬ m.v 125 ≤ m.v 377 → False := by
  intro p5470 n1273
  have p1712 : m.v 284 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277505 m tmp)
  exact neg_trans p5470 p1712 n1273

theorem c289181 (m : Model) : m.v 125 ≤ m.v 287 → ¬ m.v 125 ≤ m.v 386 → False := by
  intro p1136 n1303
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1136 p1738 n1303

theorem c289185 (m : Model) : m.v 125 ≤ m.v 296 → ¬ m.v 125 ≤ m.v 377 → False := by
  intro p5182 n1273
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p5182 p1708 n1273

theorem c289195 (m : Model) : m.v 125 ≤ m.v 375 → ¬ m.v 125 ≤ m.v 376 → False := by
  intro p5978 n6024
  have p1834 : m.v 375 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277554 m tmp)
  exact neg_trans p5978 p1834 n6024

theorem c289197 (m : Model) : m.v 125 ≤ m.v 375 → ¬ m.v 125 ≤ m.v 385 → False := by
  intro p5978 n6070
  have p1832 : m.v 375 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277556 m tmp)
  exact neg_trans p5978 p1832 n6070

theorem c289262 (m : Model) : m.v 132 ≤ m.v 113 → ¬ m.v 132 ≤ m.v 23 → False := by
  intro p1158 n2051
  have p1911 : m.v 113 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281193 m tmp)
  exact neg_trans p1158 p1911 n2051

theorem c289263 (m : Model) : m.v 132 ≤ m.v 113 → ¬ m.v 132 ≤ m.v 32 → False := by
  intro p1158 n2281
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  exact neg_trans p1158 p116 n2281

theorem c289312 (m : Model) : m.v 132 ≤ m.v 284 → ¬ m.v 132 ≤ m.v 113 → False := by
  intro p5240 n1158
  have p1092 : m.v 284 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277497 m tmp)
  exact neg_trans p5240 p1092 n1158

theorem c289313 (m : Model) : m.v 132 ≤ m.v 284 → ¬ m.v 132 ≤ m.v 122 → False := by
  intro p5240 n1248
  have p1090 : m.v 284 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277499 m tmp)
  exact neg_trans p5240 p1090 n1248

theorem c289324 (m : Model) : m.v 132 ≤ m.v 294 → ¬ m.v 132 ≤ m.v 304 → False := by
  intro p1151 n5410
  have p1773 : m.v 294 ≤ m.v 304 := Classical.byContradiction (fun tmp => c277527 m tmp)
  exact neg_trans p1151 p1773 n5410

theorem c289346 (m : Model) : m.v 132 ≤ m.v 375 → ¬ m.v 132 ≤ m.v 385 → False := by
  intro p1241 n5686
  have p1832 : m.v 375 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277556 m tmp)
  exact neg_trans p1241 p1832 n5686

theorem c289413 (m : Model) : m.v 133 ≤ m.v 113 → ¬ m.v 133 ≤ m.v 102 → False := by
  intro p1173 n6312
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p1173 p901 n6312

theorem c289427 (m : Model) : m.v 133 ≤ m.v 122 → ¬ m.v 133 ≤ m.v 112 → False := by
  intro p1263 n7048
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p1263 p1098 n7048

theorem c289461 (m : Model) : m.v 133 ≤ m.v 284 → ¬ m.v 133 ≤ m.v 113 → False := by
  intro p5286 n1173
  have p1092 : m.v 284 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277497 m tmp)
  exact neg_trans p5286 p1092 n1173

theorem c289462 (m : Model) : m.v 133 ≤ m.v 284 → ¬ m.v 133 ≤ m.v 122 → False := by
  intro p5286 n1263
  have p1090 : m.v 284 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277499 m tmp)
  exact neg_trans p5286 p1090 n1263

theorem c289466 (m : Model) : m.v 133 ≤ m.v 284 → ¬ m.v 133 ≤ m.v 376 → False := by
  intro p5286 n1256
  have p1698 : m.v 284 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277504 m tmp)
  exact neg_trans p5286 p1698 n1256

theorem c289471 (m : Model) : m.v 133 ≤ m.v 286 → ¬ m.v 133 ≤ m.v 376 → False := by
  intro p5196 n1256
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p5196 p1696 n1256

theorem c289474 (m : Model) : m.v 133 ≤ m.v 294 → ¬ m.v 133 ≤ m.v 295 → False := by
  intro p5518 n1166
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  exact neg_trans p5518 p1775 n1166

theorem c289562 (m : Model) : m.v 134 ≤ m.v 113 → ¬ m.v 134 ≤ m.v 14 → False := by
  intro p1188 n278
  have p118 : m.v 113 ≤ m.v 14 := Classical.byContradiction (fun tmp => c277444 m tmp)
  exact neg_trans p1188 p118 n278

theorem c289563 (m : Model) : m.v 134 ≤ m.v 113 → ¬ m.v 134 ≤ m.v 23 → False := by
  intro p1188 n2143
  have p1911 : m.v 113 ≤ m.v 23 := Classical.byContradiction (fun tmp => c281193 m tmp)
  exact neg_trans p1188 p1911 n2143

theorem c289564 (m : Model) : m.v 134 ≤ m.v 113 → ¬ m.v 134 ≤ m.v 32 → False := by
  intro p1188 n2373
  have p116 : m.v 113 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277470 m tmp)
  exact neg_trans p1188 p116 n2373

theorem c289565 (m : Model) : m.v 134 ≤ m.v 113 → ¬ m.v 134 ≤ m.v 102 → False := by
  intro p1188 n6358
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p1188 p901 n6358

theorem c289567 (m : Model) : m.v 134 ≤ m.v 113 → ¬ m.v 134 ≤ m.v 104 → False := by
  intro p1188 n1041
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p1188 p899 n1041

theorem c289613 (m : Model) : m.v 134 ≤ m.v 284 → ¬ m.v 134 ≤ m.v 113 → False := by
  intro p5332 n1188
  have p1092 : m.v 284 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277497 m tmp)
  exact neg_trans p5332 p1092 n1188

theorem c289619 (m : Model) : m.v 134 ≤ m.v 284 → ¬ m.v 134 ≤ m.v 377 → False := by
  intro p5332 n1271
  have p1712 : m.v 284 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277505 m tmp)
  exact neg_trans p5332 p1712 n1271

theorem c289623 (m : Model) : m.v 134 ≤ m.v 287 → ¬ m.v 134 ≤ m.v 377 → False := by
  intro p5198 n1271
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p5198 p1710 n1271

theorem c289636 (m : Model) : m.v 134 ≤ m.v 296 → ¬ m.v 134 ≤ m.v 305 → False := by
  intro p1181 n5366
  have p1786 : m.v 296 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277537 m tmp)
  exact neg_trans p1181 p1786 n5366

theorem c289984 (m : Model) : m.v 11 ≤ m.v 195 → ¬ m.v 193 ≤ m.v 195 → False := by
  intro p2261 n1414
  have p2170 : m.v 193 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277935 m tmp)
  exact neg_trans p2170 p2261 n1414

theorem c289987 (m : Model) : m.v 11 ≤ m.v 204 → ¬ m.v 193 ≤ m.v 204 → False := by
  intro p2445 n1412
  have p2170 : m.v 193 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277935 m tmp)
  exact neg_trans p2170 p2445 n1412

theorem c290014 (m : Model) : m.v 12 ≤ m.v 195 → ¬ m.v 193 ≤ m.v 195 → False := by
  intro p2031 n1414
  have p1940 : m.v 193 ≤ m.v 12 := Classical.byContradiction (fun tmp => c278462 m tmp)
  exact neg_trans p1940 p2031 n1414

theorem c290044 (m : Model) : m.v 13 ≤ m.v 204 → ¬ m.v 193 ≤ m.v 204 → False := by
  intro p2033 n1412
  have p1894 : m.v 193 ≤ m.v 13 := Classical.byContradiction (fun tmp => c278982 m tmp)
  exact neg_trans p1894 p2033 n1412

theorem c290110 (m : Model) : m.v 22 ≤ m.v 204 → ¬ m.v 193 ≤ m.v 204 → False := by
  intro p432 n1412
  have p337 : m.v 193 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277457 m tmp)
  exact neg_trans p337 p432 n1412

theorem c290176 (m : Model) : m.v 102 ≤ m.v 105 → ¬ m.v 193 ≤ m.v 105 → False := by
  intro p918 n5239
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p883 p918 n5239

theorem c290211 (m : Model) : m.v 103 ≤ m.v 42 → ¬ m.v 193 ≤ m.v 42 → False := by
  intro p2065 n2985
  have p881 : m.v 193 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277485 m tmp)
  exact neg_trans p881 p2065 n2985

theorem c290314 (m : Model) : m.v 193 ≤ m.v 285 → ¬ m.v 193 ≤ m.v 286 → False := by
  intro p1408 n1422
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  exact neg_trans p1408 p1732 n1422

theorem c290315 (m : Model) : m.v 193 ≤ m.v 285 → ¬ m.v 193 ≤ m.v 287 → False := by
  intro p1408 n1436
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1408 p1746 n1436

theorem c290368 (m : Model) : m.v 11 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p4883 n2987
  have p2216 : m.v 194 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277940 m tmp)
  exact neg_trans p2216 p4883 n2987

theorem c290386 (m : Model) : m.v 11 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p2583 n1454
  have p2216 : m.v 194 ≤ m.v 11 := Classical.byContradiction (fun tmp => c277940 m tmp)
  exact neg_trans p2216 p2583 n1454

theorem c290428 (m : Model) : m.v 14 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p251 n2987
  have p1896 : m.v 194 ≤ m.v 14 := Classical.byContradiction (fun tmp => c279428 m tmp)
  exact neg_trans p1896 p251 n2987

theorem c290440 (m : Model) : m.v 14 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p2035 n1454
  have p1896 : m.v 194 ≤ m.v 14 := Classical.byContradiction (fun tmp => c279428 m tmp)
  exact neg_trans p1896 p2035 n1454

theorem c290458 (m : Model) : m.v 21 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p6263 n2987
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  exact neg_trans p354 p6263 n2987

theorem c290473 (m : Model) : m.v 21 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p3735 n1454
  have p354 : m.v 194 ≤ m.v 21 := Classical.byContradiction (fun tmp => c277452 m tmp)
  exact neg_trans p354 p3735 n1454

theorem c290524 (m : Model) : m.v 23 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p484 n2987
  have p352 : m.v 194 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277462 m tmp)
  exact neg_trans p352 p484 n2987

theorem c290534 (m : Model) : m.v 23 ≤ m.v 195 → ¬ m.v 194 ≤ m.v 195 → False := by
  intro p3750 n1456
  have p352 : m.v 194 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277462 m tmp)
  exact neg_trans p352 p3750 n1456

theorem c290577 (m : Model) : m.v 31 ≤ m.v 295 → ¬ m.v 194 ≤ m.v 295 → False := by
  intro p4059 n1464
  have p3107 : m.v 194 ≤ m.v 31 := Classical.byContradiction (fun tmp => c282020 m tmp)
  exact neg_trans p3107 p4059 n1464

theorem c290591 (m : Model) : m.v 32 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p640 n2987
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p350 p640 n2987

theorem c290594 (m : Model) : m.v 32 ≤ m.v 114 → ¬ m.v 194 ≤ m.v 114 → False := by
  intro p2600 n4917
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p350 p2600 n4917

theorem c290597 (m : Model) : m.v 32 ≤ m.v 132 → ¬ m.v 194 ≤ m.v 132 → False := by
  intro p2280 n4597
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p350 p2280 n4597

theorem c290601 (m : Model) : m.v 32 ≤ m.v 195 → ¬ m.v 194 ≤ m.v 195 → False := by
  intro p3290 n1456
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p350 p3290 n1456

theorem c290604 (m : Model) : m.v 32 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p2970 n1454
  have p350 : m.v 194 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277471 m tmp)
  exact neg_trans p350 p2970 n1454

theorem c290643 (m : Model) : m.v 102 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p5345 n1454
  have p897 : m.v 194 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277481 m tmp)
  exact neg_trans p897 p5345 n1454

theorem c290693 (m : Model) : m.v 104 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p2067 n2987
  have p895 : m.v 194 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277489 m tmp)
  exact neg_trans p895 p2067 n2987

theorem c290706 (m : Model) : m.v 104 ≤ m.v 195 → ¬ m.v 194 ≤ m.v 195 → False := by
  intro p5360 n1456
  have p895 : m.v 194 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277489 m tmp)
  exact neg_trans p895 p5360 n1456

theorem c290712 (m : Model) : m.v 104 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p1010 n1454
  have p895 : m.v 194 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277489 m tmp)
  exact neg_trans p895 p1010 n1454

theorem c290731 (m : Model) : m.v 112 ≤ m.v 105 → ¬ m.v 194 ≤ m.v 105 → False := by
  intro p6159 n5377
  have p4717 : m.v 194 ≤ m.v 112 := Classical.byContradiction (fun tmp => c287008 m tmp)
  exact neg_trans p4717 p6159 n5377

theorem c290734 (m : Model) : m.v 112 ≤ m.v 114 → ¬ m.v 194 ≤ m.v 114 → False := by
  intro p1116 n4917
  have p4717 : m.v 194 ≤ m.v 112 := Classical.byContradiction (fun tmp => c287008 m tmp)
  exact neg_trans p4717 p1116 n4917

theorem c290740 (m : Model) : m.v 112 ≤ m.v 195 → ¬ m.v 194 ≤ m.v 195 → False := by
  intro p4762 n1456
  have p4717 : m.v 194 ≤ m.v 112 := Classical.byContradiction (fun tmp => c287008 m tmp)
  exact neg_trans p4717 p4762 n1456

theorem c290743 (m : Model) : m.v 112 ≤ m.v 204 → ¬ m.v 194 ≤ m.v 204 → False := by
  intro p4578 n7018
  have p4717 : m.v 194 ≤ m.v 112 := Classical.byContradiction (fun tmp => c287008 m tmp)
  exact neg_trans p4717 p4578 n7018

theorem c290750 (m : Model) : m.v 112 ≤ m.v 295 → ¬ m.v 194 ≤ m.v 295 → False := by
  intro p5669 n1464
  have p4717 : m.v 194 ≤ m.v 112 := Classical.byContradiction (fun tmp => c287008 m tmp)
  exact neg_trans p4717 p5669 n1464

theorem c290762 (m : Model) : m.v 113 ≤ m.v 51 → ¬ m.v 194 ≤ m.v 51 → False := by
  intro p2297 n2987
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p893 p2297 n2987

theorem c290775 (m : Model) : m.v 113 ≤ m.v 195 → ¬ m.v 194 ≤ m.v 195 → False := by
  intro p4900 n1456
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p893 p4900 n1456

theorem c290778 (m : Model) : m.v 113 ≤ m.v 213 → ¬ m.v 194 ≤ m.v 213 → False := by
  intro p4580 n1454
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p893 p4580 n1454

theorem c290786 (m : Model) : m.v 113 ≤ m.v 296 → ¬ m.v 194 ≤ m.v 296 → False := by
  intro p1185 n1478
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p893 p1185 n1478

theorem c290794 (m : Model) : m.v 113 ≤ m.v 467 → ¬ m.v 194 ≤ m.v 467 → False := by
  intro p5533 n6453
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p893 p5533 n6453

theorem c290882 (m : Model) : m.v 195 ≤ m.v 103 → ¬ m.v 195 ≤ m.v 102 → False := by
  intro p5223 n911
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p5223 p889 n911

theorem c290895 (m : Model) : m.v 195 ≤ m.v 112 → ¬ m.v 195 ≤ m.v 102 → False := by
  intro p4763 n911
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p4763 p887 n911

theorem c290914 (m : Model) : m.v 195 ≤ m.v 193 → ¬ m.v 195 ≤ m.v 112 → False := by
  intro p1413 n4763
  have p879 : m.v 193 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277493 m tmp)
  exact neg_trans p1413 p879 n4763

theorem c290926 (m : Model) : m.v 195 ≤ m.v 194 → ¬ m.v 195 ≤ m.v 113 → False := by
  intro p1455 n4901
  have p893 : m.v 194 ≤ m.v 113 := Classical.byContradiction (fun tmp => c277496 m tmp)
  exact neg_trans p1455 p893 n4901

theorem c290953 (m : Model) : m.v 195 ≤ m.v 285 → ¬ m.v 195 ≤ m.v 286 → False := by
  intro p1406 n6696
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  exact neg_trans p1406 p1732 n6696

theorem c290954 (m : Model) : m.v 195 ≤ m.v 285 → ¬ m.v 195 ≤ m.v 287 → False := by
  intro p1406 n6742
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1406 p1746 n6742

theorem c291181 (m : Model) : m.v 197 ≤ m.v 103 → ¬ m.v 197 ≤ m.v 102 → False := by
  intro p5315 n939
  have p889 : m.v 103 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277476 m tmp)
  exact neg_trans p5315 p889 n939

theorem c291194 (m : Model) : m.v 197 ≤ m.v 112 → ¬ m.v 197 ≤ m.v 102 → False := by
  intro p4855 n939
  have p887 : m.v 112 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277478 m tmp)
  exact neg_trans p4855 p887 n939

theorem c291467 (m : Model) : m.v 23 ≤ m.v 51 → ¬ m.v 203 ≤ m.v 51 → False := by
  intro p484 n3171
  have p413 : m.v 203 ≤ m.v 23 := Classical.byContradiction (fun tmp => c277463 m tmp)
  exact neg_trans p413 p484 n3171

theorem c291562 (m : Model) : m.v 41 ≤ m.v 42 → ¬ m.v 203 ≤ m.v 42 → False := by
  intro p737 n3309
  have p411 : m.v 203 ≤ m.v 41 := Classical.byContradiction (fun tmp => c277474 m tmp)
  exact neg_trans p411 p737 n3309

theorem c291770 (m : Model) : m.v 122 ≤ m.v 123 → ¬ m.v 203 ≤ m.v 123 → False := by
  intro p1251 n4919
  have p949 : m.v 203 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277498 m tmp)
  exact neg_trans p949 p1251 n4919

theorem c291773 (m : Model) : m.v 122 ≤ m.v 132 → ¬ m.v 203 ≤ m.v 132 → False := by
  intro p1249 n4781
  have p949 : m.v 203 ≤ m.v 122 := Classical.byContradiction (fun tmp => c277498 m tmp)
  exact neg_trans p949 p1249 n4781

theorem c291875 (m : Model) : m.v 204 ≤ m.v 103 → ¬ m.v 204 ≤ m.v 13 → False := by
  intro p967 n2034
  have p24 : m.v 103 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277437 m tmp)
  exact neg_trans p967 p24 n2034

theorem c291892 (m : Model) : m.v 204 ≤ m.v 112 → ¬ m.v 204 ≤ m.v 103 → False := by
  intro p4579 n967
  have p885 : m.v 112 ≤ m.v 103 := Classical.byContradiction (fun tmp => c277483 m tmp)
  exact neg_trans p4579 p885 n967

theorem c291910 (m : Model) : m.v 204 ≤ m.v 193 → ¬ m.v 204 ≤ m.v 112 → False := by
  intro p1411 n4579
  have p879 : m.v 193 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277493 m tmp)
  exact neg_trans p1411 p879 n4579

theorem c291948 (m : Model) : m.v 204 ≤ m.v 285 → ¬ m.v 204 ≤ m.v 287 → False := by
  intro p1404 n6466
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1404 p1746 n6466

theorem c293343 (m : Model) : m.v 112 ≤ m.v 114 → ¬ m.v 284 ≤ m.v 114 → False := by
  intro p1116 n5655
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p1094 p1116 n5655

theorem c293459 (m : Model) : ¬ m.v 284 ≤ m.v 304 → False := by
  intro n7465
  have p1704 : m.v 284 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277500 m tmp)
  have p1728 : m.v 286 ≤ m.v 304 := Classical.byContradiction (fun tmp => c277514 m tmp)
  exact neg_trans p1704 p1728 n7465

theorem c293460 (m : Model) : m.v 377 = m.v 557 → False := by
  intro p7472
  have p7465 : m.v 284 ≤ m.v 304 := Classical.byContradiction (fun tmp => c293459 m tmp)
  exact c21139 m p7472 p7465

theorem c293462 (m : Model) : ¬ m.v 284 ≤ m.v 314 → False := by
  intro n7557
  have p1704 : m.v 284 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277500 m tmp)
  have p1758 : m.v 286 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277515 m tmp)
  exact neg_trans p1704 p1758 n7557

theorem c293463 (m : Model) : m.v 375 = m.v 557 → False := by
  intro p7564
  have p7557 : m.v 284 ≤ m.v 314 := Classical.byContradiction (fun tmp => c293462 m tmp)
  exact c21419 m p7564 p7557

theorem c293465 (m : Model) : ¬ m.v 284 ≤ m.v 385 → False := by
  intro n7281
  have p1704 : m.v 284 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277500 m tmp)
  have p1724 : m.v 286 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277517 m tmp)
  exact neg_trans p1704 p1724 n7281

theorem c293466 (m : Model) : m.v 296 = m.v 557 → False := by
  intro p7288
  have p7281 : m.v 284 ≤ m.v 385 := Classical.byContradiction (fun tmp => c293465 m tmp)
  exact c20579 m p7288 p7281

theorem c293468 (m : Model) : ¬ m.v 284 ≤ m.v 395 → False := by
  intro n7373
  have p1704 : m.v 284 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277500 m tmp)
  have p1754 : m.v 286 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277518 m tmp)
  exact neg_trans p1704 p1754 n7373

theorem c293469 (m : Model) : m.v 294 = m.v 557 → False := by
  intro p7380
  have p7373 : m.v 284 ≤ m.v 395 := Classical.byContradiction (fun tmp => c293468 m tmp)
  exact c20859 m p7380 p7373

theorem c293497 (m : Model) : ¬ m.v 284 ≤ m.v 305 → False := by
  intro n7511
  have p1718 : m.v 284 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277501 m tmp)
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1718 p1742 n7511

theorem c293498 (m : Model) : m.v 376 = m.v 557 → False := by
  intro p7518
  have p7511 : m.v 284 ≤ m.v 305 := Classical.byContradiction (fun tmp => c293497 m tmp)
  exact c21279 m p7518 p7511

theorem c293500 (m : Model) : ¬ m.v 284 ≤ m.v 386 → False := by
  intro n7327
  have p1718 : m.v 284 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277501 m tmp)
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1718 p1738 n7327

theorem c293501 (m : Model) : m.v 295 = m.v 557 → False := by
  intro p7334
  have p7327 : m.v 284 ≤ m.v 386 := Classical.byContradiction (fun tmp => c293500 m tmp)
  exact c20719 m p7334 p7327

theorem c293532 (m : Model) : ¬ m.v 284 ≤ m.v 466 → False := by
  intro n7143
  have p1702 : m.v 284 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277502 m tmp)
  have p1767 : m.v 295 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277535 m tmp)
  exact neg_trans p1702 p1767 n7143

theorem c293533 (m : Model) : m.v 287 = m.v 557 → False := by
  intro p7150
  have p7143 : m.v 284 ≤ m.v 466 := Classical.byContradiction (fun tmp => c293532 m tmp)
  exact c20159 m p7150 p7143

theorem c293535 (m : Model) : ¬ m.v 284 ≤ m.v 476 → False := by
  intro n7235
  have p1702 : m.v 284 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277502 m tmp)
  have p1799 : m.v 295 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277536 m tmp)
  exact neg_trans p1702 p1799 n7235

theorem c293536 (m : Model) : m.v 285 = m.v 557 → False := by
  intro p7242
  have p7235 : m.v 284 ≤ m.v 476 := Classical.byContradiction (fun tmp => c293535 m tmp)
  exact c20439 m p7242 p7235

theorem c293563 (m : Model) : ¬ m.v 284 ≤ m.v 467 → False := by
  intro n7189
  have p1716 : m.v 284 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277503 m tmp)
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p1716 p1782 n7189

theorem c293564 (m : Model) : m.v 286 = m.v 557 → False := by
  intro p7196
  have p7189 : m.v 284 ≤ m.v 467 := Classical.byContradiction (fun tmp => c293563 m tmp)
  exact c20299 m p7196 p7189

theorem c293842 (m : Model) : m.v 285 ≤ m.v 31 → ¬ m.v 285 ≤ m.v 13 → False := by
  intro p589 n2264
  have p106 : m.v 31 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277435 m tmp)
  exact neg_trans p589 p106 n2264

theorem c293844 (m : Model) : m.v 285 ≤ m.v 31 → ¬ m.v 285 ≤ m.v 22 → False := by
  intro p589 n2954
  have p341 : m.v 31 ≤ m.v 22 := Classical.byContradiction (fun tmp => c277454 m tmp)
  exact neg_trans p589 p341 n2954

theorem c293849 (m : Model) : m.v 285 ≤ m.v 32 → ¬ m.v 285 ≤ m.v 31 → False := by
  intro p4029 n589
  have p580 : m.v 32 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277464 m tmp)
  exact neg_trans p4029 p580 n589

theorem c293854 (m : Model) : m.v 285 ≤ m.v 41 → ¬ m.v 285 ≤ m.v 31 → False := by
  intro p3753 n589
  have p578 : m.v 41 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277465 m tmp)
  exact neg_trans p3753 p578 n589

theorem c293877 (m : Model) : m.v 285 ≤ m.v 113 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5639 n1109
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p5639 p1100 n1109

theorem c293886 (m : Model) : m.v 285 ≤ m.v 122 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5363 n1109
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p5363 p1098 n1109

theorem c293893 (m : Model) : m.v 285 ≤ m.v 193 → ¬ m.v 285 ≤ m.v 102 → False := by
  intro p1407 n4748
  have p883 : m.v 193 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277480 m tmp)
  exact neg_trans p1407 p883 n4748

theorem c293925 (m : Model) : m.v 285 ≤ m.v 284 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p1689 n1109
  have p1094 : m.v 284 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277494 m tmp)
  exact neg_trans p1689 p1094 n1109

theorem c293973 (m : Model) : ¬ m.v 285 ≤ m.v 295 → False := by
  intro n7480
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  exact neg_trans p1732 p1700 n7480

theorem c293974 (m : Model) : m.v 386 = m.v 476 → False := by
  intro p7487
  have p7480 : m.v 285 ≤ m.v 295 := Classical.byContradiction (fun tmp => c293973 m tmp)
  exact c21179 m p7487 p7480

theorem c293976 (m : Model) : ¬ m.v 285 ≤ m.v 314 → False := by
  intro n7603
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  have p1758 : m.v 286 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277515 m tmp)
  exact neg_trans p1732 p1758 n7603

theorem c293977 (m : Model) : m.v 375 = m.v 476 → False := by
  intro p7610
  have p7603 : m.v 285 ≤ m.v 314 := Classical.byContradiction (fun tmp => c293976 m tmp)
  exact c21559 m p7610 p7603

theorem c293979 (m : Model) : ¬ m.v 285 ≤ m.v 376 → False := by
  intro n7296
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p1732 p1696 n7296

theorem c293980 (m : Model) : m.v 305 = m.v 476 → False := by
  intro p7303
  have p7296 : m.v 285 ≤ m.v 376 := Classical.byContradiction (fun tmp => c293979 m tmp)
  exact c20619 m p7303 p7296

theorem c293982 (m : Model) : ¬ m.v 285 ≤ m.v 395 → False := by
  intro n7419
  have p1732 : m.v 285 ≤ m.v 286 := Classical.byContradiction (fun tmp => c277506 m tmp)
  have p1754 : m.v 286 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277518 m tmp)
  exact neg_trans p1732 p1754 n7419

theorem c293983 (m : Model) : m.v 294 = m.v 476 → False := by
  intro p7426
  have p7419 : m.v 285 ≤ m.v 395 := Classical.byContradiction (fun tmp => c293982 m tmp)
  exact c20999 m p7426 p7419

theorem c294000 (m : Model) : m.v 287 ≤ m.v 102 → ¬ m.v 285 ≤ m.v 102 → False := by
  intro p4840 n4748
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1746 p4840 n4748

theorem c294004 (m : Model) : m.v 287 ≤ m.v 114 → ¬ m.v 285 ≤ m.v 114 → False := by
  intro p5823 n1107
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1746 p5823 n1107

theorem c294007 (m : Model) : m.v 287 ≤ m.v 122 → ¬ m.v 285 ≤ m.v 122 → False := by
  intro p5455 n5363
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1746 p5455 n5363

theorem c294008 (m : Model) : m.v 287 ≤ m.v 123 → ¬ m.v 285 ≤ m.v 123 → False := by
  intro p5547 n1105
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  exact neg_trans p1746 p5547 n1105

theorem c294023 (m : Model) : ¬ m.v 285 ≤ m.v 296 → False := by
  intro n7526
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p1746 p1714 n7526

theorem c294024 (m : Model) : m.v 385 = m.v 476 → False := by
  intro p7533
  have p7526 : m.v 285 ≤ m.v 296 := Classical.byContradiction (fun tmp => c294023 m tmp)
  exact c21319 m p7533 p7526

theorem c294026 (m : Model) : ¬ m.v 285 ≤ m.v 377 → False := by
  intro n7342
  have p1746 : m.v 285 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277507 m tmp)
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p1746 p1710 n7342

theorem c294027 (m : Model) : m.v 304 = m.v 476 → False := by
  intro p7349
  have p7342 : m.v 285 ≤ m.v 377 := Classical.byContradiction (fun tmp => c294026 m tmp)
  exact c20759 m p7349 p7342

theorem c294034 (m : Model) : m.v 295 ≤ m.v 31 → ¬ m.v 285 ≤ m.v 31 → False := by
  intro p4060 n589
  have p7480 : m.v 285 ≤ m.v 295 := Classical.byContradiction (fun tmp => c293973 m tmp)
  exact neg_trans p7480 p4060 n589

theorem c294039 (m : Model) : m.v 295 ≤ m.v 41 → ¬ m.v 285 ≤ m.v 41 → False := by
  intro p3661 n3753
  have p7480 : m.v 285 ≤ m.v 295 := Classical.byContradiction (fun tmp => c293973 m tmp)
  exact neg_trans p7480 p3661 n3753

theorem c294044 (m : Model) : m.v 295 ≤ m.v 112 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5670 n1109
  have p7480 : m.v 285 ≤ m.v 295 := Classical.byContradiction (fun tmp => c293973 m tmp)
  exact neg_trans p7480 p5670 n1109

theorem c294049 (m : Model) : m.v 295 ≤ m.v 122 → ¬ m.v 285 ≤ m.v 122 → False := by
  intro p5271 n5363
  have p7480 : m.v 285 ≤ m.v 295 := Classical.byContradiction (fun tmp => c293973 m tmp)
  exact neg_trans p7480 p5271 n5363

theorem c294063 (m : Model) : ¬ m.v 285 ≤ m.v 466 → False := by
  intro n7051
  have p7480 : m.v 285 ≤ m.v 295 := Classical.byContradiction (fun tmp => c293973 m tmp)
  have p1767 : m.v 295 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277535 m tmp)
  exact neg_trans p7480 p1767 n7051

theorem c294064 (m : Model) : m.v 287 = m.v 476 → False := by
  intro p7058
  have p7051 : m.v 285 ≤ m.v 466 := Classical.byContradiction (fun tmp => c294063 m tmp)
  exact c19879 m p7058 p7051

theorem c294079 (m : Model) : m.v 296 ≤ m.v 112 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5716 n1109
  have p7526 : m.v 285 ≤ m.v 296 := Classical.byContradiction (fun tmp => c294023 m tmp)
  exact neg_trans p7526 p5716 n1109

theorem c294084 (m : Model) : m.v 296 ≤ m.v 122 → ¬ m.v 285 ≤ m.v 122 → False := by
  intro p5317 n5363
  have p7526 : m.v 285 ≤ m.v 296 := Classical.byContradiction (fun tmp => c294023 m tmp)
  exact neg_trans p7526 p5317 n5363

theorem c294098 (m : Model) : ¬ m.v 285 ≤ m.v 467 → False := by
  intro n7097
  have p7526 : m.v 285 ≤ m.v 296 := Classical.byContradiction (fun tmp => c294023 m tmp)
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p7526 p1782 n7097

theorem c294099 (m : Model) : m.v 286 = m.v 476 → False := by
  intro p7104
  have p7097 : m.v 285 ≤ m.v 467 := Classical.byContradiction (fun tmp => c294098 m tmp)
  exact c20019 m p7104 p7097

theorem c294212 (m : Model) : m.v 376 ≤ m.v 31 → ¬ m.v 285 ≤ m.v 31 → False := by
  intro p3784 n589
  have p7296 : m.v 285 ≤ m.v 376 := Classical.byContradiction (fun tmp => c293979 m tmp)
  exact neg_trans p7296 p3784 n589

theorem c294222 (m : Model) : m.v 376 ≤ m.v 112 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5394 n1109
  have p7296 : m.v 285 ≤ m.v 376 := Classical.byContradiction (fun tmp => c293979 m tmp)
  exact neg_trans p7296 p5394 n1109

theorem c294223 (m : Model) : m.v 376 ≤ m.v 113 → ¬ m.v 285 ≤ m.v 113 → False := by
  intro p5256 n5639
  have p7296 : m.v 285 ≤ m.v 376 := Classical.byContradiction (fun tmp => c293979 m tmp)
  exact neg_trans p7296 p5256 n5639

theorem c294253 (m : Model) : m.v 377 ≤ m.v 112 → ¬ m.v 285 ≤ m.v 112 → False := by
  intro p5440 n1109
  have p7342 : m.v 285 ≤ m.v 377 := Classical.byContradiction (fun tmp => c294026 m tmp)
  exact neg_trans p7342 p5440 n1109

theorem c294254 (m : Model) : m.v 377 ≤ m.v 113 → ¬ m.v 285 ≤ m.v 113 → False := by
  intro p5302 n5639
  have p7342 : m.v 285 ≤ m.v 377 := Classical.byContradiction (fun tmp => c294026 m tmp)
  exact neg_trans p7342 p5302 n5639

theorem c294256 (m : Model) : m.v 377 ≤ m.v 122 → ¬ m.v 285 ≤ m.v 122 → False := by
  intro p1274 n5363
  have p7342 : m.v 285 ≤ m.v 377 := Classical.byContradiction (fun tmp => c294026 m tmp)
  exact neg_trans p7342 p1274 n5363

theorem c294504 (m : Model) : m.v 286 ≤ m.v 41 → ¬ m.v 286 ≤ m.v 31 → False := by
  intro p3799 n604
  have p578 : m.v 41 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277465 m tmp)
  exact neg_trans p3799 p578 n604

theorem c294525 (m : Model) : m.v 286 ≤ m.v 112 → ¬ m.v 286 ≤ m.v 13 → False := by
  intro p1124 n2310
  have p102 : m.v 112 ≤ m.v 13 := Classical.byContradiction (fun tmp => c277438 m tmp)
  exact neg_trans p1124 p102 n2310

theorem c294535 (m : Model) : m.v 286 ≤ m.v 113 → ¬ m.v 286 ≤ m.v 31 → False := by
  intro p5685 n604
  have p2417 : m.v 113 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281976 m tmp)
  exact neg_trans p5685 p2417 n604

theorem c294539 (m : Model) : m.v 286 ≤ m.v 113 → ¬ m.v 286 ≤ m.v 112 → False := by
  intro p5685 n1124
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p5685 p1100 n1124

theorem c294550 (m : Model) : m.v 286 ≤ m.v 122 → ¬ m.v 286 ≤ m.v 31 → False := by
  intro p5409 n604
  have p2233 : m.v 122 ≤ m.v 31 := Classical.byContradiction (fun tmp => c281997 m tmp)
  exact neg_trans p5409 p2233 n604

theorem c294555 (m : Model) : m.v 286 ≤ m.v 122 → ¬ m.v 286 ≤ m.v 112 → False := by
  intro p5409 n1124
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p5409 p1098 n1124

theorem c294651 (m : Model) : ¬ m.v 286 ≤ m.v 296 → False := by
  intro n7572
  have p1760 : m.v 286 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277512 m tmp)
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p1760 p1714 n7572

theorem c294652 (m : Model) : m.v 385 = m.v 467 → False := by
  intro p7579
  have p7572 : m.v 286 ≤ m.v 296 := Classical.byContradiction (fun tmp => c294651 m tmp)
  exact c21459 m p7579 p7572

theorem c294653 (m : Model) : ¬ m.v 286 ≤ m.v 305 → False := by
  intro n7618
  have p1760 : m.v 286 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277512 m tmp)
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1760 p1742 n7618

theorem c294654 (m : Model) : m.v 376 = m.v 467 → False := by
  intro p7625
  have p7618 : m.v 286 ≤ m.v 305 := Classical.byContradiction (fun tmp => c294653 m tmp)
  exact c21599 m p7625 p7618

theorem c294656 (m : Model) : ¬ m.v 286 ≤ m.v 377 → False := by
  intro n7388
  have p1760 : m.v 286 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277512 m tmp)
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p1760 p1710 n7388

theorem c294657 (m : Model) : m.v 304 = m.v 467 → False := by
  intro p7395
  have p7388 : m.v 286 ≤ m.v 377 := Classical.byContradiction (fun tmp => c294656 m tmp)
  exact c20899 m p7395 p7388

theorem c294658 (m : Model) : ¬ m.v 286 ≤ m.v 386 → False := by
  intro n7434
  have p1760 : m.v 286 ≤ m.v 287 := Classical.byContradiction (fun tmp => c277512 m tmp)
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1760 p1738 n7434

theorem c294659 (m : Model) : m.v 295 = m.v 467 → False := by
  intro p7441
  have p7434 : m.v 286 ≤ m.v 386 := Classical.byContradiction (fun tmp => c294658 m tmp)
  exact c21039 m p7441 p7434

theorem c294675 (m : Model) : m.v 295 ≤ m.v 43 → ¬ m.v 286 ≤ m.v 43 → False := by
  intro p3571 n600
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  exact neg_trans p1700 p3571 n600

theorem c294687 (m : Model) : m.v 295 ≤ m.v 124 → ¬ m.v 286 ≤ m.v 124 → False := by
  intro p5181 n1120
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  exact neg_trans p1700 p5181 n1120

theorem c294697 (m : Model) : m.v 295 ≤ m.v 205 → ¬ m.v 286 ≤ m.v 205 → False := by
  intro p6101 n1417
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  exact neg_trans p1700 p6101 n1417

theorem c294701 (m : Model) : m.v 295 ≤ m.v 285 → False := by
  intro p7481
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_trans p1700 p7481 n1731

theorem c294704 (m : Model) : ¬ m.v 286 ≤ m.v 466 → False := by
  intro n7005
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  have p1767 : m.v 295 ≤ m.v 466 := Classical.byContradiction (fun tmp => c277535 m tmp)
  exact neg_trans p1700 p1767 n7005

theorem c294705 (m : Model) : m.v 287 = m.v 467 → False := by
  intro p7012
  have p7005 : m.v 286 ≤ m.v 466 := Classical.byContradiction (fun tmp => c294704 m tmp)
  exact c19739 m p7012 p7005

theorem c294706 (m : Model) : ¬ m.v 286 ≤ m.v 476 → False := by
  intro n7099
  have p1700 : m.v 286 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277513 m tmp)
  have p1799 : m.v 295 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277536 m tmp)
  exact neg_trans p1700 p1799 n7099

theorem c294738 (m : Model) : m.v 296 ≤ m.v 285 → False := by
  intro p7527
  have p7572 : m.v 286 ≤ m.v 296 := Classical.byContradiction (fun tmp => c294651 m tmp)
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_trans p7572 p7527 n1731

theorem c294739 (m : Model) : m.v 285 = m.v 296 → False := by
  intro p7532
  have n7527 : ¬ m.v 296 ≤ m.v 285 := (fun tmp => c294738 m tmp)
  exact neg_eq_right p7532 n7527

theorem c294812 (m : Model) : m.v 305 ≤ m.v 284 → False := by
  intro p7512
  have p7618 : m.v 286 ≤ m.v 305 := Classical.byContradiction (fun tmp => c294653 m tmp)
  have n1703 : ¬ m.v 286 ≤ m.v 284 := (fun tmp => c277096 m tmp)
  exact neg_trans p7618 p7512 n1703

theorem c294813 (m : Model) : m.v 284 = m.v 305 → False := by
  intro p7517
  have n7512 : ¬ m.v 305 ≤ m.v 284 := (fun tmp => c294812 m tmp)
  exact neg_eq_right p7517 n7512

theorem c294851 (m : Model) : m.v 314 ≤ m.v 284 → False := by
  intro p7558
  have p1758 : m.v 286 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277515 m tmp)
  have n1703 : ¬ m.v 286 ≤ m.v 284 := (fun tmp => c277096 m tmp)
  exact neg_trans p1758 p7558 n1703

theorem c294852 (m : Model) : m.v 284 = m.v 314 → False := by
  intro p7563
  have n7558 : ¬ m.v 314 ≤ m.v 284 := (fun tmp => c294851 m tmp)
  exact neg_eq_right p7563 n7558

theorem c294853 (m : Model) : m.v 314 ≤ m.v 285 → False := by
  intro p7604
  have p1758 : m.v 286 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277515 m tmp)
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_trans p1758 p7604 n1731

theorem c294854 (m : Model) : m.v 285 = m.v 314 → False := by
  intro p7609
  have n7604 : ¬ m.v 314 ≤ m.v 285 := (fun tmp => c294853 m tmp)
  exact neg_eq_right p7609 n7604

theorem c294864 (m : Model) : m.v 376 ≤ m.v 34 → ¬ m.v 286 ≤ m.v 34 → False := by
  intro p3556 n602
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p1696 p3556 n602

theorem c294876 (m : Model) : m.v 376 ≤ m.v 115 → ¬ m.v 286 ≤ m.v 115 → False := by
  intro p5166 n1122
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p1696 p5166 n1122

theorem c294886 (m : Model) : m.v 376 ≤ m.v 196 → ¬ m.v 286 ≤ m.v 196 → False := by
  intro p6086 n1419
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  exact neg_trans p1696 p6086 n1419

theorem c294894 (m : Model) : m.v 376 ≤ m.v 285 → False := by
  intro p7297
  have p1696 : m.v 286 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277516 m tmp)
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_trans p1696 p7297 n1731

theorem c294927 (m : Model) : m.v 377 ≤ m.v 285 → False := by
  intro p7343
  have p7388 : m.v 286 ≤ m.v 377 := Classical.byContradiction (fun tmp => c294656 m tmp)
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_trans p7388 p7343 n1731

theorem c294928 (m : Model) : m.v 285 = m.v 377 → False := by
  intro p7348
  have n7343 : ¬ m.v 377 ≤ m.v 285 := (fun tmp => c294927 m tmp)
  exact neg_eq_right p7348 n7343

theorem c294999 (m : Model) : m.v 386 ≤ m.v 284 → False := by
  intro p7328
  have p7434 : m.v 286 ≤ m.v 386 := Classical.byContradiction (fun tmp => c294658 m tmp)
  have n1703 : ¬ m.v 286 ≤ m.v 284 := (fun tmp => c277096 m tmp)
  exact neg_trans p7434 p7328 n1703

theorem c295000 (m : Model) : m.v 284 = m.v 386 → False := by
  intro p7333
  have n7328 : ¬ m.v 386 ≤ m.v 284 := (fun tmp => c294999 m tmp)
  exact neg_eq_right p7333 n7328

theorem c295038 (m : Model) : m.v 395 ≤ m.v 284 → False := by
  intro p7374
  have p1754 : m.v 286 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277518 m tmp)
  have n1703 : ¬ m.v 286 ≤ m.v 284 := (fun tmp => c277096 m tmp)
  exact neg_trans p1754 p7374 n1703

theorem c295039 (m : Model) : m.v 284 = m.v 395 → False := by
  intro p7379
  have n7374 : ¬ m.v 395 ≤ m.v 284 := (fun tmp => c295038 m tmp)
  exact neg_eq_right p7379 n7374

theorem c295040 (m : Model) : m.v 395 ≤ m.v 285 → False := by
  intro p7420
  have p1754 : m.v 286 ≤ m.v 395 := Classical.byContradiction (fun tmp => c277518 m tmp)
  have n1731 : ¬ m.v 286 ≤ m.v 285 := (fun tmp => c277106 m tmp)
  exact neg_trans p1754 p7420 n1731

theorem c295041 (m : Model) : m.v 285 = m.v 395 → False := by
  intro p7425
  have n7420 : ¬ m.v 395 ≤ m.v 285 := (fun tmp => c295040 m tmp)
  exact neg_eq_right p7425 n7420

theorem c295107 (m : Model) : m.v 476 ≤ m.v 284 → False := by
  intro p7236
  have p7099 : m.v 286 ≤ m.v 476 := Classical.byContradiction (fun tmp => c294706 m tmp)
  have n1703 : ¬ m.v 286 ≤ m.v 284 := (fun tmp => c277096 m tmp)
  exact neg_trans p7099 p7236 n1703

theorem c295108 (m : Model) : m.v 284 = m.v 476 → False := by
  intro p7241
  have n7236 : ¬ m.v 476 ≤ m.v 284 := (fun tmp => c295107 m tmp)
  exact neg_eq_right p7241 n7236

theorem c295217 (m : Model) : m.v 287 ≤ m.v 112 → m.v 112 ≤ m.v 285 → False := by
  intro p1139 p1110
  have n1745 : ¬ m.v 287 ≤ m.v 285 := (fun tmp => c277133 m tmp)
  exact neg_trans p1139 p1110 n1745

theorem c295226 (m : Model) : m.v 287 ≤ m.v 113 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro p5731 n1139
  have p1100 : m.v 113 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277491 m tmp)
  exact neg_trans p5731 p1100 n1139

theorem c295246 (m : Model) : m.v 287 ≤ m.v 122 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro p5455 n1139
  have p1098 : m.v 122 ≤ m.v 112 := Classical.byContradiction (fun tmp => c277492 m tmp)
  exact neg_trans p5455 p1098 n1139

theorem c295327 (m : Model) : m.v 287 ≤ m.v 295 → ¬ m.v 287 ≤ m.v 376 → False := by
  intro p7588 n7404
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p7588 p1694 n7404

theorem c295345 (m : Model) : m.v 296 ≤ m.v 112 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro p5716 n1139
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p1714 p5716 n1139

theorem c295351 (m : Model) : m.v 296 ≤ m.v 125 → ¬ m.v 287 ≤ m.v 125 → False := by
  intro p5183 n1135
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p1714 p5183 n1135

theorem c295355 (m : Model) : m.v 296 ≤ m.v 193 → ¬ m.v 287 ≤ m.v 193 → False := by
  intro p6636 n1435
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p1714 p6636 n1435

theorem c295361 (m : Model) : m.v 296 ≤ m.v 206 → ¬ m.v 287 ≤ m.v 206 → False := by
  intro p6103 n1431
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  exact neg_trans p1714 p6103 n1431

theorem c295365 (m : Model) : m.v 296 ≤ m.v 286 → False := by
  intro p7573
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  have n1759 : ¬ m.v 287 ≤ m.v 286 := (fun tmp => c277159 m tmp)
  exact neg_trans p1714 p7573 n1759

theorem c295366 (m : Model) : m.v 286 = m.v 296 → False := by
  intro p7578
  have n7573 : ¬ m.v 296 ≤ m.v 286 := (fun tmp => c295365 m tmp)
  exact neg_eq_right p7578 n7573

theorem c295370 (m : Model) : ¬ m.v 287 ≤ m.v 467 → False := by
  intro n7007
  have p1714 : m.v 287 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277519 m tmp)
  have p1782 : m.v 296 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277540 m tmp)
  exact neg_trans p1714 p1782 n7007

theorem c295391 (m : Model) : m.v 305 ≤ m.v 112 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro p5808 n1139
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1742 p5808 n1139

theorem c295397 (m : Model) : m.v 305 ≤ m.v 125 → ¬ m.v 287 ≤ m.v 125 → False := by
  intro p5229 n1135
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1742 p5229 n1135

theorem c295401 (m : Model) : m.v 305 ≤ m.v 193 → ¬ m.v 287 ≤ m.v 193 → False := by
  intro p6728 n1435
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1742 p6728 n1435

theorem c295407 (m : Model) : m.v 305 ≤ m.v 206 → ¬ m.v 287 ≤ m.v 206 → False := by
  intro p6149 n1431
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  exact neg_trans p1742 p6149 n1431

theorem c295411 (m : Model) : m.v 305 ≤ m.v 286 → False := by
  intro p7619
  have p1742 : m.v 287 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277520 m tmp)
  have n1759 : ¬ m.v 287 ≤ m.v 286 := (fun tmp => c277159 m tmp)
  exact neg_trans p1742 p7619 n1759

theorem c295412 (m : Model) : m.v 286 = m.v 305 → False := by
  intro p7624
  have n7619 : ¬ m.v 305 ≤ m.v 286 := (fun tmp => c295411 m tmp)
  exact neg_eq_right p7624 n7619

theorem c295478 (m : Model) : m.v 377 ≤ m.v 112 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro p5440 n1139
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p1710 p5440 n1139

theorem c295480 (m : Model) : m.v 377 ≤ m.v 116 → ¬ m.v 287 ≤ m.v 116 → False := by
  intro p5168 n1137
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p1710 p5168 n1137

theorem c295488 (m : Model) : m.v 377 ≤ m.v 193 → ¬ m.v 287 ≤ m.v 193 → False := by
  intro p6360 n1435
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p1710 p6360 n1435

theorem c295490 (m : Model) : m.v 377 ≤ m.v 197 → ¬ m.v 287 ≤ m.v 197 → False := by
  intro p6088 n1433
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  exact neg_trans p1710 p6088 n1433

theorem c295498 (m : Model) : m.v 377 ≤ m.v 286 → False := by
  intro p7389
  have p1710 : m.v 287 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277522 m tmp)
  have n1759 : ¬ m.v 287 ≤ m.v 286 := (fun tmp => c277159 m tmp)
  exact neg_trans p1710 p7389 n1759

theorem c295499 (m : Model) : m.v 286 = m.v 377 → False := by
  intro p7394
  have n7389 : ¬ m.v 377 ≤ m.v 286 := (fun tmp => c295498 m tmp)
  exact neg_eq_right p7394 n7389

theorem c295519 (m : Model) : m.v 386 ≤ m.v 112 → ¬ m.v 287 ≤ m.v 112 → False := by
  intro p5532 n1139
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1738 p5532 n1139

theorem c295521 (m : Model) : m.v 386 ≤ m.v 116 → ¬ m.v 287 ≤ m.v 116 → False := by
  intro p5214 n1137
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1738 p5214 n1137

theorem c295529 (m : Model) : m.v 386 ≤ m.v 193 → ¬ m.v 287 ≤ m.v 193 → False := by
  intro p6452 n1435
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1738 p6452 n1435

theorem c295531 (m : Model) : m.v 386 ≤ m.v 197 → ¬ m.v 287 ≤ m.v 197 → False := by
  intro p6134 n1433
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  exact neg_trans p1738 p6134 n1433

theorem c295539 (m : Model) : m.v 386 ≤ m.v 286 → False := by
  intro p7435
  have p1738 : m.v 287 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277523 m tmp)
  have n1759 : ¬ m.v 287 ≤ m.v 286 := (fun tmp => c277159 m tmp)
  exact neg_trans p1738 p7435 n1759

theorem c295540 (m : Model) : m.v 286 = m.v 386 → False := by
  intro p7440
  have n7435 : ¬ m.v 386 ≤ m.v 286 := (fun tmp => c295539 m tmp)
  exact neg_eq_right p7440 n7435

theorem c295613 (m : Model) : m.v 467 ≤ m.v 284 → False := by
  intro p7190
  have p7007 : m.v 287 ≤ m.v 467 := Classical.byContradiction (fun tmp => c295370 m tmp)
  have n1717 : ¬ m.v 287 ≤ m.v 284 := (fun tmp => c277114 m tmp)
  exact neg_trans p7007 p7190 n1717

theorem c295614 (m : Model) : m.v 284 = m.v 467 → False := by
  intro p7195
  have n7190 : ¬ m.v 467 ≤ m.v 284 := (fun tmp => c295613 m tmp)
  exact neg_eq_right p7195 n7190

theorem c295615 (m : Model) : m.v 467 ≤ m.v 285 → False := by
  intro p7098
  have p7007 : m.v 287 ≤ m.v 467 := Classical.byContradiction (fun tmp => c295370 m tmp)
  have n1745 : ¬ m.v 287 ≤ m.v 285 := (fun tmp => c277133 m tmp)
  exact neg_trans p7007 p7098 n1745

theorem c295616 (m : Model) : m.v 285 = m.v 467 → False := by
  intro p7103
  have n7098 : ¬ m.v 467 ≤ m.v 285 := (fun tmp => c295615 m tmp)
  exact neg_eq_right p7103 n7098

theorem c295702 (m : Model) : m.v 294 ≤ m.v 32 → ¬ m.v 294 ≤ m.v 31 → False := by
  intro p635 n4014
  have p580 : m.v 32 ≤ m.v 31 := Classical.byContradiction (fun tmp => c277464 m tmp)
  exact neg_trans p635 p580 n4014

theorem c295708 (m : Model) : m.v 294 ≤ m.v 41 → ¬ m.v 294 ≤ m.v 32 → False := by
  intro p3615 n635
  have p576 : m.v 41 ≤ m.v 32 := Classical.byContradiction (fun tmp => c277469 m tmp)
  exact neg_trans p3615 p576 n635

theorem c295726 (m : Model) : m.v 294 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 102 → False := by
  intro p1154 n4886
  have p901 : m.v 113 ≤ m.v 102 := Classical.byContradiction (fun tmp => c277479 m tmp)
  exact neg_trans p1154 p901 n4886

theorem c295727 (m : Model) : m.v 294 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 104 → False := by
  intro p1154 n4566
  have p899 : m.v 113 ≤ m.v 104 := Classical.byContradiction (fun tmp => c277487 m tmp)
  exact neg_trans p1154 p899 n4566

theorem c295826 (m : Model) : m.v 295 ≤ m.v 116 → ¬ m.v 294 ≤ m.v 116 → False := by
  intro p6023 n5977
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  exact neg_trans p1775 p6023 n5977

theorem c295842 (m : Model) : m.v 295 ≤ m.v 287 → ¬ m.v 294 ≤ m.v 287 → False := by
  intro p7589 n7543
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  exact neg_trans p1775 p7589 n7543

theorem c295843 (m : Model) : ¬ m.v 294 ≤ m.v 314 → False := by
  intro n7649
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  have p1803 : m.v 295 ≤ m.v 314 := Classical.byContradiction (fun tmp => c277533 m tmp)
  exact neg_trans p1775 p1803 n7649

theorem c295844 (m : Model) : m.v 375 = m.v 395 → False := by
  intro p7656
  have p7649 : m.v 294 ≤ m.v 314 := Classical.byContradiction (fun tmp => c295843 m tmp)
  exact c21699 m p7656 p7649

theorem c295846 (m : Model) : ¬ m.v 294 ≤ m.v 376 → False := by
  intro n7158
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  have p1694 : m.v 295 ≤ m.v 376 := Classical.byContradiction (fun tmp => c277534 m tmp)
  exact neg_trans p1775 p1694 n7158

theorem c295847 (m : Model) : m.v 305 = m.v 395 → False := by
  intro p7165
  have p7158 : m.v 294 ≤ m.v 376 := Classical.byContradiction (fun tmp => c295846 m tmp)
  exact c20199 m p7165 p7158

theorem c295850 (m : Model) : ¬ m.v 294 ≤ m.v 476 → False := by
  intro n7421
  have p1775 : m.v 294 ≤ m.v 295 := Classical.byContradiction (fun tmp => c277525 m tmp)
  have p1799 : m.v 295 ≤ m.v 476 := Classical.byContradiction (fun tmp => c277536 m tmp)
  exact neg_trans p1775 p1799 n7421

theorem c295870 (m : Model) : m.v 296 ≤ m.v 114 → ¬ m.v 294 ≤ m.v 114 → False := by
  intro p5961 n1152
  have p1790 : m.v 294 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277526 m tmp)
  exact neg_trans p1790 p5961 n1152

theorem c295874 (m : Model) : m.v 296 ≤ m.v 132 → ¬ m.v 294 ≤ m.v 132 → False := by
  intro p5549 n1150
  have p1790 : m.v 294 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277526 m tmp)
  exact neg_trans p1790 p5549 n1150

theorem c295876 (m : Model) : m.v 296 ≤ m.v 134 → ¬ m.v 294 ≤ m.v 134 → False := by
  intro p1180 n5565
  have p1790 : m.v 294 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277526 m tmp)
  exact neg_trans p1790 p1180 n5565

theorem c295889 (m : Model) : ¬ m.v 294 ≤ m.v 377 → False := by
  intro n7204
  have p1790 : m.v 294 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277526 m tmp)
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p1790 p1708 n7204

theorem c295890 (m : Model) : m.v 304 = m.v 395 → False := by
  intro p7211
  have p7204 : m.v 294 ≤ m.v 377 := Classical.byContradiction (fun tmp => c295889 m tmp)
  exact c20339 m p7211 p7204

theorem c295931 (m : Model) : ¬ m.v 294 ≤ m.v 385 → False := by
  intro n7066
  have p1773 : m.v 294 ≤ m.v 304 := Classical.byContradiction (fun tmp => c277527 m tmp)
  have p1722 : m.v 304 ≤ m.v 385 := Classical.byContradiction (fun tmp => c277544 m tmp)
  exact neg_trans p1773 p1722 n7066

theorem c295932 (m : Model) : m.v 296 = m.v 395 → False := by
  intro p7073
  have p7066 : m.v 294 ≤ m.v 385 := Classical.byContradiction (fun tmp => c295931 m tmp)
  exact c19919 m p7073 p7066

theorem c295952 (m : Model) : m.v 305 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5946 n1154
  have p1788 : m.v 294 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277528 m tmp)
  exact neg_trans p1788 p5946 n1154

theorem c295953 (m : Model) : m.v 305 ≤ m.v 114 → ¬ m.v 294 ≤ m.v 114 → False := by
  intro p1214 n1152
  have p1788 : m.v 294 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277528 m tmp)
  exact neg_trans p1788 p1214 n1152

theorem c295957 (m : Model) : m.v 305 ≤ m.v 132 → ¬ m.v 294 ≤ m.v 132 → False := by
  intro p5457 n1150
  have p1788 : m.v 294 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277528 m tmp)
  exact neg_trans p1788 p5457 n1150

theorem c295963 (m : Model) : m.v 305 ≤ m.v 195 → ¬ m.v 294 ≤ m.v 195 → False := by
  intro p1505 n1447
  have p1788 : m.v 294 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277528 m tmp)
  exact neg_trans p1788 p1505 n1447

theorem c295972 (m : Model) : ¬ m.v 294 ≤ m.v 386 → False := by
  intro n7112
  have p1788 : m.v 294 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277528 m tmp)
  have p1736 : m.v 305 ≤ m.v 386 := Classical.byContradiction (fun tmp => c277548 m tmp)
  exact neg_trans p1788 p1736 n7112

theorem c295973 (m : Model) : m.v 295 = m.v 395 → False := by
  intro p7119
  have p7112 : m.v 294 ≤ m.v 386 := Classical.byContradiction (fun tmp => c295972 m tmp)
  exact c20059 m p7119 p7112

theorem c295987 (m : Model) : m.v 314 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5992 n1154
  have p7649 : m.v 294 ≤ m.v 314 := Classical.byContradiction (fun tmp => c295843 m tmp)
  exact neg_trans p7649 p5992 n1154

theorem c296007 (m : Model) : m.v 376 ≤ m.v 32 → ¬ m.v 294 ≤ m.v 32 → False := by
  intro p3646 n635
  have p7158 : m.v 294 ≤ m.v 376 := Classical.byContradiction (fun tmp => c295846 m tmp)
  exact neg_trans p7158 p3646 n635

theorem c296017 (m : Model) : m.v 376 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5256 n1154
  have p7158 : m.v 294 ≤ m.v 376 := Classical.byContradiction (fun tmp => c295846 m tmp)
  exact neg_trans p7158 p5256 n1154

theorem c296048 (m : Model) : m.v 377 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5302 n1154
  have p7204 : m.v 294 ≤ m.v 377 := Classical.byContradiction (fun tmp => c295889 m tmp)
  exact neg_trans p7204 p5302 n1154

theorem c296057 (m : Model) : m.v 377 ≤ m.v 194 → ¬ m.v 294 ≤ m.v 194 → False := by
  intro p6222 n1449
  have p7204 : m.v 294 ≤ m.v 377 := Classical.byContradiction (fun tmp => c295889 m tmp)
  exact neg_trans p7204 p6222 n1449

theorem c296179 (m : Model) : m.v 467 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5534 n1154
  have p1784 : m.v 294 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277530 m tmp)
  exact neg_trans p1784 p5534 n1154

theorem c296180 (m : Model) : m.v 467 ≤ m.v 114 → ¬ m.v 294 ≤ m.v 114 → False := by
  intro p5442 n1152
  have p1784 : m.v 294 ≤ m.v 467 := Classical.byContradiction (fun tmp => c277530 m tmp)
  exact neg_trans p1784 p5442 n1152

theorem c296212 (m : Model) : m.v 476 ≤ m.v 113 → ¬ m.v 294 ≤ m.v 113 → False := by
  intro p5580 n1154
  have p7421 : m.v 294 ≤ m.v 476 := Classical.byContradiction (fun tmp => c295850 m tmp)
  exact neg_trans p7421 p5580 n1154

theorem c296344 (m : Model) : m.v 295 ≤ m.v 112 → m.v 112 ≤ m.v 285 → False := by
  intro p5670 p1110
  have n7481 : ¬ m.v 295 ≤ m.v 285 := (fun tmp => c294701 m tmp)
  exact neg_trans p5670 p1110 n7481

theorem c296405 (m : Model) : m.v 295 ≤ m.v 193 → m.v 193 ≤ m.v 285 → False := by
  intro p6590 p1408
  have n7481 : ¬ m.v 295 ≤ m.v 285 := (fun tmp => c294701 m tmp)
  exact neg_trans p6590 p1408 n7481

theorem c296489 (m : Model) : m.v 296 ≤ m.v 115 → ¬ m.v 295 ≤ m.v 115 → False := by
  intro p6007 n1167
  have p1805 : m.v 295 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277531 m tmp)
  exact neg_trans p1805 p6007 n1167

theorem c296490 (m : Model) : m.v 296 ≤ m.v 116 → ¬ m.v 295 ≤ m.v 116 → False := by
  intro p1182 n6023
  have p1805 : m.v 295 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277531 m tmp)
  exact neg_trans p1805 p1182 n6023

theorem c296493 (m : Model) : m.v 296 ≤ m.v 133 → ¬ m.v 295 ≤ m.v 133 → False := by
  intro p5595 n1165
  have p1805 : m.v 295 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277531 m tmp)
  exact neg_trans p1805 p5595 n1165

theorem c296494 (m : Model) : m.v 296 ≤ m.v 134 → ¬ m.v 295 ≤ m.v 134 → False := by
  intro p1180 n5611
  have p1805 : m.v 295 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277531 m tmp)
  exact neg_trans p1805 p1180 n5611

theorem c296506 (m : Model) : ¬ m.v 295 ≤ m.v 305 → False := by
  intro n7664
  have p1805 : m.v 295 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277531 m tmp)
  have p1786 : m.v 296 ≤ m.v 305 := Classical.byContradiction (fun tmp => c277537 m tmp)
  exact neg_trans p1805 p1786 n7664

theorem c296507 (m : Model) : m.v 376 = m.v 386 → False := by
  intro p7671
  have p7664 : m.v 295 ≤ m.v 305 := Classical.byContradiction (fun tmp => c296506 m tmp)
  exact c21739 m p7671 p7664

theorem c296509 (m : Model) : ¬ m.v 295 ≤ m.v 377 → False := by
  intro n7250
  have p1805 : m.v 295 ≤ m.v 296 := Classical.byContradiction (fun tmp => c277531 m tmp)
  have p1708 : m.v 296 ≤ m.v 377 := Classical.byContradiction (fun tmp => c277539 m tmp)
  exact neg_trans p1805 p1708 n7250

theorem c296510 (m : Model) : m.v 304 = m.v 386 → False := by
  intro p7257
  have p7250 : m.v 295 ≤ m.v 377 := Classical.byContradiction (fun tmp => c296509 m tmp)
  exact c20479 m p7257 p7250


end RectangularCircumradii.Signed.Nine
