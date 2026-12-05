import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
import FourLabels07
import FourLabels08
import FourLabels09
import FourLabels10
import FourLabels11
import FourLabels12
import FourLabels13
import FourLabels14
import FourLabels15
import FourLabels16
import FourLabels17
import FourLabels18
import FourLabels19
import FourLabels20
import FourLabels21
import FourLabels22
import FourLabels23
import FourLabels24
import FourLabels25
import FourLabels26
import FourLabels27
import FourLabels28
import FourLabels29
import FourLabels30
import FourLabels31
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels40
import FourLabels41
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 162. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B161

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL9 : ∀ m : Model G, W0 m → W8 m → W128 m → W185 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL552 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W180 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL698 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W35 m → W126 m → False
  cL628 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W63 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL553 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W125 m → W180 m → False
  cL421 : ∀ m : Model G, W0 m → W8 m → W29 m → W101 m → W123 m → W182 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL407 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W67 m → W126 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL566 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W45 m → W67 m → W126 m → False
  cL668 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W82 m → W120 m → False
  cL746 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL967 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W122 m → False
  cL862 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W70 m → W139 m → False
  cL966 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W67 m → W122 m → False
  cL759 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W129 m → False
  cL798 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W143 m → W182 m → False
  cL1081 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1195 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W83 m → W180 m → False
  cL1115 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W101 m → W125 m → False
  cL1214 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W67 m → W79 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1432 : ∀ m : Model G, W0 m → W11 m → W29 m → W182 m → False
  cL1544 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W83 m → False
  cL1549 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W83 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1551 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → False
  cL1495 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W143 m → False
  cL1528 : ∀ m : Model G, W0 m → W7 m → W28 m → W96 m → W125 m → False
  cL1530 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → False
  cL1272 : ∀ m : Model G, W0 m → W7 m → W29 m → W69 m → W128 m → False
  cL1524 : ∀ m : Model G, W0 m → W7 m → W33 m → W68 m → W124 m → False
  cL1425 : ∀ m : Model G, W0 m → W7 m → W45 m → W120 m → W142 m → False
  cL1532 : ∀ m : Model G, W0 m → W7 m → W100 m → W123 m → W128 m → False
  cL1498 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W180 m → False
  cL1497 : ∀ m : Model G, W0 m → W8 m → W46 m → W82 m → W99 m → False
  cL1363 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W101 m → False
  cL1380 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W99 m → False
  cL1533 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W79 m → False
  cL1362 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W100 m → W127 m → False
  cL1515 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W141 m → W184 m → False
  cL1521 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W71 m → False
  cL1541 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W121 m → False
  cL1270 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W97 m → W126 m → False
  cL1501 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W123 m → W138 m → False
  cL1529 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W43 m → W70 m → False
  cL1496 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W46 m → W66 m → False
  cL1492 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W181 m → False
  cL1374 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W67 m → W121 m → False
  cL1312 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → W69 m → False
  cL1556 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W66 m → W83 m → False
  cL1361 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W121 m → W141 m → False
  cL1543 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W124 m → False
  cL1548 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W64 m → W69 m → False
  cL1506 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W124 m → W139 m → False
  cL1535 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W100 m → W138 m → False
  cL1550 : ∀ m : Model G, W0 m → W7 m → W16 m → W126 m → W160 m → W183 m → False
  cL1255 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W69 m → W126 m → False
  cL1510 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W68 m → False
  cL1511 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W71 m → W121 m → False
  cL1523 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W180 m → False
  cL1525 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W143 m → W182 m → False
  cL1505 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W180 m → False
  cL1547 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W125 m → False
  cL1398 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W120 m → W130 m → False
  cL1536 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W139 m → W182 m → False
  cL1526 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W128 m → W160 m → False
  cL1257 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W143 m → False
  cL1507 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W79 m → W124 m → False
  cL1509 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W82 m → W124 m → False
  cL1508 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W83 m → W124 m → False
  cL1527 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W125 m → W181 m → False
  cL1516 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W161 m → W183 m → False
  cL1537 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W138 m → W182 m → False
  cL1538 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W140 m → W182 m → False
  cL1554 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W120 m → W185 m → False
  cL1355 : ∀ m : Model G, W0 m → W7 m → W29 m → W66 m → W79 m → W141 m → False
  cL1545 : ∀ m : Model G, W0 m → W7 m → W29 m → W71 m → W156 m → W185 m → False
  cL1531 : ∀ m : Model G, W0 m → W7 m → W29 m → W101 m → W143 m → W180 m → False
  cL1522 : ∀ m : Model G, W0 m → W7 m → W29 m → W101 m → W158 m → W181 m → False
  cL1517 : ∀ m : Model G, W0 m → W7 m → W33 m → W68 m → W139 m → W180 m → False
  cL1500 : ∀ m : Model G, W0 m → W7 m → W34 m → W71 m → W124 m → W159 m → False
  cL1502 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W161 m → W181 m → False
  cL1504 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W66 m → W131 m → False
  cL1518 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W71 m → W123 m → False
  cL1512 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W129 m → W185 m → False
  cL1354 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W126 m → W185 m → False
  cL1297 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W123 m → W185 m → False
  cL1352 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W121 m → W126 m → False
  cL1474 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W79 m → False
  cL1475 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W79 m → W185 m → False
  cL1360 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W43 m → W140 m → False
  cL1456 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W67 m → W129 m → False
  cL1520 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W69 m → W99 m → W127 m → False
  cL1519 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W81 m → W138 m → False
  cL1542 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W122 m → W126 m → False
  cL1368 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W66 m → W79 m → False
  cL1514 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W66 m → W129 m → W138 m → False
  cL1539 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W66 m → W81 m → W182 m → False
  cL1494 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W66 m → W127 m → W157 m → False
  cL1534 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W67 m → W81 m → W129 m → False
  cL1384 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W65 m → W80 m → W143 m → False
  cL1493 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W69 m → W122 m → W127 m → False
  cL1546 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W80 m → W100 m → W143 m → False
  cL1499 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W127 m → W143 m → W160 m → False
  cL1503 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W83 m → W121 m → False
  cL1555 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W98 m → W121 m → False
  cL1540 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W139 m → W156 m → False
  cL1553 : ∀ m : Model G, W0 m → W7 m → W32 m → W69 m → W81 m → W124 m → W127 m → False
  cL1552 : ∀ m : Model G, W0 m → W7 m → W32 m → W69 m → W82 m → W124 m → W127 m → False
  cL1364 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W42 m → W82 m → W161 m → False
  ct12386 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W120 m → W129 m → False
  ct12400 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W120 m → W130 m → False
  ct12409 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W31 m → W42 m → W63 m → W66 m → W79 m → W101 m → W120 m → W131 m → W143 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct12440 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W120 m → False
  ct12478 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W33 m → W42 m → W63 m → W120 m → W129 m → False
  ct12490 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W34 m → W42 m → W63 m → W71 m → W79 m → W96 m → W120 m → W129 m → W156 m → False

theorem t12410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL20 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h139) (Seeds.swap_last h79))
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1475 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h16 h7 h141)
    (fun h142 => ctx.cL20 (r61 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.ct12409 m h0 h7 h16 h26 h31 h42 h63 h66 h79 h101 h120 h131 h143)

theorem t12411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1248 (r63 m) h42 h26 h31 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1474 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h99 h16 h7)
    (fun h100 => ctx.cL329 (r1479 m) (Seeds.swap_first h66) h63 h79 h100)
    (fun h101 => t12410 ctx m h0 h7 h16 h26 h31 h42 h63 h66 h79 h101 h120 h131)

theorem t12412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t12411 ctx m h0 h7 h16 h26 h31 h42 h63 h66 h79 h120 h131)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1355 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h70) (Seeds.swap_last h42) h7 h120)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h38 : W38 m) (h44 : W44 m) (h63 : W63 m) (h99 : W99 m) (h116 : W116 m) (h156 : W156 m) : False :=
  branch8 m
    (fun h48 => ctx.cL387 (r69 m) h48 h26 h44 h38 h31 (Seeds.swap_first h99))
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1 (r609 m) h38 h50)
    (fun h51 => ctx.cL1493 (r2891 m) (Seeds.swap_first h26) (Seeds.swap_first h51) (Seeds.swap_last h44) h116 h156 h38 h31)
    (fun h52 => ctx.cL628 (r1 m) h0 h7 h26 h38 h52 h63)
    (fun h53 => ctx.cL0 (r2891 m) (Seeds.swap_first h26) h53 h38)

theorem t12414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h99 : W99 m) (h116 : W116 m) (h156 : W156 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1270 (r257 m) h31 h36 (Seeds.swap_last h26) h99 (Seeds.swap_last h116) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t12413 ctx m h0 h7 h26 h31 h38 h44 h63 h99 h116 h156)
    (fun h39 => ctx.cL1494 (r2177 m) (Seeds.swap_first h31) (Seeds.swap_first h39) (Seeds.swap_last h26) h99 (Seeds.swap_last (Seeds.swap_first h156)) h44 (Seeds.swap_last h116))
    (fun h40 => ctx.cL1495 (r3253 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h156) h116 (Seeds.swap_last h40))
    (fun h41 => ctx.cL1398 (r2931 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h44) h116 h31 h41)

theorem t12415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h52 : W52 m) (h99 : W99 m) (h117 : W117 m) (h120 : W120 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1496 (r413 m) (Seeds.swap_last h26) h102 (Seeds.swap_first h99) h52 h117 h31)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL1122 (r1 m) h0 h7 h52 h104 h120)
    (fun h105 => ctx.cL1 (r2537 m) h99 h105)
    (fun h106 => ctx.cL1497 (r255 m) h31 (Seeds.swap_last h26) h106 h52 (Seeds.swap_first h117))
    (fun h107 => ctx.cL1498 (r3496 m) h107 (Seeds.swap_last h117) (Seeds.swap_last (Seeds.swap_first h52)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h31))

theorem t12416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h53 : W53 m) (h117 : W117 m) (h156 : W156 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL0 (r2891 m) (Seeds.swap_first h26) h53 h38)
    (fun h39 => ctx.cL1499 (r2177 m) (Seeds.swap_first h31) (Seeds.swap_first h39) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h156)) h44 (Seeds.swap_first h53) (Seeds.swap_first h117))
    (fun h40 => ctx.cL1500 (r3677 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h117) (Seeds.swap_last h31) (Seeds.swap_last h156) h53 h40)
    (fun h41 => ctx.cL20 (r2891 m) (Seeds.swap_first h26) h53 h41)

theorem t12417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h99 : W99 m) (h117 : W117 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch8 m
    (fun h48 => ctx.cL862 (r69 m) h48 h26 h44 h31 h117 h156)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL28 (r439 m) (Seeds.swap_last h79) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last h50) (Seeds.swap_first h16))
    (fun h51 => ctx.cL18 (r3022 m) (Seeds.swap_first h51) h117 h16)
    (fun h52 => t12415 ctx m h0 h7 h26 h31 h52 h99 h117 h120)
    (fun h53 => t12416 ctx m h0 h26 h31 h44 h53 h117 h156)

theorem t12418 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h118 : W118 m) (h156 : W156 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1501 (r2231 m) (Seeds.swap_first h102) h99 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h70)) h118 (Seeds.swap_last h79))
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL1502 (r4822 m) (Seeds.swap_first h118) (Seeds.swap_last (Seeds.swap_first h104)) (Seeds.swap_first h99) (Seeds.swap_last h44) (Seeds.swap_first h156) (Seeds.swap_last h31))
    (fun h105 => ctx.cL1 (r2537 m) h99 h105)
    (fun h106 => ctx.cL0 (r2537 m) h99 (Seeds.swap_last h106) h118)
    (fun h107 => ctx.cL1 (r3497 m) h107 h118)

theorem t12419 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h119 : W119 m) (h185 : W185 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1354 (r1689 m) h63 (Seeds.swap_last h70) h185 h79 (Seeds.swap_first h102) h119)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL1503 (r3445 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h119) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h105 => ctx.cL1 (r2537 m) h99 h105)
    (fun h106 => ctx.cL9 (r1689 m) h63 (Seeds.swap_last h70) h106 h119)
    (fun h107 => ctx.cL1504 (r3257 m) (Seeds.swap_first h99) (Seeds.swap_last h107) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h119) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h70)))

theorem t12420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h120 : W120 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r443 m) (Seeds.swap_last h79) h114)
    (fun h115 => ctx.cL1 (r557 m) (Seeds.swap_last h44) h115)
    (fun h116 => t12414 ctx m h0 h7 h26 h31 h44 h63 h99 h116 h156)
    (fun h117 => t12417 ctx m h0 h7 h16 h26 h31 h44 h79 h99 h117 h120 h156)
    (fun h118 => t12418 ctx m h26 h31 h44 h63 h70 h79 h99 h118 h156)
    (fun h119 => t12419 ctx m h26 h63 h70 h79 h99 h119 h185)

theorem t12421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL0 (r1023 m) h156 h120 (Seeds.swap_first h180))
    (fun h181 => ctx.cL1492 m h0 h7 h16 h26 h44 h181)
    (fun h182 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h183 => ctx.cL329 (r2451 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h70) (Seeds.swap_first h79))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => t12420 ctx m h0 h7 h16 h26 h31 h44 h63 h70 h79 h99 h120 h156 h185)

theorem t12422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => t12421 ctx m h0 h7 h16 h26 h31 h44 h63 h70 h79 h99 h120 h131 h142 h156)
    (fun h157 => ctx.cL1360 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h44 h157)
    (fun h158 => ctx.cL0 (r1617 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h158))
    (fun h159 => ctx.cL0 (r255 m) h31 (Seeds.swap_last h26) h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL20 (r255 m) h31 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t12423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r3723 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h139) h7)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL20 (r1837 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t12422 ctx m h0 h7 h16 h26 h31 h44 h63 h70 h79 h99 h120 h131 h142)
    (fun h143 => ctx.cL20 (r4111 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t12424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1 (r555 m) (Seeds.swap_last h44) (Seeds.swap_last h98))
    (fun h99 => t12423 ctx m h0 h7 h16 h26 h31 h44 h63 h70 h79 h99 h120 h131)
    (fun h100 => ctx.cL0 (r1689 m) h63 (Seeds.swap_last h70) h100)
    (fun h101 => ctx.cL20 (r1689 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t12425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1214 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h16 h44 h7)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => t12424 ctx m h0 h7 h16 h26 h31 h44 h63 h70 h79 h120 h131)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => t12412 ctx m h0 h7 h16 h26 h31 h42 h63 h79 h120 h131)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => t12425 ctx m h0 h7 h16 h26 h31 h44 h63 h79 h120 h131)
    (fun h45 => ctx.cL1361 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h63)) h31 h16)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL421 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h26)) h47)

theorem t12427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t12426 ctx m h0 h7 h16 h26 h31 h63 h79 h120 h131)
    (fun h80 => ctx.cL448 (r170 m) (Seeds.swap_last h7) h80 h63 h16 h31)
    (fun h81 => ctx.cL1362 (r26 m) (Seeds.swap_last h0) h31 h26 h7 h81 h120)
    (fun h82 => ctx.cL668 m h0 h7 h16 h26 h63 h82 h120)
    (fun h83 => ctx.cL1363 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 (Seeds.swap_first h83))

theorem t12428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h114 : W114 m) (h131 : W131 m) (h183 : W183 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL1425 (r2972 m) (Seeds.swap_first h114) h83 (Seeds.swap_last h7) (Seeds.swap_last h91) (Seeds.swap_first h16))
    (fun h92 => ctx.cL1505 (r1689 m) h63 (Seeds.swap_first h66) h183 (Seeds.swap_last h83) h92 h114)
    (fun h93 => ctx.cL1506 (r2973 m) (Seeds.swap_first h114) h83 h96 (Seeds.swap_last h63) (Seeds.swap_first h93) (Seeds.swap_last h66))
    (fun h94 => ctx.cL753 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h131 h94)
    (fun h95 => ctx.cL1195 (r1689 m) h63 (Seeds.swap_first h66) h183 (Seeds.swap_last h83) (Seeds.swap_last h95) h114)

theorem t12429 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h83 : W83 m) (h96 : W96 m) (h116 : W116 m) (h157 : W157 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1507 (r301 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h33) h116 h48 (Seeds.swap_first h157))
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1 (r677 m) (Seeds.swap_last h50) h116)
    (fun h51 => ctx.cL18 (r3723 m) (Seeds.swap_first h16) (Seeds.swap_first h83) h51)
    (fun h52 => ctx.cL1508 (r301 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h33) h116 h52 (Seeds.swap_first h157))
    (fun h53 => ctx.cL1509 (r301 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h33) h116 h53 (Seeds.swap_first h157))

theorem t12430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h96 : W96 m) (h118 : W118 m) (h157 : W157 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL659 (r2183 m) (Seeds.swap_first h37) (Seeds.swap_first h33) (Seeds.swap_last h26) h157 (Seeds.swap_first h118))
    (fun h38 => ctx.cL1510 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) h118 (Seeds.swap_first h33) (Seeds.swap_last h38))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL1511 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) h118 h40 (Seeds.swap_first h157))
    (fun h41 => ctx.cL1512 (r2297 m) (Seeds.swap_first h33) (Seeds.swap_last h41) (Seeds.swap_last h26) h157 h44 (Seeds.swap_first h118))

theorem t12431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h131 : W131 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch19 m
    (fun h114 => t12428 ctx m h0 h7 h16 h33 h63 h66 h83 h96 h114 h131 h183)
    (fun h115 => ctx.cL1 (r557 m) (Seeds.swap_last h44) h115)
    (fun h116 => t12429 ctx m h16 h26 h33 h83 h96 h116 h157)
    (fun h117 => ctx.cL1 (r3371 m) h83 h117)
    (fun h118 => t12430 ctx m h0 h26 h33 h44 h96 h118 h157)
    (fun h119 => ctx.cL1513 (r1689 m) h63 (Seeds.swap_first h66) h183 (Seeds.swap_last h83) h119)

theorem t12432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1731 m) (Seeds.swap_last h63) h180)
    (fun h181 => ctx.cL0 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_first h181))
    (fun h182 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h183 => t12431 ctx m h0 h7 h16 h26 h33 h44 h63 h66 h83 h96 h131 h157 h183)
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3411 m) (Seeds.swap_last h83) h185)

theorem t12433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => t12432 ctx m h0 h7 h16 h26 h33 h44 h63 h66 h83 h96 h120 h131 h142 h157)
    (fun h158 => ctx.cL0 (r1617 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h158))
    (fun h159 => ctx.cL1351 m h0 h7 h26 h44 h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL0 (r369 m) h26 (Seeds.swap_last h44) h161)

theorem t12434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r3723 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h139) h7)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL20 (r1837 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t12433 ctx m h0 h7 h16 h26 h33 h44 h63 h66 h83 h96 h120 h131 h142)
    (fun h143 => ctx.cL20 (r4111 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t12435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => t12434 ctx m h0 h7 h16 h26 h33 h44 h63 h66 h83 h96 h120 h131)
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL1 (r555 m) (Seeds.swap_last h44) (Seeds.swap_last h98))
    (fun h99 => ctx.cL329 (r2931 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h44) (Seeds.swap_first h33))
    (fun h100 => ctx.cL20 (r4089 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))
    (fun h101 => ctx.cL1 (r3369 m) h83 h101)

theorem t12436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL1368 m h0 h7 h16 h26 h44 h66 h79)
    (fun h80 => ctx.cL1 (r553 m) (Seeds.swap_last h44) (Seeds.swap_last h80))
    (fun h81 => ctx.cL1330 m h0 h7 h26 h44 h81)
    (fun h82 => ctx.cL0 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last h44))
    (fun h83 => t12435 ctx m h0 h7 h16 h26 h33 h44 h63 h66 h83 h120 h131)

theorem t12437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t12436 ctx m h0 h7 h16 h26 h33 h44 h63 h66 h120 h131)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL746 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h131 h70)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1364 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h33 h7 h26 (Seeds.swap_first h0) (Seeds.swap_first h131) h63)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => t12437 ctx m h0 h7 h16 h26 h33 h44 h63 h120 h131)
    (fun h45 => ctx.cL235 m h0 h7 h16 h33 h45 h131)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL759 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h63))

theorem t12439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t12427 ctx m h0 h7 h16 h26 h31 h63 h120 h131)
    (fun h32 => ctx.cL310 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_first h131) h7 h26 h120)
    (fun h33 => t12438 ctx m h0 h7 h16 h26 h33 h63 h120 h131)
    (fun h34 => ctx.cL1 (r1201 m) h16 h34)
    (fun h35 => ctx.cL1 (r2665 m) (Seeds.swap_last h35) h131)

theorem t12440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => ctx.ct12386 m h0 h7 h16 h26 h63 h120 h129)
    (fun h130 => ctx.ct12400 m h0 h7 h16 h26 h63 h120 h130)
    (fun h131 => t12439 ctx m h0 h7 h16 h26 h63 h120 h131)

theorem t12441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h190 : W190 m) (h193 : W193 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1515 (r1145 m) h157 h162 (Seeds.swap_last h120) (Seeds.swap_last h140) (Seeds.swap_last h190) (Seeds.swap_first h193))
    (fun h163 => ctx.cL1 (r1145 m) h157 h163)
    (fun h164 => ctx.cL20 (r4767 m) (Seeds.swap_last (Seeds.swap_first h190)) (Seeds.swap_first h164) (Seeds.swap_first h120))
    (fun h165 => ctx.cL1516 (r127 m) h7 h0 h63 (Seeds.swap_last (Seeds.swap_first h120)) h190 (Seeds.swap_first h165))
    (fun h166 => ctx.cL1 (r2841 m) (Seeds.swap_last h166) (Seeds.swap_last h190))
    (fun h167 => ctx.cL440 (r1167 m) (Seeds.swap_last h157) (Seeds.swap_last h140) (Seeds.swap_last h120) h167 (Seeds.swap_first h129) (Seeds.swap_last h190))

theorem t12442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h88 : W88 m) (h120 : W120 m) (h191 : W191 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1520 (r28 m) (Seeds.swap_last h0) h37 h26 h7 (Seeds.swap_first h63) h88 h120)
    (fun h38 => ctx.cL18 (r412 m) (Seeds.swap_last h26) (Seeds.swap_last h38) (Seeds.swap_last h191))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL280 (r1 m) h0 h7 h40 h88)
    (fun h41 => ctx.cL18 (r1690 m) h63 h88 h41)

theorem t12443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h191 : W191 m) (h193 : W193 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1517 (r401 m) h79 h84 h101 h67 h191 (Seeds.swap_last h193))
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => ctx.cL1518 (r1729 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h191 h0 h86 (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h87 => ctx.cL1519 (r1818 m) h87 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) h191 (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_first h26))
    (fun h88 => t12442 ctx m h0 h7 h26 h33 h63 h88 h120 h191)
    (fun h89 => ctx.cL1 (r3531 m) (Seeds.swap_last h89) h191)

theorem t12444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) (h193 : W193 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1733 m) (Seeds.swap_last h63) h186)
    (fun h187 => ctx.cL18 (r1870 m) h187 h193 (Seeds.swap_last h101))
    (fun h188 => ctx.cL1312 (r1763 m) (Seeds.swap_last h129) h193 h183 (Seeds.swap_first h120) h188 (Seeds.swap_first h140))
    (fun h189 => ctx.cL1 (r2585 m) h183 h189)
    (fun h190 => t12441 ctx m h0 h7 h63 h120 h129 h140 h157 h190 h193)
    (fun h191 => t12443 ctx m h0 h7 h26 h33 h63 h67 h79 h101 h120 h191 h193)

theorem t12445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h74 : W74 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) (h195 : W195 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1733 m) (Seeds.swap_last h63) h186)
    (fun h187 => ctx.cL1456 (r1732 m) (Seeds.swap_last h63) h187 (Seeds.swap_first h120) h74 h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h188 => ctx.cL1521 (r2483 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 h183 (Seeds.swap_first h120) h188 h157)
    (fun h189 => ctx.cL1 (r2585 m) h183 h189)
    (fun h190 => ctx.cL1522 (r2961 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last h63) (Seeds.swap_last h190) h74 (Seeds.swap_first h195))
    (fun h191 => ctx.cL1523 (r1167 m) (Seeds.swap_last h157) (Seeds.swap_last h140) (Seeds.swap_last h120) (Seeds.swap_first h129) (Seeds.swap_last h191) (Seeds.swap_first h195))

theorem t12446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) (h195 : W195 m) : False :=
  branch12 m
    (fun h72 => ctx.cL966 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) h72 (Seeds.swap_last (Seeds.swap_first h101)) h195 h79)
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => t12445 ctx m h0 h7 h26 h63 h74 h79 h101 h120 h129 h140 h157 h183 h195)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL566 (r2482 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h76) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h17))
    (fun h77 => ctx.cL407 (r2482 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h77) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h17))

theorem t12447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h110 : W110 m) (h129 : W129 m) (h197 : W197 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1255 (r280 m) h67 h72 h110 (Seeds.swap_first h33) h17 (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => ctx.cL1 (r659 m) (Seeds.swap_last h74) h110)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1257 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) h110 (Seeds.swap_last h76))
    (fun h77 => ctx.cL1525 (r4691 m) (Seeds.swap_first h77) (Seeds.swap_first h110) (Seeds.swap_last (Seeds.swap_first h197)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) h79)

theorem t12448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h129 : W129 m) (h197 : W197 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => ctx.cL1524 (r323 m) (Seeds.swap_last h67) h109 (Seeds.swap_first h63) (Seeds.swap_last h79) (Seeds.swap_last h197))
    (fun h110 => t12447 ctx m h0 h17 h33 h63 h67 h79 h101 h110 h129 h197)
    (fun h111 => ctx.cL25 (r63 m) h42 h26 h33 h101 (Seeds.swap_first h111))
    (fun h112 => ctx.cL1526 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) h112 (Seeds.swap_last h197))
    (fun h113 => ctx.cL1 (r4275 m) (Seeds.swap_last h113) (Seeds.swap_last h197))

theorem t12449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => t12444 ctx m h0 h7 h26 h33 h63 h67 h79 h101 h120 h129 h140 h157 h183 h193)
    (fun h194 => ctx.cL68 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)) h194)
    (fun h195 => t12446 ctx m h0 h7 h17 h26 h33 h63 h67 h79 h101 h120 h129 h140 h157 h183 h195)
    (fun h196 => ctx.cL967 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) h196 h79)
    (fun h197 => t12448 ctx m h0 h17 h26 h33 h42 h63 h67 h79 h101 h129 h197)

theorem t12450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h134 : W134 m) (h190 : W190 m) (h193 : W193 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => ctx.cL1530 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last h17) (Seeds.swap_last h134) h109)
    (fun h110 => ctx.cL18 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h134) h110)
    (fun h111 => ctx.cL25 (r63 m) h42 h26 h33 h101 (Seeds.swap_first h111))
    (fun h112 => ctx.cL1531 (r2961 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last h63) (Seeds.swap_last h190) h112 (Seeds.swap_first h193))
    (fun h113 => ctx.cL1532 (r3375 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h190) (Seeds.swap_last h67) h113)

theorem t12451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) (h190 : W190 m) (h193 : W193 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL1529 (r2441 m) (Seeds.swap_first h129) (Seeds.swap_first h133) (Seeds.swap_first h120) h193 h190 h157)
    (fun h134 => t12450 ctx m h0 h17 h26 h33 h42 h63 h67 h79 h101 h134 h190 h193)
    (fun h135 => ctx.cL1 (r1721 m) h129 h135)
    (fun h136 => ctx.cL1533 (r1593 m) (Seeds.swap_first h120) h129 h136 (Seeds.swap_last h143) h190 h193)
    (fun h137 => ctx.cL1 (r2817 m) (Seeds.swap_last h137) h190)

theorem t12452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) (h193 : W193 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1733 m) (Seeds.swap_last h63) h186)
    (fun h187 => ctx.cL18 (r1870 m) h187 h193 (Seeds.swap_last h101))
    (fun h188 => ctx.cL1527 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_last h188) (Seeds.swap_first h129) (Seeds.swap_first h193))
    (fun h189 => ctx.cL1528 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h189) (Seeds.swap_first h129))
    (fun h190 => t12451 ctx m h0 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129 h143 h157 h190 h193)
    (fun h191 => t12443 ctx m h0 h7 h26 h33 h63 h67 h79 h101 h120 h191 h193)

theorem t12453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h74 : W74 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) (h195 : W195 m) : False :=
  branch31 m
    (fun h186 => ctx.cL552 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h186) (Seeds.swap_first h195))
    (fun h187 => ctx.cL1456 (r1732 m) (Seeds.swap_last h63) h187 (Seeds.swap_first h120) h74 h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h188 => ctx.cL553 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_last h188) (Seeds.swap_first h129) (Seeds.swap_first h195))
    (fun h189 => ctx.cL1528 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h189) (Seeds.swap_first h129))
    (fun h190 => ctx.cL1522 (r2961 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last h63) (Seeds.swap_last h190) h74 (Seeds.swap_first h195))
    (fun h191 => ctx.cL18 (r4353 m) (Seeds.swap_first h74) (Seeds.swap_first h191) h79)

theorem t12454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) (h195 : W195 m) : False :=
  branch12 m
    (fun h72 => ctx.cL966 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) h72 (Seeds.swap_last (Seeds.swap_first h101)) h195 h79)
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => t12453 ctx m h0 h7 h26 h63 h74 h79 h101 h120 h129 h143 h157 h195)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL566 (r2482 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h76) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h17))
    (fun h77 => ctx.cL407 (r2482 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h77) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h17))

theorem t12455 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h150 : W150 m) (h157 : W157 m) (h197 : W197 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r899 m) (Seeds.swap_last h120) h144)
    (fun h145 => ctx.cL1222 (r397 m) h79 (Seeds.swap_last h7) h42 h17 (Seeds.swap_last h143) (Seeds.swap_first h145))
    (fun h146 => ctx.cL1534 (r1949 m) (Seeds.swap_last h17) (Seeds.swap_first h150) (Seeds.swap_last (Seeds.swap_first h143)) h79 (Seeds.swap_first h7) h146 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h147 => ctx.cL1535 (r1845 m) h147 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) h129 (Seeds.swap_first h197) (Seeds.swap_first h157))
    (fun h148 => ctx.cL1536 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_last h148) h150 (Seeds.swap_last h197))
    (fun h149 => ctx.cL342 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 h149 h150)

theorem t12456 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) (h197 : W197 m) : False :=
  branch25 m
    (fun h150 => t12455 ctx m h7 h17 h42 h79 h120 h129 h143 h150 h157 h197)
    (fun h151 => ctx.cL1537 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h129) h151 (Seeds.swap_last h197))
    (fun h152 => ctx.cL1538 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h129) (Seeds.swap_last h152) (Seeds.swap_last h197))
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL798 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h129) h154 (Seeds.swap_last h197))
    (fun h155 => ctx.cL1 (r4257 m) (Seeds.swap_last h155) h197)

theorem t12457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => t12452 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129 h143 h157 h193)
    (fun h194 => ctx.cL68 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)) h194)
    (fun h195 => t12454 ctx m h0 h7 h17 h26 h33 h63 h67 h79 h101 h120 h129 h143 h157 h195)
    (fun h196 => ctx.cL967 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) h196 h79)
    (fun h197 => t12456 ctx m h7 h17 h42 h79 h120 h129 h143 h157 h197)

theorem t12458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h140 => t12449 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129 h140 h157 h183)
    (fun h141 => ctx.cL20 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h141) (Seeds.swap_first h129))
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => t12457 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129 h143 h157)

theorem t12459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => ctx.cL0 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_first h181))
    (fun h182 => ctx.cL20 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => t12458 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129 h157 h183)
    (fun h184 => ctx.cL20 (r2701 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h185 => ctx.cL20 (r3421 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))

theorem t12460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => t12459 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129 h157)
    (fun h158 => ctx.cL1539 (r126 m) h7 h0 h17 h79 h42 h33 (Seeds.swap_last h158))
    (fun h159 => ctx.cL18 (r320 m) (Seeds.swap_last h67) (Seeds.swap_last h79) (Seeds.swap_last h159))
    (fun h160 => ctx.cL1081 (r2677 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h161 => ctx.cL329 (r63 m) h42 h26 h33 h161)

theorem t12461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h129 : W129 m) (h195 : W195 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1541 (r280 m) h67 h72 (Seeds.swap_last h0) (Seeds.swap_first h33) h17 h195)
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => ctx.cL1374 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h74) (Seeds.swap_last (Seeds.swap_first h101)) h195 h80)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL566 (r2482 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h76) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h17))
    (fun h77 => ctx.cL407 (r2482 m) (Seeds.swap_last (Seeds.swap_first h129)) h195 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h77) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h17))

theorem t12462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h129 : W129 m) (h196 : W196 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1542 (r280 m) h67 h72 (Seeds.swap_last h0) (Seeds.swap_first h33) h17 h196 (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => ctx.cL0 (r281 m) h67 (Seeds.swap_last h74) h196)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1543 (r2409 m) (Seeds.swap_first h63) (Seeds.swap_first h67) (Seeds.swap_last h76) h196 (Seeds.swap_last h101) h80)
    (fun h77 => ctx.cL1 (r2813 m) (Seeds.swap_last h77) h196)

theorem t12463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h67 : W67 m) (h90 : W90 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) (h197 : W197 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL1272 (r2441 m) (Seeds.swap_first h129) (Seeds.swap_first h133) (Seeds.swap_last h197) h158 h141)
    (fun h134 => ctx.cL1544 (r1593 m) (Seeds.swap_first h120) h129 h134 h141 h197)
    (fun h135 => ctx.cL1 (r1721 m) h129 h135)
    (fun h136 => ctx.cL1545 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last h17) h136 h90 (Seeds.swap_last h197))
    (fun h137 => ctx.cL1546 (r1530 m) (Seeds.swap_first h90) h17 h67 h0 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h137)) h33)

theorem t12464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) (h197 : W197 m) : False :=
  branch15 m
    (fun h90 => t12463 ctx m h0 h17 h33 h67 h90 h120 h129 h141 h158 h197)
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL20 (r4981 m) (Seeds.swap_first h197) (Seeds.swap_last (Seeds.swap_first h92)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1547 (r3681 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last h67) (Seeds.swap_last h94) h197 h63)
    (fun h95 => ctx.cL1 (r4251 m) (Seeds.swap_last h95) h197)

theorem t12465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => ctx.cL18 (r873 m) h120 h158 h193)
    (fun h194 => ctx.cL68 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)) h194)
    (fun h195 => t12461 ctx m h0 h17 h33 h63 h67 h80 h101 h129 h195)
    (fun h196 => t12462 ctx m h0 h17 h33 h63 h67 h80 h101 h129 h196)
    (fun h197 => t12464 ctx m h0 h17 h33 h63 h67 h80 h101 h120 h129 h141 h158 h197)

theorem t12466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h42 : W42 m) (h67 : W67 m) (h90 : W90 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) (h182 : W182 m) (h197 : W197 m) : False :=
  branch25 m
    (fun h150 => ctx.cL18 (r1531 m) (Seeds.swap_first h90) (Seeds.swap_first h150) (Seeds.swap_last h42))
    (fun h151 => ctx.cL1548 (r1530 m) (Seeds.swap_first h90) h17 h67 h0 (Seeds.swap_first h151) h197)
    (fun h152 => ctx.cL1432 (r2559 m) h159 h120 (Seeds.swap_first h182) (Seeds.swap_last h152))
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1549 (r1593 m) (Seeds.swap_first h120) h129 h141 h154 h197)
    (fun h155 => ctx.cL1432 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_first h182) h120 h155)

theorem t12467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) (h182 : W182 m) (h197 : W197 m) : False :=
  branch15 m
    (fun h90 => t12466 ctx m h0 h17 h42 h67 h90 h120 h129 h141 h159 h182 h197)
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL20 (r4981 m) (Seeds.swap_first h197) (Seeds.swap_last (Seeds.swap_first h92)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1547 (r3681 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last h67) (Seeds.swap_last h94) h197 h63)
    (fun h95 => ctx.cL1 (r4251 m) (Seeds.swap_last h95) h197)

theorem t12468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => ctx.cL1 (r1985 m) h182 h193)
    (fun h194 => ctx.cL68 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)) h194)
    (fun h195 => t12461 ctx m h0 h17 h33 h63 h67 h80 h101 h129 h195)
    (fun h196 => t12462 ctx m h0 h17 h33 h63 h67 h80 h101 h129 h196)
    (fun h197 => t12467 ctx m h0 h17 h42 h63 h67 h80 h101 h120 h129 h141 h159 h182 h197)

theorem t12469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2367 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h157 => ctx.cL20 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h141) (Seeds.swap_first h129))
    (fun h158 => t12465 ctx m h0 h17 h33 h63 h67 h80 h101 h120 h129 h141 h158)
    (fun h159 => t12468 ctx m h0 h17 h33 h42 h63 h67 h80 h101 h120 h129 h141 h159 h182)
    (fun h160 => ctx.cL20 (r2679 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h161 => ctx.cL20 (r3399 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t12470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h90 : W90 m) (h129 : W129 m) (h197 : W197 m) : False :=
  branch25 m
    (fun h150 => ctx.cL18 (r1531 m) (Seeds.swap_first h90) (Seeds.swap_first h150) (Seeds.swap_last h42))
    (fun h151 => ctx.cL1548 (r1530 m) (Seeds.swap_first h90) h17 h67 h0 (Seeds.swap_first h151) h197)
    (fun h152 => ctx.cL1384 (r1530 m) (Seeds.swap_first h90) h17 h67 h0 (Seeds.swap_first h152) (Seeds.swap_last h129) h33)
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1550 (r4664 m) (Seeds.swap_last (Seeds.swap_first h154)) (Seeds.swap_first h197) (Seeds.swap_last (Seeds.swap_first h90)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h33))
    (fun h155 => ctx.cL1 (r4257 m) (Seeds.swap_last h155) h197)

theorem t12471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h129 : W129 m) (h197 : W197 m) : False :=
  branch15 m
    (fun h90 => t12470 ctx m h0 h17 h33 h42 h67 h90 h129 h197)
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL20 (r4981 m) (Seeds.swap_first h197) (Seeds.swap_last (Seeds.swap_first h92)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1547 (r3681 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last h67) (Seeds.swap_last h94) h197 h63)
    (fun h95 => ctx.cL1 (r4251 m) (Seeds.swap_last h95) h197)

theorem t12472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => ctx.cL18 (r873 m) h120 h158 h193)
    (fun h194 => ctx.cL68 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)) h194)
    (fun h195 => t12461 ctx m h0 h17 h33 h63 h67 h80 h101 h129 h195)
    (fun h196 => t12462 ctx m h0 h17 h33 h63 h67 h80 h101 h129 h196)
    (fun h197 => t12471 ctx m h0 h17 h33 h42 h63 h67 h80 h101 h129 h197)

theorem t12473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1023 m) h156 h120 (Seeds.swap_first h182))
    (fun h157 => ctx.cL20 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h158 => t12472 ctx m h0 h17 h33 h42 h63 h67 h80 h101 h120 h129 h158)
    (fun h159 => ctx.cL20 (r3393 m) h143 (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h160 => ctx.cL20 (r4041 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) h120)
    (fun h161 => ctx.cL1 (r3393 m) h143 h161)

theorem t12474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1540 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h139)) h63 h0 h26)
    (fun h140 => ctx.cL0 (r897 m) (Seeds.swap_last h120) h140 (Seeds.swap_last h182))
    (fun h141 => t12469 ctx m h0 h17 h33 h42 h63 h67 h80 h101 h120 h129 h141 h182)
    (fun h142 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h143 => t12473 ctx m h0 h17 h33 h42 h63 h67 h80 h101 h120 h129 h143 h182)

theorem t12475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1081 (r2409 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h181 (Seeds.swap_last h101) h80)
    (fun h182 => t12474 ctx m h0 h17 h26 h33 h42 h63 h67 h80 h101 h120 h129 h182)
    (fun h183 => ctx.cL20 (r519 m) h80 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL20 (r2451 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h185 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t12476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t12460 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h129)
    (fun h80 => t12475 ctx m h0 h17 h26 h33 h42 h63 h67 h80 h101 h120 h129)
    (fun h81 => ctx.cL1352 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h17 h0 h42 h26)
    (fun h82 => ctx.cL20 (r4095 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h83 => ctx.cL1 (r3369 m) h83 h101)

theorem t12477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL1514 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h98 (Seeds.swap_last (Seeds.swap_first h129)) h17 (Seeds.swap_last h7))
    (fun h99 => ctx.cL20 (r807 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_first h99))
    (fun h100 => ctx.cL18 (r2408 m) (Seeds.swap_first h63) h100 h17)
    (fun h101 => t12476 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h101 h120 h129)

theorem t12478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1374 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 (Seeds.swap_last h17) h120 h66)
    (fun h67 => t12477 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h120 h129)
    (fun h68 => ctx.cL329 (r3841 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) h0)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL1380 (r62 m) h42 h26 h7 h33 (Seeds.swap_first h17) (Seeds.swap_first h71))

theorem t12479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h55 : W55 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch15 m
    (fun h90 => ctx.cL478 (r3620 m) (Seeds.swap_first h55) (Seeds.swap_first h34) (Seeds.swap_first h17) h90 (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0))
    (fun h91 => ctx.cL25 (r1731 m) (Seeds.swap_last h63) h181 (Seeds.swap_last h71) (Seeds.swap_first h79) h91)
    (fun h92 => ctx.cL1551 (r171 m) (Seeds.swap_last h7) h79 h17 h92 h55)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL481 (r3620 m) (Seeds.swap_first h55) (Seeds.swap_first h34) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h94)) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0))
    (fun h95 => ctx.cL309 (r3696 m) (Seeds.swap_last (Seeds.swap_first h55)) h95 (Seeds.swap_first h17) (Seeds.swap_first h71) (Seeds.swap_last h129) h0)

theorem t12480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h21 : W21 m) (h34 : W34 m) (h56 : W56 m) (h63 : W63 m) (h71 : W71 m) (h129 : W129 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1548 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h129 h37 h56)
    (fun h38 => ctx.cL1 (r611 m) h38 h56)
    (fun h39 => ctx.cL18 (r858 m) h21 h39 h63)
    (fun h40 => ctx.cL1550 (r4450 m) (Seeds.swap_first h40) (Seeds.swap_first h56) (Seeds.swap_last h21) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h71)
    (fun h41 => ctx.cL1384 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h129 (Seeds.swap_last (Seeds.swap_first h41)) h34 (Seeds.swap_last h71))

theorem t12481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h56 : W56 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r605 m) h20 h56)
    (fun h21 => t12480 ctx m h0 h17 h21 h34 h56 h63 h71 h129)
    (fun h22 => ctx.cL1547 (r171 m) (Seeds.swap_last h7) h79 h17 h22 h56 h140)
    (fun h23 => ctx.cL20 (r4339 m) (Seeds.swap_first h56) (Seeds.swap_first h23) (Seeds.swap_first h17))

theorem t12482 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h59 : W59 m) (h79 : W79 m) (h96 : W96 m) (h140 : W140 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL35 (r1449 m) (Seeds.swap_first h7) h17 h50 h59)
    (fun h51 => ctx.cL698 (r784 m) (Seeds.swap_first h42) h51 h7 (Seeds.swap_last h59) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h79))
    (fun h52 => ctx.cL1115 (r171 m) (Seeds.swap_last h7) h79 h17 h52 h59 h140)
    (fun h53 => ctx.cL1544 (r369 m) h26 h42 h53 h96 h59)

theorem t12483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => t12479 ctx m h0 h7 h17 h34 h55 h63 h71 h79 h129 h181)
    (fun h56 => t12481 ctx m h0 h7 h17 h34 h56 h63 h71 h79 h129 h140)
    (fun h57 => ctx.cL1 (r1211 m) h34 h57)
    (fun h58 => ctx.cL68 (r2689 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h58))
    (fun h59 => t12482 ctx m h7 h17 h26 h42 h59 h79 h96 h140)

theorem t12484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h34 : W34 m) (h56 : W56 m) (h63 : W63 m) (h71 : W71 m) (h90 : W90 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r227 m) (Seeds.swap_last h72) (Seeds.swap_last h90))
    (fun h73 => ctx.cL1552 (r1924 m) h17 (Seeds.swap_first h90) (Seeds.swap_last h129) h0 h73 (Seeds.swap_last h56) (Seeds.swap_first h34))
    (fun h74 => ctx.cL1553 (r1924 m) h17 (Seeds.swap_first h90) (Seeds.swap_last h129) h0 h74 (Seeds.swap_last h56) (Seeds.swap_first h34))
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1554 (r2479 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h76) (Seeds.swap_last h17) (Seeds.swap_last h56))
    (fun h77 => ctx.cL342 (r2247 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 h77 h90)

theorem t12485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h56 : W56 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch15 m
    (fun h90 => t12484 ctx m h0 h17 h34 h56 h63 h71 h90 h96 h129)
    (fun h91 => ctx.cL25 (r1731 m) (Seeds.swap_last h63) h181 (Seeds.swap_last h71) (Seeds.swap_first h79) h91)
    (fun h92 => ctx.cL1 (r697 m) (Seeds.swap_last h56) (Seeds.swap_last h92))
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1555 (r397 m) h79 (Seeds.swap_last h7) h42 h17 h94 (Seeds.swap_last h56) (Seeds.swap_last h143))
    (fun h95 => ctx.cL1526 (r2689 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_last h95) (Seeds.swap_last h56))

theorem t12486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h52 : W52 m) (h59 : W59 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1556 (r131 m) h7 h18 h17 h79 h42 (Seeds.swap_first h59))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL20 (r4325 m) (Seeds.swap_first h20) (Seeds.swap_first h59) h17)
    (fun h21 => ctx.cL20 (r1583 m) (Seeds.swap_first h21) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h59)))
    (fun h22 => ctx.cL1 (r1323 m) h22 h52)
    (fun h23 => ctx.cL1297 (r1729 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 h23 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h52))

theorem t12487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h59 : W59 m) (h63 : W63 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL35 (r1449 m) (Seeds.swap_first h7) h17 h50 h59)
    (fun h51 => ctx.cL698 (r784 m) (Seeds.swap_first h42) h51 h7 (Seeds.swap_last h59) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h79))
    (fun h52 => t12486 ctx m h0 h7 h17 h26 h42 h52 h59 h63 h79 h120)
    (fun h53 => ctx.cL1544 (r369 m) h26 h42 h53 h96 h59)

theorem t12488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => t12479 ctx m h0 h7 h17 h34 h55 h63 h71 h79 h129 h181)
    (fun h56 => t12485 ctx m h0 h7 h17 h34 h42 h56 h63 h71 h79 h96 h129 h143 h181)
    (fun h57 => ctx.cL1 (r1211 m) h34 h57)
    (fun h58 => ctx.cL68 (r2689 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h58))
    (fun h59 => t12487 ctx m h0 h7 h17 h26 h42 h59 h63 h79 h96 h120)

theorem t12489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h139))
    (fun h140 => t12483 ctx m h0 h7 h17 h26 h34 h42 h63 h71 h79 h96 h129 h140 h181)
    (fun h141 => ctx.cL20 (r2367 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => ctx.cL1248 (r1593 m) (Seeds.swap_first h120) h129 h142 h181)
    (fun h143 => t12488 ctx m h0 h7 h17 h26 h34 h42 h63 h71 h79 h96 h120 h129 h143 h181)

theorem t12490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => t12489 ctx m h0 h7 h17 h26 h34 h42 h63 h71 h79 h96 h120 h129 h156 h181)
    (fun h182 => ctx.cL20 (r1023 m) h156 h120 (Seeds.swap_first h182))
    (fun h183 => ctx.cL20 (r2691 m) (Seeds.swap_last h71) (Seeds.swap_last h183) (Seeds.swap_last h79))
    (fun h184 => ctx.cL1 (r2691 m) (Seeds.swap_last h71) h184)
    (fun h185 => ctx.cL659 (r126 m) h7 h0 h17 h34 h185)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t12440 ctx, t12478 ctx, t12490 ctx⟩

end SevenDirections.Checked.B161
