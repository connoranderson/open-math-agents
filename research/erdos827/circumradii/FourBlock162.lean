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
import FourLabels32
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 163. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B162

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL380 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W122 m → W129 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL351 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W31 m → W42 m → False
  cL475 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W124 m → W126 m → False
  cL660 : ∀ m : Model G, W0 m → W7 m → W121 m → W130 m → W143 m → W160 m → False
  cL662 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W42 m → W97 m → False
  cL337 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W138 m → W161 m → W184 m → False
  cL821 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W142 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL833 : ∀ m : Model G, W0 m → W7 m → W29 m → W122 m → W128 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL1055 : ∀ m : Model G, W0 m → W7 m → W47 m → W123 m → W128 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL911 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W99 m → W126 m → False
  cL1054 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W99 m → W138 m → False
  cL756 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W83 m → W131 m → False
  cL922 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W141 m → False
  cL999 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W80 m → W143 m → False
  cL783 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W61 m → W82 m → W120 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1081 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1141 : ∀ m : Model G, W0 m → W7 m → W26 m → W80 m → W96 m → W121 m → False
  cL1195 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W83 m → W180 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1432 : ∀ m : Model G, W0 m → W11 m → W29 m → W182 m → False
  cL1325 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → False
  cL1598 : ∀ m : Model G, W0 m → W7 m → W25 m → W70 m → W131 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1592 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W138 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1579 : ∀ m : Model G, W0 m → W7 m → W27 m → W81 m → W100 m → False
  cL1528 : ∀ m : Model G, W0 m → W7 m → W28 m → W96 m → W125 m → False
  cL1587 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W128 m → False
  cL1602 : ∀ m : Model G, W0 m → W7 m → W29 m → W96 m → W128 m → False
  cL1305 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W139 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1571 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → False
  cL1390 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W120 m → False
  cL1298 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W142 m → False
  cL1600 : ∀ m : Model G, W0 m → W7 m → W44 m → W99 m → W121 m → False
  cL1562 : ∀ m : Model G, W0 m → W7 m → W45 m → W121 m → W142 m → False
  cL1599 : ∀ m : Model G, W0 m → W7 m → W46 m → W99 m → W121 m → False
  cL1595 : ∀ m : Model G, W0 m → W7 m → W47 m → W124 m → W131 m → False
  cL1401 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W180 m → False
  cL1424 : ∀ m : Model G, W0 m → W7 m → W125 m → W126 m → W143 m → False
  cL1373 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W160 m → False
  cL1597 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → W180 m → False
  cL1303 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W70 m → W120 m → False
  cL1582 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W64 m → False
  cL1391 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W67 m → False
  cL1594 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W71 m → False
  cL1590 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W79 m → W125 m → False
  cL1570 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W125 m → False
  cL1419 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W101 m → False
  cL1399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W69 m → W100 m → False
  cL1394 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W69 m → W157 m → False
  cL1367 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W121 m → False
  cL1334 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W80 m → False
  cL1567 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W42 m → W81 m → False
  cL1479 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W181 m → False
  cL1581 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W80 m → W161 m → False
  cL1312 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → W69 m → False
  cL1392 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W61 m → W82 m → False
  cL1403 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W79 m → W123 m → False
  cL1557 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W123 m → W139 m → False
  cL1565 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W126 m → W180 m → False
  cL1560 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W98 m → W126 m → False
  cL1596 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W83 m → W156 m → False
  cL1481 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W181 m → False
  cL1583 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W71 m → W99 m → False
  cL1572 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W128 m → W156 m → False
  cL1573 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W130 m → W156 m → False
  cL1466 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W121 m → W181 m → False
  cL1444 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W157 m → W181 m → False
  cL1574 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W79 m → W98 m → False
  cL1576 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W184 m → False
  cL1577 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W68 m → W184 m → False
  cL1588 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W143 m → False
  cL1603 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W101 m → W142 m → False
  cL1601 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W130 m → W141 m → False
  cL1564 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W80 m → W101 m → False
  cL1398 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W120 m → W130 m → False
  cL1262 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W156 m → W185 m → False
  cL1591 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W143 m → W158 m → False
  cL1412 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W79 m → W127 m → False
  cL1586 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W99 m → W124 m → False
  cL1585 : ∀ m : Model G, W0 m → W7 m → W28 m → W97 m → W126 m → W158 m → False
  cL1568 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W122 m → W126 m → False
  cL1566 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W140 m → W156 m → False
  cL1569 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W122 m → W126 m → False
  cL1422 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W67 m → W129 m → False
  cL1593 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W129 m → W156 m → False
  cL1559 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W100 m → W121 m → False
  cL1421 : ∀ m : Model G, W0 m → W7 m → W46 m → W123 m → W131 m → W138 m → False
  cL1589 : ∀ m : Model G, W0 m → W7 m → W120 m → W128 m → W157 m → W183 m → False
  cL1423 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W98 m → W184 m → False
  cL1400 : ∀ m : Model G, W0 m → W8 m → W17 m → W32 m → W61 m → W157 m → False
  cL1297 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W123 m → W185 m → False
  cL1420 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W79 m → False
  cL1563 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W79 m → W98 m → False
  cL1352 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W121 m → W126 m → False
  cL1558 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W45 m → W63 m → False
  cL1418 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W79 m → W96 m → False
  cL1411 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W83 m → W159 m → False
  cL1372 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W45 m → W71 m → W126 m → False
  cL1476 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W66 m → W129 m → W158 m → False
  cL1578 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W66 m → W96 m → W140 m → False
  cL1307 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W70 m → W120 m → False
  cL1584 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W66 m → W98 m → W120 m → False
  cL1395 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W79 m → W127 m → False
  cL1580 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W32 m → W66 m → W143 m → False
  cL1273 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W61 m → W120 m → W142 m → False
  cL1311 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W69 m → W127 m → False
  cL1477 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W67 m → W129 m → W183 m → False
  cL1561 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W69 m → W79 m → W126 m → False
  cL1575 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W79 m → W131 m → W141 m → False
  cL1393 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W42 m → W64 m → W66 m → False
  cL1389 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W64 m → W66 m → W83 m → False
  ct12188 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W120 m → False
  ct12311 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W120 m → False
  ct12406 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W66 m → W79 m → W101 m → W120 m → W131 m → W143 m → W205 m → False
  ct12407 : ∀ m : Model G, W63 m → W66 m → W79 m → W101 m → W120 m → W131 m → W143 m → W209 m → False
  ct12440 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W120 m → False
  ct12478 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W33 m → W42 m → W63 m → W120 m → W129 m → False
  ct12490 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W34 m → W42 m → W63 m → W71 m → W79 m → W96 m → W120 m → W129 m → W156 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1671 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  ct12573 : ∀ m : Model G, W0 m → W7 m → W43 m → W64 m → W138 m → False
  ct12574 : ∀ m : Model G, W0 m → W10 m → W17 m → W25 m → W43 m → W64 m → W80 m → W127 m → W138 m → False

theorem t12491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.ct12490 m h0 h7 h17 h26 h34 h42 h63 h71 h79 h96 h120 h129 h156)
    (fun h157 => ctx.cL20 (r1165 m) (Seeds.swap_last h157) (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h158 => ctx.cL1 (r1251 m) (Seeds.swap_last h34) h158)
    (fun h159 => ctx.cL20 (r2599 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_first h42))
    (fun h160 => ctx.cL20 (r2719 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h161 => ctx.cL20 (r3771 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t12492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => t12491 ctx m h0 h7 h17 h26 h34 h42 h63 h71 h79 h96 h120 h129)
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1389 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h63) h34 (Seeds.swap_last h0) (Seeds.swap_first h17))
    (fun h99 => ctx.cL1390 m h0 h7 h34 h99 h120)
    (fun h100 => ctx.cL1 (r2649 m) h71 h100)
    (fun h101 => ctx.cL20 (r2931 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 h34)

theorem t12493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t12492 ctx m h0 h7 h17 h26 h34 h42 h63 h71 h79 h120 h129)
    (fun h80 => ctx.cL1391 (r62 m) h42 h26 h7 h34 (Seeds.swap_last h0) (Seeds.swap_last h80))
    (fun h81 => ctx.cL1392 (r126 m) h7 h0 h17 h81 h26 h34)
    (fun h82 => ctx.cL0 (r2409 m) (Seeds.swap_first h63) (Seeds.swap_last h71) h82)
    (fun h83 => ctx.cL20 (r2409 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t12494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => ctx.cL783 (r126 m) h7 h0 h17 h66 h26 h34 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h67 => ctx.cL662 (r62 m) h42 h26 h7 h34 (Seeds.swap_first h17) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h68))
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => t12493 ctx m h0 h7 h17 h26 h34 h42 h63 h71 h120 h129)

theorem t12495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL20 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last h31))
    (fun h32 => ctx.cL1373 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h17 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h32))
    (fun h33 => ctx.ct12478 m h0 h7 h17 h26 h33 h42 h63 h120 h129)
    (fun h34 => t12494 ctx m h0 h7 h17 h26 h34 h42 h63 h120 h129)
    (fun h35 => ctx.cL0 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t12496 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h39 : W39 m) (h42 : W42 m) (h50 : W50 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL1367 (r63 m) h42 h26 h50 h55 h39 (Seeds.swap_last h158))
    (fun h56 => ctx.cL1 (r617 m) h50 h56)
    (fun h57 => ctx.cL1557 (r2177 m) (Seeds.swap_first h31) (Seeds.swap_first h39) (Seeds.swap_last h26) h158 h57 h50)
    (fun h58 => ctx.cL1558 (r63 m) h42 h26 h50 h31 h58 h39 h101)
    (fun h59 => ctx.cL35 (r1449 m) (Seeds.swap_first h7) h17 h50 h59)

theorem t12497 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h39 : W39 m) (h42 : W42 m) (h63 : W63 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) (h163 : W163 m) (h204 : W204 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => t12496 ctx m h7 h17 h26 h31 h39 h42 h50 h101 h158)
    (fun h51 => ctx.cL1 (r1179 m) (Seeds.swap_last h51) (Seeds.swap_last h163))
    (fun h52 => ctx.cL1479 (r63 m) h42 h26 h52 h31 h39 (Seeds.swap_first h204))
    (fun h53 => ctx.cL1559 (r3108 m) (Seeds.swap_last (Seeds.swap_first h163)) (Seeds.swap_last h53) (Seeds.swap_last h120) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h39))

theorem t12498 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h39 : W39 m) (h42 : W42 m) (h63 : W63 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) (h204 : W204 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1059 m) (Seeds.swap_last h39) (Seeds.swap_last h162))
    (fun h163 => t12497 ctx m h7 h17 h26 h31 h39 h42 h63 h101 h120 h158 h163 h204)
    (fun h164 => ctx.cL1560 (r2177 m) (Seeds.swap_first h31) (Seeds.swap_first h39) (Seeds.swap_last h26) h164 h204 (Seeds.swap_last h42))
    (fun h165 => ctx.cL18 (r3993 m) (Seeds.swap_first h131) (Seeds.swap_first h143) h165)
    (fun h166 => ctx.cL1561 (r2177 m) (Seeds.swap_first h31) (Seeds.swap_first h39) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h101)) h158 h166 (Seeds.swap_last h42))
    (fun h167 => ctx.cL1562 (r63 m) h42 h26 h39 (Seeds.swap_last h158) h167)

theorem t12499 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) (h204 : W204 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1476 (r257 m) h31 h36 (Seeds.swap_last h26) (Seeds.swap_first h101) (Seeds.swap_last h42) h158 h204)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL1477 (r3436 m) (Seeds.swap_last h101) (Seeds.swap_first h204) (Seeds.swap_last (Seeds.swap_first h158)) h42 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h38))
    (fun h39 => t12498 ctx m h7 h17 h26 h31 h39 h42 h63 h101 h120 h131 h143 h158 h204)
    (fun h40 => ctx.cL1481 (r63 m) h42 h26 h31 h40 h101 (Seeds.swap_first h204))
    (fun h41 => ctx.cL1466 (r63 m) h42 h26 h31 h41 (Seeds.swap_last h158) (Seeds.swap_first h204))

theorem t12500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch34 m
    (fun h204 => t12499 ctx m h7 h17 h26 h31 h42 h63 h101 h120 h131 h143 h158 h204)
    (fun h205 => ctx.ct12406 m h0 h7 h26 h63 h66 h79 h101 h120 h131 h143 h205)
    (fun h206 => ctx.cL1432 (r873 m) h120 h131 h143 h206)
    (fun h207 => ctx.cL1 (r3437 m) (Seeds.swap_last h101) h207)
    (fun h208 => ctx.cL1432 (r897 m) (Seeds.swap_last h120) h143 h131 h208)
    (fun h209 => ctx.ct12407 m h63 h66 h79 h101 h120 h131 h143 h209)

theorem t12501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2367 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 h120 (Seeds.swap_first h143))
    (fun h157 => ctx.cL329 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h131))
    (fun h158 => t12500 ctx m h0 h7 h17 h26 h31 h42 h63 h66 h79 h101 h120 h131 h143 h158)
    (fun h159 => ctx.cL0 (r2673 m) h131 (Seeds.swap_last h159) (Seeds.swap_first h143))
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL1 (r3393 m) h143 h161)

theorem t12502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h139))
    (fun h140 => ctx.cL1394 (r26 m) (Seeds.swap_last h0) h31 h26 h17 (Seeds.swap_first h63) h140)
    (fun h141 => ctx.cL1395 (r126 m) h7 h0 h17 h63 h79 h31 h141)
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => t12501 ctx m h0 h7 h17 h26 h31 h42 h63 h66 h79 h101 h120 h131 h143)

theorem t12503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1248 (r63 m) h42 h26 h31 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1393 (r62 m) h42 h26 h7 h31 (Seeds.swap_first h17) (Seeds.swap_last h0) (Seeds.swap_first h99) (Seeds.swap_last h79))
    (fun h100 => ctx.cL329 (r1479 m) (Seeds.swap_first h66) h63 h79 h100)
    (fun h101 => t12502 ctx m h0 h7 h17 h26 h31 h42 h63 h66 h79 h101 h120 h131)

theorem t12504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => t12503 ctx m h0 h7 h17 h26 h31 h42 h63 h66 h79 h120 h131)
    (fun h80 => ctx.cL1398 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_last h42) (Seeds.swap_last h31) (Seeds.swap_last h7) h63)
    (fun h81 => ctx.cL1399 (r26 m) (Seeds.swap_last h0) h31 h26 h17 (Seeds.swap_first h63) h81)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => ctx.cL1400 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last h83) h17 (Seeds.swap_last (Seeds.swap_first h120)) h31)

theorem t12505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t12504 ctx m h0 h7 h17 h26 h31 h42 h63 h66 h120 h131)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r4015 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL1 (r2689 m) (Seeds.swap_last h71) (Seeds.swap_last h131))

theorem t12506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h20 : W20 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h90 : W90 m) (h101 : W101 m) (h110 : W110 m) (h157 : W157 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1564 (r340 m) (Seeds.swap_last h37) h110 (Seeds.swap_first h33) h20 (Seeds.swap_last h90) (Seeds.swap_first h17))
    (fun h38 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL1122 (r63 m) h42 h26 h40 (Seeds.swap_last h110) (Seeds.swap_last h157))
    (fun h41 => ctx.cL660 (r4685 m) (Seeds.swap_first h41) (Seeds.swap_first h110) (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h101)) h157)

theorem t12507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h79 : W79 m) (h90 : W90 m) (h101 : W101 m) (h110 : W110 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t12506 ctx m h0 h17 h20 h26 h33 h42 h90 h101 h110 h157)
    (fun h21 => ctx.cL1565 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h33 (Seeds.swap_last (Seeds.swap_first h90)) h110)
    (fun h22 => ctx.cL1566 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last h17) h22 h110 h90)
    (fun h23 => ctx.cL1567 (r1531 m) (Seeds.swap_first h90) h17 h79 h23 (Seeds.swap_first h7) (Seeds.swap_first h140))

theorem t12508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h90 : W90 m) (h101 : W101 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => ctx.cL1330 (r549 m) h109 (Seeds.swap_last h67) h90 (Seeds.swap_last h79) (Seeds.swap_first h63))
    (fun h110 => t12507 ctx m h0 h7 h17 h26 h33 h42 h79 h90 h101 h110 h140 h157)
    (fun h111 => ctx.cL25 (r63 m) h42 h26 h33 h101 (Seeds.swap_first h111))
    (fun h112 => ctx.cL1568 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) h112 h79 h90)
    (fun h113 => ctx.cL1569 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h113) h79 h90)

theorem t12509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h79 : W79 m) (h87 : W87 m) (h91 : W91 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL18 (r23 m) h18 h91 h140)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1334 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h87) h42 h91 (Seeds.swap_last h20))
    (fun h21 => ctx.cL1571 (r171 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h21) h91 h140)
    (fun h22 => ctx.cL414 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h87) h42 h91 h22)
    (fun h23 => ctx.cL1195 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h23) h91)

theorem t12510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h91 : W91 m) (h101 : W101 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1330 (r191 m) h84 h79 h91 h67 h101)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => ctx.cL1570 (r171 m) (Seeds.swap_last h7) h79 h86 h17 h91 h140)
    (fun h87 => t12509 ctx m h0 h7 h17 h33 h42 h79 h87 h91 h131 h140)
    (fun h88 => ctx.cL1569 (r2961 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last h63) (Seeds.swap_last h88) (Seeds.swap_last h67) h91)
    (fun h89 => ctx.cL1568 (r2961 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last h63) h89 (Seeds.swap_last h67) h91)

theorem t12511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h55 : W55 m) (h67 : W67 m) (h95 : W95 m) (h101 : W101 m) (h157 : W157 m) : False :=
  branch6 m
    (fun h36 => ctx.cL999 (r767 m) (Seeds.swap_first h36) h33 h26 h55 (Seeds.swap_last (Seeds.swap_first h42)) h157 (Seeds.swap_first h101))
    (fun h37 => ctx.cL1572 (r3696 m) (Seeds.swap_last (Seeds.swap_first h55)) h95 (Seeds.swap_first h17) (Seeds.swap_last h67) (Seeds.swap_last h37) h0)
    (fun h38 => ctx.cL1312 (r89 m) (Seeds.swap_last h42) h55 h33 h26 h38 (Seeds.swap_first h101))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL1311 (r89 m) (Seeds.swap_last h42) h55 h33 h26 h40 (Seeds.swap_first h101) (Seeds.swap_last h157))
    (fun h41 => ctx.cL1573 (r3696 m) (Seeds.swap_last (Seeds.swap_first h55)) h95 (Seeds.swap_first h17) (Seeds.swap_last h67) (Seeds.swap_first h41) h0)

theorem t12512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h56 : W56 m) (h67 : W67 m) (h79 : W79 m) (h95 : W95 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1574 (r397 m) h79 (Seeds.swap_last h7) h42 h95 h18 (Seeds.swap_last h56))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r605 m) h20 h56)
    (fun h21 => ctx.cL1575 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h56 h33 (Seeds.swap_last (Seeds.swap_first h95)) h67)
    (fun h22 => ctx.cL20 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) (Seeds.swap_last h22))
    (fun h23 => ctx.cL20 (r4339 m) (Seeds.swap_first h56) (Seeds.swap_first h23) (Seeds.swap_first h17))

theorem t12513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h79 : W79 m) (h95 : W95 m) (h101 : W101 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => t12511 ctx m h0 h17 h26 h33 h42 h55 h67 h95 h101 h157)
    (fun h56 => t12512 ctx m h0 h7 h17 h33 h42 h56 h67 h79 h95)
    (fun h57 => ctx.cL1576 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) h57 h95)
    (fun h58 => ctx.cL1577 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) h58 h95)
    (fun h59 => ctx.cL1 (r4201 m) h59 h95)

theorem t12514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h131 : W131 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch15 m
    (fun h90 => t12508 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h90 h101 h140 h157)
    (fun h91 => t12510 ctx m h0 h7 h17 h33 h42 h63 h67 h79 h91 h101 h131 h140)
    (fun h92 => ctx.cL833 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) h79 h92)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1513 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) h94)
    (fun h95 => t12513 ctx m h0 h7 h17 h26 h33 h42 h67 h79 h95 h101 h131 h157)

theorem t12515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => t12514 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h131 h140 h157)
    (fun h158 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h159 => ctx.cL18 (r320 m) (Seeds.swap_last h67) (Seeds.swap_last h79) (Seeds.swap_last h159))
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL329 (r63 m) h42 h26 h33 h161)

theorem t12516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h139))
    (fun h140 => t12515 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h131 h140)
    (fun h141 => ctx.cL1578 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_first h141))
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => ctx.cL1579 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 h7 (Seeds.swap_first h143))

theorem t12517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1563 (r566 m) (Seeds.swap_last h98) (Seeds.swap_last h79) (Seeds.swap_last h42) (Seeds.swap_last h67) (Seeds.swap_first h17) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h99 => ctx.cL0 (r2241 m) (Seeds.swap_last (Seeds.swap_first h67)) h99 (Seeds.swap_last h79))
    (fun h100 => ctx.cL18 (r2408 m) (Seeds.swap_first h63) h100 h17)
    (fun h101 => t12516 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h101 h120 h131)

theorem t12518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h72 : W72 m) (h104 : W104 m) (h111 : W111 m) (h120 : W120 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1583 (r223 m) (Seeds.swap_last h72) (Seeds.swap_last h20) h0 h17 h111 (Seeds.swap_first h33))
    (fun h21 => ctx.cL280 (r166 m) h72 h67 (Seeds.swap_first h21) (Seeds.swap_first h33))
    (fun h22 => ctx.cL1584 (r1 m) h0 h7 h22 h26 h72 h104 h120)
    (fun h23 => ctx.cL1585 (r1542 m) (Seeds.swap_last (Seeds.swap_first h72)) h23 h0 (Seeds.swap_first h120) h104 (Seeds.swap_last h26))

theorem t12519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h72 : W72 m) (h83 : W83 m) (h98 : W98 m) (h111 : W111 m) (h120 : W120 m) (h159 : W159 m) : False :=
  branch17 m
    (fun h102 => ctx.cL351 (r281 m) h67 h72 (Seeds.swap_first h63) h111 h98 (Seeds.swap_last h102))
    (fun h103 => ctx.cL806 (r1485 m) (Seeds.swap_first h72) h63 (Seeds.swap_last h83) h103 h98)
    (fun h104 => t12518 ctx m h0 h7 h17 h26 h33 h67 h72 h104 h111 h120)
    (fun h105 => ctx.cL18 (r2543 m) h105 h111 h83)
    (fun h106 => ctx.cL1586 (r63 m) h42 h26 h33 h106 (Seeds.swap_first h111) (Seeds.swap_first h159))
    (fun h107 => ctx.cL500 (r369 m) h26 h42 h107 h111 (Seeds.swap_first h159))

theorem t12520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h72 : W72 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h159 : W159 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => ctx.cL1 (r545 m) h98 h109)
    (fun h110 => ctx.cL1582 (r321 m) (Seeds.swap_last h67) h98 h110 (Seeds.swap_first h63) h72 (Seeds.swap_first h83))
    (fun h111 => t12519 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h72 h83 h98 h111 h120 h159)
    (fun h112 => ctx.cL639 (r280 m) h67 h72 (Seeds.swap_last h0) h112 (Seeds.swap_first h33) h17)
    (fun h113 => ctx.cL1137 (r280 m) h67 h72 (Seeds.swap_last h0) h113 (Seeds.swap_first h33) h17)

theorem t12521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h74 : W74 m) (h131 : W131 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h21 => ctx.cL1403 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h131 h33 h74)
    (fun h22 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h23 => ctx.cL1587 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last h17) (Seeds.swap_last h23) (Seeds.swap_last h74))

theorem t12522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h76 : W76 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1303 (r1 m) h0 h7 h20 h26 h76 h120)
    (fun h21 => ctx.cL1307 (r1 m) h0 h7 h21 h26 h63 h76 h120)
    (fun h22 => ctx.cL1588 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) h22 (Seeds.swap_last h76))
    (fun h23 => ctx.cL1 (r2041 m) h23 h76)

theorem t12523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h77 : W77 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1733 m) (Seeds.swap_last h63) h186)
    (fun h187 => ctx.cL1 (r1865 m) h181 h187)
    (fun h188 => ctx.cL1589 (r4620 m) (Seeds.swap_first h188) (Seeds.swap_last (Seeds.swap_first h77)) (Seeds.swap_last h63) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h189 => ctx.cL1590 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) h77 h98 h189 (Seeds.swap_first h83))
    (fun h190 => ctx.cL1 (r2811 m) (Seeds.swap_last h77) h190)
    (fun h191 => ctx.cL973 (r871 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h26) h191 (Seeds.swap_last h77))

theorem t12524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch12 m
    (fun h72 => t12520 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h72 h83 h98 h120 h159)
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => t12521 ctx m h0 h7 h17 h33 h74 h131)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => t12522 ctx m h0 h7 h17 h26 h33 h63 h76 h120 h131)
    (fun h77 => t12523 ctx m h0 h7 h26 h63 h67 h77 h83 h98 h120 h181)

theorem t12525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1731 m) (Seeds.swap_last h63) h180)
    (fun h181 => t12524 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h83 h98 h120 h131 h159 h181)
    (fun h182 => ctx.cL329 (r4017 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h182) (Seeds.swap_last h159) (Seeds.swap_first h120))
    (fun h183 => ctx.cL1 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_last h183))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3411 m) (Seeds.swap_last h83) h185)

theorem t12526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1581 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 (Seeds.swap_last h17) h157 (Seeds.swap_first h83))
    (fun h158 => ctx.cL20 (r411 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => t12525 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h83 h98 h120 h131 h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL329 (r63 m) h42 h26 h33 h161)

theorem t12527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => t12526 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h83 h98 h120 h131)
    (fun h99 => ctx.cL20 (r807 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_first h99))
    (fun h100 => ctx.cL20 (r4089 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))
    (fun h101 => ctx.cL1 (r3369 m) h83 h101)

theorem t12528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t12517 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h79 h120 h131)
    (fun h80 => ctx.cL1580 (r126 m) h7 h0 h17 h63 h80 h42 (Seeds.swap_last h131))
    (fun h81 => ctx.cL1352 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h17 h0 h42 h26)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => t12527 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h83 h120 h131)

theorem t12529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1081 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) h66)
    (fun h67 => t12528 ctx m h0 h7 h17 h26 h33 h42 h63 h67 h120 h131)
    (fun h68 => ctx.cL20 (r4015 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL1 (r2689 m) (Seeds.swap_last h71) (Seeds.swap_last h131))

theorem t12530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => t12505 ctx m h0 h7 h17 h26 h31 h42 h63 h120 h131)
    (fun h32 => ctx.cL1373 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h17 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h32))
    (fun h33 => t12529 ctx m h0 h7 h17 h26 h33 h42 h63 h120 h131)
    (fun h34 => ctx.cL1411 (r62 m) h42 h26 h7 h34 (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_first h131))
    (fun h35 => ctx.cL1 (r2665 m) (Seeds.swap_last h35) h131)

theorem t12531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1372 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h17) (Seeds.swap_first h26) (Seeds.swap_last h63))
    (fun h128 => ctx.cL1273 (r126 m) h7 h0 h17 h63 h26 (Seeds.swap_last (Seeds.swap_first h120)) h128)
    (fun h129 => t12495 ctx m h0 h7 h17 h26 h42 h63 h120 h129)
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => t12530 ctx m h0 h7 h17 h26 h42 h63 h120 h131)

theorem t12532 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h158 : W158 m) (h176 : W176 m) (h204 : W204 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1592 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h101 h176 h54)
    (fun h55 => ctx.cL1593 (r3436 m) (Seeds.swap_last h101) (Seeds.swap_first h204) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h176) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h55)))
    (fun h56 => ctx.cL1594 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h158) h176 (Seeds.swap_first h26) h31 h56)
    (fun h57 => ctx.cL25 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h45) h57)
    (fun h58 => ctx.cL1 (r1421 m) (Seeds.swap_last h58) (Seeds.swap_last h176))
    (fun h59 => ctx.cL1595 (r4949 m) (Seeds.swap_last (Seeds.swap_first h59)) (Seeds.swap_last (Seeds.swap_first h176)) (Seeds.swap_last (Seeds.swap_first h204)) (Seeds.swap_last h45) (Seeds.swap_last h31))

theorem t12533 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h45 : W45 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h179 : W179 m) (h204 : W204 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1262 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h45) (Seeds.swap_first h150) (Seeds.swap_last h179))
    (fun h151 => ctx.cL1596 (r3827 m) (Seeds.swap_last (Seeds.swap_first h151)) h179 (Seeds.swap_first h143) (Seeds.swap_first h131) (Seeds.swap_first h204) (Seeds.swap_last h120))
    (fun h152 => ctx.cL1597 (r873 m) h120 h131 h143 h152 h204)
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1597 (r1593 m) (Seeds.swap_first h120) (Seeds.swap_last h131) (Seeds.swap_last h143) h154 h204)
    (fun h155 => ctx.cL1 (r4235 m) h155 h179)

theorem t12534 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) (h204 : W204 m) : False :=
  branch29 m
    (fun h174 => ctx.cL1 (r1157 m) (Seeds.swap_last h45) h174)
    (fun h175 => ctx.cL342 (r3813 m) (Seeds.swap_first h175) (Seeds.swap_first h143) (Seeds.swap_first h131) (Seeds.swap_last h120))
    (fun h176 => t12532 ctx m h7 h17 h26 h31 h45 h79 h101 h158 h176 h204)
    (fun h177 => ctx.cL1 (r3395 m) h143 h177)
    (fun h178 => ctx.cL1141 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h101 h178 (Seeds.swap_first h204) h31)
    (fun h179 => t12533 ctx m h7 h17 h45 h79 h120 h131 h143 h179 h204)

theorem t12535 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h158 : W158 m) (h205 : W205 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r443 m) (Seeds.swap_last h79) h114)
    (fun h115 => ctx.cL1598 (r4097 m) (Seeds.swap_first h101) (Seeds.swap_first h115) (Seeds.swap_first h205) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h116 => ctx.cL1599 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h116 h205 h31)
    (fun h117 => ctx.cL1 (r3377 m) h101 h117)
    (fun h118 => ctx.cL1600 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h118 h205 h31)
    (fun h119 => ctx.cL1601 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h26) h31 (Seeds.swap_last h119) (Seeds.swap_first h205))

theorem t12536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h158 : W158 m) (h209 : W209 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL573 (r371 m) h26 h38 (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h209)))
    (fun h39 => ctx.cL1602 (r1285 m) (Seeds.swap_last h158) (Seeds.swap_last h45) (Seeds.swap_first h31) h39 (Seeds.swap_last h209))
    (fun h40 => ctx.cL18 (r3784 m) (Seeds.swap_first h158) h209 (Seeds.swap_last h40))
    (fun h41 => ctx.cL1603 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h26) h31 (Seeds.swap_last h41) (Seeds.swap_last h209))

theorem t12537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch34 m
    (fun h204 => t12534 ctx m h7 h17 h26 h31 h45 h79 h101 h120 h131 h143 h158 h204)
    (fun h205 => t12535 ctx m h26 h31 h45 h63 h66 h79 h101 h158 h205)
    (fun h206 => ctx.cL1432 (r873 m) h120 h131 h143 h206)
    (fun h207 => ctx.cL1 (r3437 m) (Seeds.swap_last h101) h207)
    (fun h208 => ctx.cL1432 (r897 m) (Seeds.swap_last h120) h143 h131 h208)
    (fun h209 => t12536 ctx m h0 h26 h31 h45 h158 h209)

theorem t12538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2367 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 h120 (Seeds.swap_first h143))
    (fun h157 => ctx.cL329 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h131))
    (fun h158 => t12537 ctx m h0 h7 h17 h26 h31 h45 h63 h66 h79 h101 h120 h131 h143 h158)
    (fun h159 => ctx.cL0 (r2673 m) h131 (Seeds.swap_last h159) (Seeds.swap_first h143))
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL1 (r3393 m) h143 h161)

theorem t12539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1081 (r1279 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h141 => ctx.cL1412 (r126 m) h7 h0 h63 h45 h31 h141)
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => t12538 ctx m h0 h7 h17 h26 h31 h45 h63 h66 h79 h101 h120 h131 h143)

theorem t12540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1591 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h0 (Seeds.swap_first h127) h45 (Seeds.swap_last h26))
    (fun h128 => ctx.cL20 (r157 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL20 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last h31))
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => t12539 ctx m h0 h7 h17 h26 h31 h45 h63 h66 h79 h101 h120 h131)

theorem t12541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL715 (r26 m) (Seeds.swap_last h0) h31 h26 h17 h7 h98)
    (fun h99 => ctx.cL20 (r2235 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45)
    (fun h100 => ctx.cL329 (r1479 m) (Seeds.swap_first h66) h63 h79 h100)
    (fun h101 => t12540 ctx m h0 h7 h17 h26 h31 h45 h63 h66 h79 h101 h120)

theorem t12542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => t12541 ctx m h0 h7 h17 h26 h31 h45 h63 h66 h79 h120)
    (fun h80 => ctx.cL1418 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 (Seeds.swap_first h17) h7 h80)
    (fun h81 => ctx.cL20 (r1923 m) h17 (Seeds.swap_last h81) (Seeds.swap_last h45))
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => ctx.cL1419 (r26 m) (Seeds.swap_last h0) h31 h26 h17 h45 (Seeds.swap_first h83))

theorem t12543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => t12542 ctx m h0 h7 h17 h26 h31 h45 h63 h66 h120)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL1420 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h68) (Seeds.swap_first h63) (Seeds.swap_first h17) h7)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL1401 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h120) (Seeds.swap_first h17) h7)

theorem t12544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t12543 ctx m h0 h7 h17 h26 h31 h45 h63 h120)
    (fun h32 => ctx.cL1421 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last h120) h32 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h33 => ctx.cL1422 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last h17) h45 h120 (Seeds.swap_first h63))
    (fun h34 => ctx.cL1423 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h0)) h120 (Seeds.swap_first h63))
    (fun h35 => ctx.cL1424 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h35 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t12545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => t12531 ctx m h0 h7 h17 h26 h42 h63 h120)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL0 (r1449 m) (Seeds.swap_first h7) h17 h44)
    (fun h45 => t12544 ctx m h0 h7 h17 h26 h45 h63 h120)
    (fun h46 => ctx.cL1297 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 h17 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t12546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.ct12188 m h0 h7 h14 h26 h63 h120)
    (fun h15 => ctx.ct12311 m h0 h7 h15 h26 h63 h120)
    (fun h16 => ctx.ct12440 m h0 h7 h16 h26 h63 h120)
    (fun h17 => t12545 ctx m h0 h7 h17 h26 h63 h120)

theorem K61 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) : False :=
  t12546 ctx m h0 h7 h26 h63 h120

theorem t12547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h82 : W82 m) (h96 : W96 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL911 (r912 m) (Seeds.swap_last h15) h128 h139 (Seeds.swap_first h7) h25 h82)
    (fun h26 => ctx.cL1466 m h0 h7 h26 h47 h121 h181)
    (fun h27 => ctx.cL1198 m h0 h7 h27 h47 h65)
    (fun h28 => K61 ctx (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h47) (Seeds.swap_first h96) h33)
    (fun h29 => ctx.cL1305 m h0 h7 h29 h128 h139)

theorem t12548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h68 : W68 m) (h82 : W82 m) (h96 : W96 m) (h128 : W128 m) (h139 : W139 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => K61 ctx (r896 m) (Seeds.swap_last h120) h139 h128 (Seeds.swap_first h159) h181)
    (fun h121 => t12547 ctx m h0 h7 h15 h33 h47 h65 h82 h96 h121 h128 h139 h159 h181)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL1055 m h0 h7 h47 h123 h128)
    (fun h124 => ctx.cL1571 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h128 h124 (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h125 => ctx.cL179 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h47)) h125 (Seeds.swap_first h68))

theorem t12549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h68 : W68 m) (h82 : W82 m) (h96 : W96 m) (h128 : W128 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL380 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h68) (Seeds.swap_last h180))
    (fun h181 => t12548 ctx m h0 h7 h15 h33 h47 h65 h68 h82 h96 h128 h139 h159 h181)
    (fun h182 => ctx.cL1528 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h183 => ctx.cL20 (r1232 m) h128 (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => ctx.cL1446 (r852 m) h15 (Seeds.swap_first h0) h139 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h184))
    (fun h185 => Seeds.unit6 (r1166 m) (Seeds.swap_last h139) (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t12550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h68 : W68 m) (h82 : W82 m) (h128 : W128 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t12549 ctx m h0 h7 h15 h33 h47 h65 h68 h82 h96 h128 h139 h159)
    (fun h97 => ctx.cL337 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last h139) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h97) (Seeds.swap_last h65))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL1298 (r126 m) h7 h0 h82 (Seeds.swap_first h99) h128)
    (fun h100 => ctx.cL970 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h100)) h128)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t12551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h68 : W68 m) (h82 : W82 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => t12550 ctx m h0 h7 h15 h33 h47 h65 h68 h82 h128 h139 h159)
    (fun h160 => ctx.cL22 (r912 m) (Seeds.swap_last h15) h128 h139 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t12552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h47 : W47 m) (h65 : W65 m) (h68 : W68 m) (h82 : W82 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1571 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h31) (Seeds.swap_first h47) h65)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t12551 ctx m h0 h7 h15 h33 h47 h65 h68 h82 h128 h139)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL1325 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t12553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h47 : W47 m) (h68 : W68 m) (h82 : W82 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL475 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_first h68) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h47) h61 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL821 (r126 m) h7 h0 h63 h47 h128)
    (fun h64 => ctx.cL1325 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 h68)
    (fun h65 => t12552 ctx m h0 h7 h15 h47 h65 h68 h82 h128 h139)

theorem t12554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h47 : W47 m) (h82 : W82 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t12553 ctx m h0 h7 h15 h47 h68 h82 h128 h139)
    (fun h69 => ctx.cL1432 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_first h128) h0 (Seeds.swap_first h47))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t12555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h47 : W47 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five13 (r3782 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => ctx.cL20 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => t12554 ctx m h0 h7 h15 h47 h82 h128 h139)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t12556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h47 : W47 m) (h128 : W128 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t12555 ctx m h0 h7 h15 h47 h128 h139)
    (fun h140 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h141 => ctx.cL163 m h0 h7 h47 h128 h141)
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t12557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t12556 ctx m h0 h7 h15 h47 h128)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L1671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h128 : W128 m) : False :=
  t12557 ctx m h0 h7 h47 h128

theorem t12558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h29 : W29 m) (h44 : W44 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => L1671 ctx (r1112 m) h122 h138 (Seeds.swap_first h44) (Seeds.swap_first h62))
    (fun h139 => ctx.cL342 (r3036 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h0))
    (fun h140 => ctx.cL1444 (r4086 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h13) (Seeds.swap_first h122) h0)
    (fun h141 => Seeds.unit0 (r1812 m) h11 (Seeds.swap_last h141))
    (fun h142 => ctx.cL15 (r1826 m) (Seeds.swap_last h11) (Seeds.swap_last h142) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h143 => ctx.cL756 (r132 m) h13 h0 h11 h44 h29 (Seeds.swap_last (Seeds.swap_first h143)))

theorem t12559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h29 : W29 m) (h44 : W44 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1562 (r1500 m) (Seeds.swap_first h78) h11 h0 (Seeds.swap_last h44) (Seeds.swap_first h29))
    (fun h79 => ctx.cL342 (r2916 m) (Seeds.swap_first h79) (Seeds.swap_first h11) (Seeds.swap_first h29) h0)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => ctx.cL922 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h44) (Seeds.swap_last h82) (Seeds.swap_first h13))
    (fun h83 => t12558 ctx m h0 h11 h13 h29 h44 h62 h83 h122)

theorem t12560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h62 : W62 m) (h82 : W82 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => L1671 ctx (r1136 m) (Seeds.swap_last h122) h156 (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h157 => ctx.cL342 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit66 (r27 m) h82 h158 (Seeds.swap_last h122) h11)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL15 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_last h160) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h161 => ctx.cL499 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) h161 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h31) h15)

theorem t12561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1562 (r1500 m) (Seeds.swap_first h78) h11 h0 (Seeds.swap_last h44) (Seeds.swap_first h29))
    (fun h79 => ctx.cL342 (r2916 m) (Seeds.swap_first h79) (Seeds.swap_first h11) (Seeds.swap_first h29) h0)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => t12560 ctx m h0 h11 h15 h29 h31 h44 h62 h82 h122)
    (fun h83 => ctx.cL499 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_first h11) h83 h0 (Seeds.swap_first h15) h31)

theorem t12562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12561 ctx m h0 h11 h15 h29 h31 h44 h62 h122)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.five0 (r1758 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h29))
    (fun h34 => ctx.cL1424 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h35 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t12563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h44 : W44 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t12559 ctx m h0 h11 h13 h29 h44 h62 h122)
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t12562 ctx m h0 h11 h15 h29 h44 h62 h122)
    (fun h16 => ctx.cL1424 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h11) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h17 => ctx.cL20 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_first h11))

theorem t12564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h44 : W44 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => ctx.cL329 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h11) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h121 => ctx.cL329 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h122 => t12563 ctx m h0 h11 h29 h44 h62 h122)
    (fun h123 => Seeds.unit6 (r1728 m) (Seeds.swap_last h123) h11 h29)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t12565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h44 : W44 m) : False :=
  branch10 m
    (fun h60 => ctx.cL329 (r1494 m) (Seeds.swap_last (Seeds.swap_first h60)) h11 h0 (Seeds.swap_first h29))
    (fun h61 => ctx.cL329 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_first h11))
    (fun h62 => t12564 ctx m h0 h11 h29 h44 h62)
    (fun h63 => Seeds.unit6 (r1734 m) (Seeds.swap_last h63) (Seeds.swap_last h11) (Seeds.swap_last h29))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h44 : W44 m) : False :=
  t12565 ctx m h0 h11 h29 h44

theorem t12566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h101 : W101 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))
    (fun h183 => Seeds.five13 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => L1702 ctx (r1808 m) h64 h80 h184 (Seeds.swap_first h138))
    (fun h185 => ctx.cL93 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h7)) h138 (Seeds.swap_first h43))

theorem t12567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL584 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h138) (Seeds.swap_first h96) h0)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL1054 m h0 h7 h16 h43 h99 h138)
    (fun h100 => ctx.cL1424 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h27 h43 h100)
    (fun h101 => t12566 ctx m h0 h7 h27 h43 h64 h80 h101 h125 h138)

theorem t12568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => ctx.cL20 (r432 m) (Seeds.swap_last h43) h78 h138)
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t12567 ctx m h0 h7 h16 h27 h43 h64 h80 h125 h138)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL70 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_first h138) h0 (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h83 => ctx.cL305 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h138) (Seeds.swap_last h16))

theorem t12569 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL278 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) h127 (Seeds.swap_first h7) h64 (Seeds.swap_first h43))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL584 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h43 (Seeds.swap_first h129) h64)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => L1702 ctx (r902 m) h138 (Seeds.swap_first h125) (Seeds.swap_first h131) (Seeds.swap_first h0))

theorem t12570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL806 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h64)) h43 h7)
    (fun h32 => t12569 ctx m h0 h7 h17 h27 h32 h43 h64 h125 h138)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL93 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 (Seeds.swap_last h34) h7 (Seeds.swap_first h43) h138)
    (fun h35 => L1702 ctx (r2 m) h0 h17 h35 h43)

theorem t12571 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL20 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h13) (Seeds.swap_first h43))
    (fun h14 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t12568 ctx m h0 h7 h16 h27 h43 h64 h125 h138)
    (fun h17 => t12570 ctx m h0 h7 h17 h27 h43 h64 h125 h138)

theorem t12572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL70 (r902 m) h138 h121 (Seeds.swap_first h0) (Seeds.swap_first h43) (Seeds.swap_last h64))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL136 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_first h138) h0 (Seeds.swap_first h43))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => t12571 ctx m h0 h7 h27 h43 h64 h125 h138)

theorem t12573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h64 : W64 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL136 m h0 h7 h25 h43 h64 h138)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t12572 ctx m h0 h7 h27 h43 h64 h138)
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => ctx.cL70 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h29) (Seeds.swap_first h64) h138 (Seeds.swap_last h0))

theorem t12574 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h10 : W10 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL46 (r24 m) (Seeds.swap_last h0) h25 h32 h10 h17 h80 h127)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL584 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_first h64) (Seeds.swap_first h34) h138)
    (fun h35 => L1702 ctx (r2 m) h0 h17 h35 h43)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨K61 ctx, L1671 ctx, L1702 ctx, t12573 ctx, t12574 ctx⟩

end SevenDirections.Checked.B162
