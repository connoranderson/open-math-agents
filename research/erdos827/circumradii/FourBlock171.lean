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

/-! Conditional deductions for the seven-point chord proof, block 172. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B171

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL180 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W46 m → W138 m → False
  cL250 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W80 m → W124 m → W143 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL426 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W47 m → W141 m → False
  cL471 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W79 m → W101 m → False
  cL489 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W185 m → False
  cL693 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W70 m → W83 m → False
  cL695 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W120 m → W131 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL839 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W65 m → W124 m → False
  cL918 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W158 m → False
  cL765 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W127 m → W159 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL1036 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W143 m → W184 m → False
  cL958 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W81 m → W126 m → W139 m → False
  cL932 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W61 m → W124 m → False
  cL840 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W65 m → W124 m → False
  cL788 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W139 m → False
  cL994 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W125 m → W127 m → W141 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1204 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W79 m → False
  cL1238 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W98 m → W120 m → False
  cL1074 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W100 m → W120 m → False
  cL1079 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W65 m → W120 m → W143 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1490 : ∀ m : Model G, W0 m → W8 m → W138 m → W156 m → W185 m → False
  cL1469 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W127 m → False
  cL1541 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W121 m → False
  cL1440 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W101 m → False
  cL1361 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W121 m → W141 m → False
  cL1382 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W127 m → W181 m → False
  cL1408 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W121 m → W139 m → False
  cL1447 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W143 m → W159 m → False
  cL1444 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W157 m → W181 m → False
  cL1396 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W66 m → W129 m → False
  cL1426 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W120 m → W180 m → False
  cL1357 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W120 m → W184 m → False
  cL1502 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W161 m → W181 m → False
  cL1274 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W124 m → W185 m → False
  cL1251 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W122 m → W131 m → False
  cL1514 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W66 m → W129 m → W138 m → False
  cL1275 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W65 m → W69 m → W127 m → False
  cL1378 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W121 m → W141 m → False
  cL1379 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W125 m → W141 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1643 : ∀ m : Model G, W0 m → W7 m → W16 m → W138 m → W157 m → False
  cL1664 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W81 m → False
  cL1626 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W180 m → False
  cL1660 : ∀ m : Model G, W0 m → W7 m → W27 m → W79 m → W185 m → False
  cL1763 : ∀ m : Model G, W0 m → W7 m → W28 m → W142 m → W161 m → False
  cL1740 : ∀ m : Model G, W0 m → W7 m → W43 m → W67 m → W129 m → False
  cL1703 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W140 m → False
  cL1661 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W157 m → False
  cL1710 : ∀ m : Model G, W0 m → W8 m → W16 m → W98 m → W185 m → False
  cL1638 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W156 m → False
  cL1649 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W120 m → False
  cL1722 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → False
  cL1666 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W160 m → False
  cL1723 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W69 m → W127 m → False
  cL1749 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W71 m → W120 m → False
  cL1810 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W120 m → False
  cL1714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W67 m → W131 m → False
  cL1647 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → False
  cL1696 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W127 m → False
  cL1653 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → False
  cL1622 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → False
  cL1805 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → W65 m → False
  cL1760 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W63 m → W99 m → False
  cL1758 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W96 m → W127 m → False
  cL1655 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W63 m → W182 m → False
  cL1739 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W126 m → False
  cL1690 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W82 m → W127 m → False
  cL1688 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W143 m → False
  cL1741 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W122 m → W127 m → False
  cL1798 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W141 m → W183 m → False
  cL1735 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W120 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1773 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W120 m → W130 m → False
  cL1780 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W125 m → W185 m → False
  cL1755 : ∀ m : Model G, W0 m → W7 m → W26 m → W81 m → W100 m → W121 m → False
  cL1795 : ∀ m : Model G, W0 m → W7 m → W26 m → W98 m → W120 m → W156 m → False
  cL1734 : ∀ m : Model G, W0 m → W7 m → W26 m → W99 m → W125 m → W185 m → False
  cL1736 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W185 m → False
  cL1686 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W101 m → W141 m → False
  cL1778 : ∀ m : Model G, W0 m → W7 m → W27 m → W67 m → W131 m → W159 m → False
  cL1719 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W97 m → W140 m → False
  cL1677 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W67 m → W80 m → False
  cL1618 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W69 m → W120 m → False
  cL1636 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W142 m → False
  cL1733 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W79 m → W120 m → False
  cL1804 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W120 m → W143 m → False
  cL1678 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W67 m → W131 m → False
  cL1650 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W143 m → False
  cL1813 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W156 m → False
  cL1623 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W98 m → W120 m → False
  cL1682 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W183 m → False
  cL1667 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W120 m → W128 m → False
  cL1787 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W120 m → W140 m → False
  cL1668 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W101 m → W141 m → False
  cL1812 : ∀ m : Model G, W0 m → W7 m → W28 m → W81 m → W120 m → W182 m → False
  cL1627 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W160 m → False
  cL1670 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W183 m → False

theorem t13160 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h71 : W71 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL881 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h120) (Seeds.swap_last h26))
    (fun h15 => ctx.cL1660 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h7) h26)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L1773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h71 : W71 m) (h120 : W120 m) (h130 : W130 m) : False :=
  t13160 ctx m h0 h7 h26 h71 h120 h130

theorem t13161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL788 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h79))
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h125 : W125 m) (h185 : W185 m) : False :=
  t13161 ctx m h0 h7 h26 h79 h125 h185

theorem t13162 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h81 : W81 m) (h100 : W100 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL197 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h81) (Seeds.swap_last h0))

theorem L1755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h81 : W81 m) (h100 : W100 m) (h121 : W121 m) : False :=
  t13162 ctx m h0 h7 h26 h81 h100 h121

theorem t13163 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h79 : W79 m) (h98 : W98 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1204 m h0 h7 h14 h26 h47 h79)
    (fun h15 => ctx.cL1749 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h156) (Seeds.swap_last h15) (Seeds.swap_first h26))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t13164 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t13163 ctx m h0 h7 h26 h34 h47 h79 h98 h156)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL994 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h7) (Seeds.swap_last h120) (Seeds.swap_first h26))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t13165 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h98 : W98 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL1643 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) h156 h34 (Seeds.swap_first h0))
    (fun h140 => t13164 ctx m h0 h7 h26 h34 h47 h98 h120 h140 h156)
    (fun h141 => ctx.cL426 m h0 h7 h26 h34 h47 h141)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t13166 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h98 : W98 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL1622 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h120) (Seeds.swap_last h0))
    (fun h46 => ctx.cL1122 m h0 h7 h46 h98 h120)
    (fun h47 => t13165 ctx m h0 h7 h26 h34 h47 h98 h120 h156)

theorem t13167 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h98 : W98 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1469 (r26 m) (Seeds.swap_last h0) h31 h26 h7 h98 h120)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => t13166 ctx m h0 h7 h26 h34 h98 h120 h156)
    (fun h35 => ctx.cL1238 m h0 h7 h26 h35 h98 h120)

theorem L1795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h98 : W98 m) (h120 : W120 m) (h156 : W156 m) : False :=
  t13167 ctx m h0 h7 h26 h98 h120 h156

theorem t13168 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h99 : W99 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL839 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h185) h99 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L1734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h99 : W99 m) (h125 : W125 m) (h185 : W185 m) : False :=
  t13168 ctx m h0 h7 h26 h99 h125 h185

theorem t13169 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h100 : W100 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL840 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h100 : W100 m) (h125 : W125 m) (h185 : W185 m) : False :=
  t13169 ctx m h0 h7 h26 h100 h125 h185

theorem t13170 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h101 : W101 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1638 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h27) h101)
    (fun h15 => ctx.cL1722 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h16 => ctx.cL1440 m h0 h7 h16 h27 h65 h101)
    (fun h17 => ctx.cL1723 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h27))

theorem t13171 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h101 : W101 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t13170 ctx m h0 h7 h27 h65 h101 h120 h141)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cK74 m h0 h7 h27 h65 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h101 : W101 m) (h141 : W141 m) : False :=
  t13171 ctx m h0 h7 h27 h65 h101 h141

theorem t13172 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1739 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h120 h131 h67)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL1251 m h0 h7 h15 h27 h32 h122 h131)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL65 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 h131 h67)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t13173 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => t13172 ctx m h0 h7 h15 h27 h32 h67 h131 h159)
    (fun h16 => ctx.cL1714 m h0 h7 h16 h27 h67 h131)
    (fun h17 => ctx.cK61 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h131))

theorem t13174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL243 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h83) (Seeds.swap_first h27) (Seeds.swap_first h120))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL180 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_last h122) h159 h131 (Seeds.swap_first h67))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL65 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 h131 h67)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t13175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h98 : W98 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1379 m) h159 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t13174 ctx m h0 h7 h27 h34 h67 h83 h98 h131 h159)

theorem t13176 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL958 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h159 h67 h97)
    (fun h98 => t13175 ctx m h0 h7 h27 h34 h67 h98 h131 h159)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit52 (r3432 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t13173 ctx m h0 h7 h27 h32 h67 h131 h159)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t13176 ctx m h0 h7 h27 h34 h67 h131 h159)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  t13177 ctx m h0 h7 h27 h67 h131 h159

theorem t13178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h97 : W97 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1735 (r126 m) h7 h0 h61 h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h183))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.five21 (r1232 m) h140 h124 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h125 => ctx.cL408 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h97) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t13179 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h97 : W97 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => ctx.cL143 (r420 m) h97 (Seeds.swap_first h27) (Seeds.swap_last h7) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h181 => ctx.cL20 (r1970 m) (Seeds.swap_last h70) (Seeds.swap_last h181) (Seeds.swap_last h97))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t13178 ctx m h0 h7 h27 h61 h70 h97 h140 h183)
    (fun h184 => Seeds.unit60 (r602 m) h27 h140 h184)
    (fun h185 => ctx.cL243 m h0 h7 h27 h70 h185)

theorem t13180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h97 : W97 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13179 ctx m h0 h7 h27 h61 h70 h97 h140)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL20 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h65 => ctx.cL408 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h70))

theorem L1719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h97 : W97 m) (h140 : W140 m) : False :=
  t13180 ctx m h0 h7 h27 h70 h97 h140

theorem t13181 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h80 : W80 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h98 => ctx.cL20 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => ctx.cL1696 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last h42) (Seeds.swap_last h67) (Seeds.swap_first h34) (Seeds.swap_last h7))

theorem t13182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h80 : W80 m) : False :=
  branch7 m
    (fun h42 => t13181 ctx m h7 h28 h34 h42 h67 h80)
    (fun h43 => ctx.cL1643 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem L1677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h80 : W80 m) : False :=
  t13182 ctx m h0 h7 h28 h34 h67 h80

theorem t13183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h69 : W69 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL601 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last h0) (Seeds.swap_first h120) h35 (Seeds.swap_last (Seeds.swap_first h28)))

theorem L1618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h69 : W69 m) (h120 : W120 m) : False :=
  t13183 ctx m h0 h7 h28 h35 h69 h120

theorem t13184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h70 : W70 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1541 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h44))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL1408 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h44) (Seeds.swap_first h142) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h159 => ctx.cL1021 m h0 h7 h28 h35 h129 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL1763 m h0 h7 h28 h142 h161)

theorem t13185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1396 m h0 h7 h28 h44 h66 h129)
    (fun h67 => ctx.cL1444 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) (Seeds.swap_first h142) h7)
    (fun h68 => ctx.cL329 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t13184 ctx m h0 h7 h28 h35 h44 h70 h129 h142)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t13186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t13185 ctx m h0 h7 h28 h35 h44 h129 h142)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL14 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h142))
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L1636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h129 : W129 m) (h142 : W142 m) : False :=
  t13186 ctx m h0 h7 h28 h35 h129 h142

theorem t13187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1275 (r170 m) (Seeds.swap_last h7) h79 h63 h0 h46 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL617 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h46) h0 (Seeds.swap_last (Seeds.swap_first h120)))

theorem L1733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h79 : W79 m) (h120 : W120 m) : False :=
  t13187 ctx m h0 h7 h28 h46 h79 h120

theorem t13188 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1274 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 h80 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h46))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1079 m h0 h7 h15 h28 h65 h120 h143)

theorem t13189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1649 m h0 h7 h14 h28 h46 h120)
    (fun h15 => t13188 ctx m h0 h7 h15 h28 h46 h80 h120 h143)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL1248 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t13190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L1733 ctx m h0 h7 h28 h46 h79 h120)
    (fun h80 => t13189 ctx m h0 h7 h28 h46 h80 h120 h143)
    (fun h81 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem L1804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h120 : W120 m) (h143 : W143 m) : False :=
  t13190 ctx m h0 h7 h28 h46 h120 h143

theorem t13191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => ctx.cL250 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) h120 h28 h67 (Seeds.swap_last h65))
    (fun h121 => ctx.cL693 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h65)) h67 h121 (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL190 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) h124 h67 (Seeds.swap_last h65))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t13192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL1688 (r126 m) h7 h0 h17 h42 h97 (Seeds.swap_last h131))
    (fun h98 => ctx.cL1361 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h98) (Seeds.swap_first h65))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cK69 (r782 m) (Seeds.swap_first h42) h28 h33 (Seeds.swap_first h159) (Seeds.swap_first h100))
    (fun h101 => Seeds.unit74 (r692 m) (Seeds.swap_first h28) h33 h101 (Seeds.swap_last (Seeds.swap_first h131)))

theorem t13193 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL624 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h34) h17 (Seeds.swap_first h120) (Seeds.swap_last h159))
    (fun h121 => Seeds.six17 (r2480 m) (Seeds.swap_first h121) (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL1447 (r3768 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)) h124 h7)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t13194 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cK61 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h131))
    (fun h33 => t13192 ctx m h0 h7 h17 h28 h33 h42 h65 h67 h131 h159)
    (fun h34 => t13193 ctx m h0 h7 h17 h28 h34 h42 h65 h67 h131 h159)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t13195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => ctx.cL331 (r1020 m) h156 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h17)) h65 (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL1655 (r126 m) h7 h0 h17 h67 h28 (Seeds.swap_last h158))
    (fun h159 => t13194 ctx m h0 h7 h17 h28 h42 h65 h67 h131 h159)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL1760 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h17)) h161 (Seeds.swap_first h131))

theorem t13196 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => t13195 ctx m h0 h7 h17 h28 h42 h65 h67 h131)
    (fun h43 => ctx.cL1643 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h44 => ctx.cL209 m h0 h7 h28 h44 h65 h67)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL667 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h67) (Seeds.swap_first h46) (Seeds.swap_first h0) h28)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t13197 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => t13191 ctx m h0 h7 h15 h28 h65 h67 h131)
    (fun h16 => ctx.cL1653 m h0 h7 h16 h28 h65 h67)
    (fun h17 => t13196 ctx m h0 h7 h17 h28 h65 h67 h131)

theorem L1678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h131 : W131 m) : False :=
  t13197 ctx m h0 h7 h28 h65 h67 h131

theorem t13198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL932 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h143) h180 h17 h42)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL1502 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL1036 m h0 h7 h28 h120 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t13199 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1378 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) h0 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h80 => ctx.cK61 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h42) (Seeds.swap_first h7))
    (fun h81 => t13198 ctx m h0 h7 h17 h28 h42 h65 h81 h120 h143)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t13200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1378 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) h0 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h80 => ctx.cL1735 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_first h65) h143 (Seeds.swap_last h120))
    (fun h81 => ctx.cL1810 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t13201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t13199 ctx m h0 h7 h17 h28 h42 h65 h120 h143)
    (fun h43 => t13200 ctx m h0 h7 h17 h28 h43 h65 h120 h143)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => L1804 ctx m h0 h7 h28 h46 h120 h143)
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t13202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => ctx.cL1079 m h0 h7 h15 h28 h65 h120 h143)
    (fun h16 => ctx.cL327 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) (Seeds.swap_last h0) h16)
    (fun h17 => t13201 ctx m h0 h7 h17 h28 h65 h120 h143)

theorem L1650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  t13202 ctx m h0 h7 h28 h65 h120 h143

theorem t13203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL481 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL1702 (r1022 m) h156 (Seeds.swap_first h124) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h130 : W130 m) (h156 : W156 m) : False :=
  t13203 ctx m h0 h7 h28 h65 h130 h156

theorem t13204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1622 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_first h120) (Seeds.swap_last h7))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL643 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) (Seeds.swap_first h69))

theorem L1623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) : False :=
  t13204 ctx m h0 h7 h28 h69 h98 h120

theorem t13205 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1696 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h120) (Seeds.swap_last h70) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL1647 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h120) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => L1804 ctx (r126 m) h7 h0 h63 h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h131))

theorem t13206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13205 ctx m h0 h7 h28 h63 h70 h120 h183)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem L1682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h120 : W120 m) (h183 : W183 m) : False :=
  t13206 ctx m h0 h7 h28 h70 h120 h183

theorem t13207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL765 (r170 m) (Seeds.swap_last h7) h79 h63 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)) h128)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1798 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h0 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h128))

theorem L1667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h128 : W128 m) : False :=
  t13207 ctx m h0 h7 h28 h79 h120 h128

theorem t13208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1666 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_first h79))
    (fun h128 => L1667 ctx m h0 h7 h28 h79 h120 h128)
    (fun h129 => ctx.cK61 (r1718 m) h129 (Seeds.swap_first h120) h181 h140 (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h130 => ctx.cL1626 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h140)) h130)
    (fun h131 => ctx.cL399 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h120)) h28)

theorem t13209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1426 m h0 h7 h28 h79 h120 h180)
    (fun h181 => t13208 ctx m h0 h7 h17 h28 h42 h79 h120 h140 h156 h181)
    (fun h182 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.five0 (r272 m) h79 h42 h183 (Seeds.swap_first h156))
    (fun h184 => ctx.cL1357 m h0 h7 h28 h79 h120 h184)
    (fun h185 => ctx.cL1710 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h28)) h0)

theorem t13210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => t13209 ctx m h0 h7 h17 h28 h42 h79 h120 h140 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => ctx.cL1758 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h120) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h160 => ctx.cL695 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 (Seeds.swap_last h63) (Seeds.swap_last h28) h160)
    (fun h161 => ctx.cL1382 (r170 m) (Seeds.swap_last h7) h79 h63 h42 (Seeds.swap_last (Seeds.swap_first h120)) h161)

theorem t13211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13210 ctx m h0 h7 h17 h28 h42 h63 h79 h120 h140)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1379 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) h0 (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t13212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL49 m h0 h7 h14 h28 h79 h120)
    (fun h15 => ctx.cK69 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t13211 ctx m h0 h7 h17 h28 h42 h79 h120 h140)

theorem t13213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => t13212 ctx m h0 h7 h28 h42 h79 h120 h140)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => L1733 ctx m h0 h7 h28 h46 h79 h120)
    (fun h47 => ctx.cL1661 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)) h0)

theorem L1787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  t13213 ctx m h0 h7 h28 h79 h120 h140

theorem t13214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h80 : W80 m) (h101 : W101 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1490 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h28) h101 h31)
    (fun h32 => ctx.cL12 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h28))
    (fun h33 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h34 => ctx.cL1690 (r126 m) h7 h0 h17 h28 h34 h141)
    (fun h35 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t13215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h80 : W80 m) (h101 : W101 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cK61 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h141 h80 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h16 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h17 => t13214 ctx m h0 h7 h17 h28 h80 h101 h141)

theorem t13216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h101 : W101 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t13215 ctx m h0 h7 h28 h42 h80 h101 h141)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem L1668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h101 : W101 m) (h141 : W141 m) : False :=
  t13216 ctx m h0 h7 h28 h80 h101 h141

theorem t13217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1248 (r1478 m) (Seeds.swap_first h66) h63 h81 h182)
    (fun h67 => ctx.cL918 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h120)) h67 (Seeds.swap_first h28))
    (fun h68 => Seeds.five0 (r1280 m) (Seeds.swap_last h120) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL1740 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h28))
    (fun h71 => ctx.cL471 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h0)

theorem t13218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1074 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) (Seeds.swap_last h158) h7 h14 (Seeds.swap_first h65))
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => ctx.cL1805 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h17 => ctx.cL1703 (r3782 m) (Seeds.swap_first h158) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t13219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit6 (r1238 m) h128 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h129 => ctx.cL1514 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) h129 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h81))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t13218 ctx m h0 h7 h28 h65 h81 h120 h131 h158 h182)

theorem t13220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13217 ctx m h0 h7 h28 h63 h81 h120 h139 h182)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t13219 ctx m h0 h7 h28 h65 h81 h120 h139 h158 h182)

theorem t13221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h120 : W120 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t13220 ctx m h0 h7 h28 h81 h120 h139 h158 h182)
    (fun h140 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL1664 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h120)) h0)
    (fun h143 => ctx.cL717 (r3192 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h143) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0)

theorem t13222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h120 : W120 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1022 m) h156 h120 (Seeds.swap_first h182))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t13221 ctx m h0 h7 h28 h81 h120 h158 h182)
    (fun h159 => ctx.cL342 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => ctx.cL20 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) h120)
    (fun h161 => Seeds.five2 (r3074 m) h161 (Seeds.swap_first h28) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))

theorem L1812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h120 : W120 m) (h182 : W182 m) : False :=
  t13222 ctx m h0 h7 h28 h81 h120 h182

theorem t13223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL489 (r126 m) h7 h0 (Seeds.swap_first h65) h82 (Seeds.swap_last (Seeds.swap_first h120)) h160)

theorem L1627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h120 : W120 m) (h160 : W160 m) : False :=
  t13223 ctx m h0 h7 h28 h82 h120 h160

theorem t13224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1741 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem L1670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h120 : W120 m) (h183 : W183 m) : False :=
  t13224 ctx m h0 h7 h28 h82 h120 h183

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1773 ctx, L1780 ctx, L1755 ctx, L1795 ctx, L1734 ctx, L1736 ctx, L1686 ctx, L1778 ctx, L1719 ctx, L1677 ctx, L1618 ctx, L1636 ctx, L1733 ctx, L1804 ctx, L1678 ctx, L1650 ctx, L1813 ctx, L1623 ctx, L1682 ctx, L1667 ctx, L1787 ctx, L1668 ctx, L1812 ctx, L1627 ctx, L1670 ctx⟩

end SevenDirections.Checked.B171
