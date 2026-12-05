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
import FourLabels29
import FourLabels30
import FourLabels31
import FourLabels32
import FourLabels33
import FourLabels34
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 177. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B176

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL222 : ∀ m : Model G, W0 m → W7 m → W33 m → W81 m → W159 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL552 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W180 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL594 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W71 m → W127 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL746 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL833 : ∀ m : Model G, W0 m → W7 m → W29 m → W122 m → W128 m → False
  cL772 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W161 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1151 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W131 m → W157 m → False
  cL1207 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W120 m → W158 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1314 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W120 m → False
  cL1521 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W71 m → False
  cL1434 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W68 m → W124 m → False
  cL1288 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W131 m → W138 m → False
  cL1547 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W125 m → False
  cL1516 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W161 m → W183 m → False
  cL1252 : ∀ m : Model G, W0 m → W7 m → W29 m → W70 m → W97 m → W120 m → False
  cL1274 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W124 m → W185 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1656 : ∀ m : Model G, W0 m → W43 m → W64 m → W138 m → False
  cL1606 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W99 m → False
  cL1770 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → False
  cL1643 : ∀ m : Model G, W0 m → W7 m → W16 m → W138 m → W157 m → False
  cL1658 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W120 m → False
  cL1625 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1624 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W99 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1687 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W142 m → False
  cL1744 : ∀ m : Model G, W0 m → W7 m → W27 m → W99 m → W181 m → False
  cL1763 : ∀ m : Model G, W0 m → W7 m → W28 m → W142 m → W161 m → False
  cL1727 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W128 m → False
  cL1771 : ∀ m : Model G, W0 m → W7 m → W33 m → W71 m → W101 m → False
  cL1774 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W126 m → False
  cL1740 : ∀ m : Model G, W0 m → W7 m → W43 m → W67 m → W129 m → False
  cL1661 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W157 m → False
  cL1724 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W159 m → False
  cL1620 : ∀ m : Model G, W0 m → W7 m → W46 m → W120 m → W160 m → False
  cL1747 : ∀ m : Model G, W0 m → W7 m → W46 m → W138 m → W156 m → False
  cL1742 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W47 m → W82 m → False
  cL1767 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W161 m → False
  cL1752 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W120 m → False
  cL1737 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W124 m → False
  cL1604 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W127 m → False
  cL1738 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W98 m → W140 m → False
  cL1613 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W79 m → False
  cL1722 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → False
  cL1693 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W139 m → False
  cL1723 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W69 m → W127 m → False
  cL1621 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W159 m → False
  cL1699 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W80 m → False
  cL1751 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W65 m → False
  cL1749 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W71 m → W120 m → False
  cL1715 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W126 m → False
  cL1779 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W70 m → W81 m → False
  cL1721 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W127 m → W159 m → False
  cL1714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W67 m → W131 m → False
  cL1653 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → False
  cL1622 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → False
  cL1776 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W141 m → False
  cL1642 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W35 m → W42 m → False
  cL1769 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W180 m → False
  cL1720 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W141 m → W159 m → False
  cL1760 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W63 m → W99 m → False
  cL1765 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W79 m → W124 m → False
  cL1731 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W79 m → W129 m → False
  cL1758 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W96 m → W127 m → False
  cL1783 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W80 m → W131 m → False
  cL1644 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W63 m → W130 m → False
  cL1739 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W126 m → False
  cL1766 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W80 m → W131 m → False
  cL1746 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W141 m → W183 m → False
  cL1745 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W127 m → W141 m → False
  cL1741 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W122 m → W127 m → False
  cL1777 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W66 m → W120 m → False
  cL1718 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W131 m → False
  cL1735 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W120 m → W159 m → False
  cL1782 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W185 m → False
  cL1676 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W66 m → W120 m → False
  cL1743 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W98 m → W156 m → False
  cL1716 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W68 m → W120 m → False
  cL1772 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W120 m → W128 m → False
  cL1773 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W120 m → W130 m → False
  cL1780 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W125 m → W185 m → False
  cL1755 : ∀ m : Model G, W0 m → W7 m → W26 m → W81 m → W100 m → W121 m → False
  cL1734 : ∀ m : Model G, W0 m → W7 m → W26 m → W99 m → W125 m → W185 m → False
  cL1736 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W185 m → False
  cL1778 : ∀ m : Model G, W0 m → W7 m → W27 m → W67 m → W131 m → W159 m → False
  cL1719 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W97 m → W140 m → False
  cL1733 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W79 m → W120 m → False
  cL1650 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W143 m → False
  cL1623 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W98 m → W120 m → False
  cL1627 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W160 m → False
  cL1757 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W120 m → W183 m → False
  cL1717 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W131 m → W183 m → False
  cL1750 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W97 m → W124 m → False
  cL1614 : ∀ m : Model G, W0 m → W7 m → W29 m → W66 m → W100 m → W180 m → False
  cL1781 : ∀ m : Model G, W0 m → W7 m → W29 m → W70 m → W120 m → W180 m → False
  cL1732 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W101 m → W124 m → False
  cL1754 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W124 m → W143 m → False
  cL1761 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W97 m → W124 m → False
  cL1726 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W120 m → W128 m → False
  cL1713 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W120 m → W181 m → False
  cL1605 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W69 m → W127 m → False
  cL1768 : ∀ m : Model G, W0 m → W7 m → W32 m → W121 m → W131 m → W138 m → False
  cL1645 : ∀ m : Model G, W0 m → W7 m → W32 m → W121 m → W161 m → W181 m → False
  cL1694 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W126 m → W141 m → False
  cL1753 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W120 m → W130 m → False
  cL1784 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W120 m → W184 m → False
  cL1728 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W61 m → W124 m → False
  cL1764 : ∀ m : Model G, W0 m → W8 m → W17 m → W61 m → W124 m → W157 m → False
  cL1628 : ∀ m : Model G, W0 m → W8 m → W29 m → W35 m → W69 m → W126 m → False
  cL1756 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W121 m → W129 m → False
  cL1748 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W46 m → W124 m → W127 m → False
  cL1725 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W130 m → W139 m → False
  cL1759 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W130 m → W139 m → W158 m → False
  cL1730 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W66 m → W129 m → False
  cL1729 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W66 m → W129 m → False
  cL1762 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W43 m → W80 m → W139 m → False
  cL1646 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W79 m → W141 m → False
  cL1775 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W69 m → W141 m → False
  ct13514 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W42 m → W65 m → W67 m → W82 m → W97 m → W120 m → W130 m → W140 m → W180 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct13557 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W120 m → W140 m → False
  ct13597 : ∀ m : Model G, W0 m → W7 m → W17 m → W28 m → W43 m → W65 m → W120 m → W140 m → False

theorem t13515 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1714 (r173 m) (Seeds.swap_last h7) h85 h82 (Seeds.swap_first h21) h42 h140)
    (fun h86 => ctx.cL1622 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h86 h140 h42)
    (fun h87 => ctx.cL18 (r1580 m) (Seeds.swap_first h21) h87 h28)
    (fun h88 => ctx.cL1715 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h88 h82 h42)
    (fun h89 => ctx.cL1716 (r3249 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last h185) (Seeds.swap_last h82) h89 (Seeds.swap_first h67))

theorem t13516 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h82 : W82 m) (h85 : W85 m) (h97 : W97 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch29 m
    (fun h174 => ctx.cL1676 (r783 m) (Seeds.swap_first h42) h28 h33 (Seeds.swap_first h159) h174 (Seeds.swap_last h97))
    (fun h175 => ctx.cL1 (r1283 m) (Seeds.swap_last h140) h175)
    (fun h176 => ctx.cL1717 (r173 m) (Seeds.swap_last h7) h85 h22 (Seeds.swap_last h14) h140 h176)
    (fun h177 => ctx.cL1151 (r3802 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h177) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last h22))
    (fun h178 => ctx.cL1718 (r85 m) (Seeds.swap_last h42) h14 h7 h22 (Seeds.swap_first h82) h178)
    (fun h179 => ctx.cL1719 (r483 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h82) h22 h85 h179)

theorem t13517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t13516 ctx m h7 h14 h22 h28 h33 h42 h82 h85 h97 h140 h159)
    (fun h86 => ctx.cL1122 (r85 m) (Seeds.swap_last h42) h14 h22 (Seeds.swap_last h86) (Seeds.swap_last h140))
    (fun h87 => ctx.cL377 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h87) (Seeds.swap_last h0) h22)
    (fun h88 => ctx.cL1274 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h88) (Seeds.swap_last h0) h22)
    (fun h89 => ctx.cL1716 (r3249 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last h185) (Seeds.swap_last h82) h89 (Seeds.swap_first h67))

theorem t13518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h23 : W23 m) (h33 : W33 m) (h67 : W67 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1713 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_last h23) (Seeds.swap_last (Seeds.swap_first h67)) h90)
    (fun h91 => ctx.cL1 (r509 m) (Seeds.swap_last h14) h91)
    (fun h92 => ctx.cL1207 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_last h23) h67 h92)
    (fun h93 => ctx.cL1 (r1937 m) h82 h93)
    (fun h94 => ctx.cL1 (r2045 m) h23 h94)
    (fun h95 => ctx.cL68 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67 h95)

theorem t13519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1658 (r85 m) (Seeds.swap_last h42) h14 h7 h20 (Seeds.swap_last h140))
    (fun h21 => t13515 ctx m h7 h14 h21 h28 h42 h65 h67 h82 h97 h140 h185)
    (fun h22 => t13517 ctx m h0 h7 h14 h22 h28 h33 h42 h65 h67 h82 h97 h120 h140 h159 h185)
    (fun h23 => t13518 ctx m h0 h14 h23 h33 h67 h82 h130)

theorem t13520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.ct13514 m h0 h7 h14 h28 h33 h42 h65 h67 h82 h97 h120 h130 h140 h180)
    (fun h181 => ctx.cL20 (r321 m) (Seeds.swap_last h67) h97 h181)
    (fun h182 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h183 => ctx.cL1 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r897 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => t13519 ctx m h0 h7 h14 h28 h33 h42 h65 h67 h82 h97 h120 h130 h140 h159 h185)

theorem t13521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => t13520 ctx m h0 h7 h14 h28 h33 h42 h65 h67 h82 h97 h120 h130 h140 h159)
    (fun h98 => ctx.cL218 m h0 h7 h28 h67 h82 h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r2529 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => ctx.cL20 (r975 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t13522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL0 (r2199 m) (Seeds.swap_first h67) h65 h79)
    (fun h80 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h81 => ctx.cL222 m h0 h7 h33 h81 h159)
    (fun h82 => t13521 ctx m h0 h7 h14 h28 h33 h42 h65 h67 h82 h120 h130 h140 h159)
    (fun h83 => ctx.cL20 (r2199 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem t13523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1614 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) h33 h7 h28 (Seeds.swap_first h120))
    (fun h67 => t13522 ctx m h0 h7 h14 h28 h33 h42 h65 h67 h120 h130 h140 h159)
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => ctx.cL329 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => ctx.cL1 (r1969 m) (Seeds.swap_last h70) (Seeds.swap_last h130))
    (fun h71 => ctx.cL1720 (r782 m) (Seeds.swap_first h42) h28 h7 h14 (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t13524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t13523 ctx m h0 h7 h14 h28 h33 h42 h65 h120 h130 h140 h159)
    (fun h43 => ctx.cL20 (r2355 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 h43)
    (fun h44 => ctx.cL1 (r483 m) h14 h44)
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h47 => ctx.cL1721 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h120) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)) h14)

theorem t13525 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h145 : W145 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1722 (r899 m) (Seeds.swap_last h120) h145 h140 h130 (Seeds.swap_last h150) (Seeds.swap_first h159))
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL1723 (r899 m) (Seeds.swap_last h120) h145 h140 h152 (Seeds.swap_first h159) h180)
    (fun h153 => ctx.cL1 (r1955 m) h130 h153)
    (fun h154 => ctx.cL1623 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h145) h154 h43)
    (fun h155 => ctx.cL1624 (r1767 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h120) (Seeds.swap_last h155) (Seeds.swap_first h145))

theorem t13526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h48 : W48 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) (h147 : W147 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r99 m) (Seeds.swap_last h18) (Seeds.swap_last h48))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1619 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)) h20)
    (fun h21 => ctx.cL280 (r70 m) h48 h43 h21 (Seeds.swap_first h81))
    (fun h22 => ctx.cL1724 (r829 m) (Seeds.swap_last (Seeds.swap_first h48)) h22 h14 (Seeds.swap_last h140) (Seeds.swap_first h81))
    (fun h23 => ctx.cL1725 (r70 m) h48 h43 h7 (Seeds.swap_first h23) h14 (Seeds.swap_first h147) (Seeds.swap_last h140))

theorem t13527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h147 : W147 m) : False :=
  branch8 m
    (fun h48 => t13526 ctx m h0 h7 h14 h34 h43 h48 h81 h130 h140 h147)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL20 (r1843 m) h147 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h50)))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1693 (r1618 m) (Seeds.swap_last (Seeds.swap_first h120)) h147 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h52))
    (fun h53 => ctx.cL1694 (r1618 m) (Seeds.swap_last (Seeds.swap_first h120)) h147 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h28) (Seeds.swap_last h53))

theorem t13528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h148 : W148 m) (h159 : W159 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r2895 m) (Seeds.swap_first h43) (Seeds.swap_first h159) h37)
    (fun h38 => ctx.cL18 (r1450 m) (Seeds.swap_first h7) h148 h38)
    (fun h39 => ctx.cL1606 (r978 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h120 (Seeds.swap_first h148))
    (fun h40 => ctx.cL1726 (r127 m) h7 h0 (Seeds.swap_first h65) h40 (Seeds.swap_last (Seeds.swap_first h120)) h148)
    (fun h41 => ctx.cL1727 (r127 m) h7 h0 (Seeds.swap_first h65) h41 h148)

theorem t13529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r899 m) (Seeds.swap_last h120) h144)
    (fun h145 => t13525 ctx m h7 h14 h43 h81 h120 h130 h140 h145 h159 h180)
    (fun h146 => ctx.cL1687 (r3873 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_last h180) (Seeds.swap_last h159) h146)
    (fun h147 => t13527 ctx m h0 h7 h14 h28 h34 h43 h65 h81 h120 h130 h140 h147)
    (fun h148 => t13528 ctx m h0 h7 h28 h43 h65 h120 h148 h159)
    (fun h149 => ctx.cL1650 (r1 m) h0 h7 h28 h65 h120 h149)

theorem t13530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => t13529 ctx m h0 h7 h14 h28 h34 h43 h65 h81 h120 h130 h140 h159 h180)
    (fun h181 => ctx.cL1 (r1875 m) (Seeds.swap_last h81) (Seeds.swap_last h181))
    (fun h182 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h183 => ctx.cL1 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r897 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t13531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL329 (r2895 m) (Seeds.swap_first h43) (Seeds.swap_first h28) h96 h34)
    (fun h97 => ctx.cL0 (r1521 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 (Seeds.swap_last h97))
    (fun h98 => ctx.cL20 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r3973 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t13530 ctx m h0 h7 h14 h28 h34 h43 h65 h81 h101 h120 h130 h140 h159)

theorem t13532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL1 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h79))
    (fun h80 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h81 => t13531 ctx m h0 h7 h14 h28 h34 h43 h65 h66 h81 h120 h130 h140 h159)
    (fun h82 => ctx.cL1625 (r3853 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h140) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h83 => ctx.cL18 (r1088 m) h28 h34 h83)

theorem t13533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => t13532 ctx m h0 h7 h14 h28 h34 h43 h65 h66 h120 h130 h140 h159)
    (fun h67 => ctx.cL1625 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => ctx.cL639 m h0 h7 h14 h28 h34 h69)
    (fun h70 => ctx.cL20 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL1248 (r3601 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_first h130))

theorem t13534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1621 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h14 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65))
    (fun h43 => t13533 ctx m h0 h7 h14 h28 h34 h43 h65 h120 h130 h140 h159)
    (fun h44 => ctx.cL1 (r483 m) h14 h44)
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1 (r1209 m) h34 h46)
    (fun h47 => ctx.cL0 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_last h47) h34)

theorem t13535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1314 m h0 h7 h14 h28 h31 h120)
    (fun h32 => ctx.cL1 (r481 m) h14 h32)
    (fun h33 => t13524 ctx m h0 h7 h14 h28 h33 h65 h120 h130 h140 h159)
    (fun h34 => t13534 ctx m h0 h7 h14 h28 h34 h65 h120 h130 h140 h159)
    (fun h35 => ctx.cL1728 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) h14 h120 h65)

theorem t13536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1729 (r1450 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h0 h85 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) h28)
    (fun h86 => ctx.cL1622 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h86 h140 h42)
    (fun h87 => ctx.cL1 (r1817 m) h81 h87)
    (fun h88 => ctx.cL1730 (r1450 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h0 h88 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) h28)
    (fun h89 => ctx.cL1658 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h81) h89 (Seeds.swap_last h67))

theorem t13537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1252 (r483 m) h14 (Seeds.swap_last h42) h81 h22 h85 (Seeds.swap_first h140))
    (fun h86 => ctx.cL1122 (r85 m) (Seeds.swap_last h42) h14 h22 (Seeds.swap_last h86) (Seeds.swap_last h140))
    (fun h87 => ctx.cL1 (r1817 m) h81 h87)
    (fun h88 => ctx.cL1274 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h88) (Seeds.swap_last h0) h22)
    (fun h89 => ctx.cL1658 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h81) h89 (Seeds.swap_last h67))

theorem t13538 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h23 : W23 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1731 (r1954 m) h130 (Seeds.swap_first h150) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h67) (Seeds.swap_last h23) (Seeds.swap_last h33))
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL1732 (r1813 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140) h23 h152 h42)
    (fun h153 => ctx.cL1 (r1955 m) h130 h153)
    (fun h154 => ctx.cL1 (r2069 m) (Seeds.swap_last h23) h154)
    (fun h155 => ctx.cL20 (r4589 m) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h155)) (Seeds.swap_last h14))

theorem t13539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1658 (r85 m) (Seeds.swap_last h42) h14 h7 h20 (Seeds.swap_last h140))
    (fun h21 => t13536 ctx m h0 h7 h14 h21 h28 h42 h65 h67 h81 h97 h120 h140)
    (fun h22 => t13537 ctx m h0 h7 h14 h22 h28 h42 h65 h67 h81 h97 h120 h140)
    (fun h23 => t13538 ctx m h7 h14 h23 h33 h42 h67 h81 h130 h140)

theorem t13540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h85 : W85 m) (h120 : W120 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1646 (r402 m) h85 (Seeds.swap_last h7) (Seeds.swap_first h65) h48 (Seeds.swap_first h28) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h49 => ctx.cL1 (r457 m) (Seeds.swap_last h49) (Seeds.swap_last h85))
    (fun h50 => ctx.cL1699 (r403 m) h85 (Seeds.swap_last h7) (Seeds.swap_first h81) (Seeds.swap_last h50) h47 (Seeds.swap_last h14))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1733 (r1 m) h0 h7 h28 h52 h85 h120)
    (fun h53 => ctx.cL1661 (r2982 m) (Seeds.swap_last (Seeds.swap_first h85)) h53 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)) h0)

theorem t13541 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h86 : W86 m) (h97 : W97 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1734 (r3799 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h14) (Seeds.swap_first h90) (Seeds.swap_first h7) (Seeds.swap_last h86))
    (fun h91 => ctx.cL296 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h81) (Seeds.swap_last h86) (Seeds.swap_first h180) h91)
    (fun h92 => ctx.cL1 (r641 m) h86 h92)
    (fun h93 => ctx.cL1735 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h81) (Seeds.swap_last h86) (Seeds.swap_last h67) (Seeds.swap_first h93))
    (fun h94 => ctx.cL1736 (r3799 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h14) (Seeds.swap_last h94) (Seeds.swap_first h7) (Seeds.swap_last h86))
    (fun h95 => ctx.cL1620 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_last h86) (Seeds.swap_last h67) h95)

theorem t13542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h88 : W88 m) (h120 : W120 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1737 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h88 (Seeds.swap_last h14) (Seeds.swap_last h20) h47)
    (fun h21 => ctx.cL1730 (r1450 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h0 h88 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) h28)
    (fun h22 => ctx.cL1274 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h88) (Seeds.swap_last h0) h22)
    (fun h23 => ctx.cL1 (r2043 m) h23 h88)

theorem t13543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t13540 ctx m h0 h7 h14 h28 h47 h65 h81 h85 h120)
    (fun h86 => t13541 ctx m h7 h14 h47 h65 h67 h81 h86 h97 h140 h180)
    (fun h87 => ctx.cL1 (r1817 m) h81 h87)
    (fun h88 => t13542 ctx m h0 h7 h14 h28 h47 h65 h81 h88 h120)
    (fun h89 => ctx.cL1658 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h81) h89 (Seeds.swap_last h67))

theorem t13544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => t13539 ctx m h0 h7 h14 h28 h33 h42 h65 h67 h81 h97 h120 h130 h140)
    (fun h43 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h44 => ctx.cL329 (r2355 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h28) (Seeds.swap_first h44))
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h47 => t13543 ctx m h0 h7 h14 h28 h47 h65 h67 h81 h97 h120 h140 h180)

theorem t13545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => t13544 ctx m h0 h7 h14 h28 h33 h65 h67 h81 h97 h120 h130 h140 h160 h180)
    (fun h98 => ctx.cL1738 m h0 h7 h14 h28 h98 h140)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1248 (r2241 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 h65 (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h101 => ctx.cL1625 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_last h101) (Seeds.swap_last h81))

theorem t13546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1614 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) h33 h7 h28 (Seeds.swap_first h120))
    (fun h67 => t13545 ctx m h0 h7 h14 h28 h33 h65 h67 h81 h120 h130 h140 h160 h180)
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h70 => ctx.cL1 (r1969 m) (Seeds.swap_last h70) (Seeds.swap_last h130))
    (fun h71 => ctx.cL20 (r3135 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t13547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) (h133 : W133 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1619 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)) h20)
    (fun h21 => ctx.cL1739 (r725 m) (Seeds.swap_first h0) h21 h14 h133 h130 h66)
    (fun h22 => ctx.cL1740 (r874 m) h120 h133 (Seeds.swap_last h22) (Seeds.swap_last h28) (Seeds.swap_last h65))
    (fun h23 => ctx.cL1735 (r199 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 h23 (Seeds.swap_last h130) (Seeds.swap_first h133))

theorem t13548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) (h134 : W134 m) (h160 : W160 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1741 (r28 m) (Seeds.swap_last h0) h37 h28 h65 (Seeds.swap_last h134) h120)
    (fun h38 => ctx.cL0 (r29 m) (Seeds.swap_last h0) h38 (Seeds.swap_last h134))
    (fun h39 => ctx.cL1742 (r979 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_last h134) h130 h14)
    (fun h40 => ctx.cL833 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_first h43) (Seeds.swap_last h160) h34 h40)
    (fun h41 => ctx.cL772 (r199 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) h41 h134)

theorem t13549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h135 : W135 m) (h160 : W160 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r2178 m) (Seeds.swap_first h37) (Seeds.swap_first h135) h7)
    (fun h38 => ctx.cL1743 (r199 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_last h38) h135)
    (fun h39 => ctx.cL1744 (r505 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h34) h39 h135)
    (fun h40 => ctx.cL833 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_first h43) (Seeds.swap_last h160) h34 h40)
    (fun h41 => ctx.cL1745 (r1594 m) (Seeds.swap_first h120) h135 (Seeds.swap_first h0) (Seeds.swap_last h65) (Seeds.swap_last h28) (Seeds.swap_last h41))

theorem t13550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => t13547 ctx m h0 h7 h14 h28 h34 h65 h66 h120 h130 h133)
    (fun h134 => t13548 ctx m h0 h14 h28 h34 h43 h65 h66 h120 h130 h134 h160)
    (fun h135 => t13549 ctx m h0 h7 h14 h28 h34 h43 h65 h66 h120 h135 h160)
    (fun h136 => ctx.cL1619 (r3759 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_first h160) (Seeds.swap_last h120) h136)
    (fun h137 => ctx.cL753 (r199 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_last h137))

theorem t13551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => t13550 ctx m h0 h7 h14 h28 h34 h43 h65 h66 h120 h130 h140 h160)
    (fun h67 => ctx.cL1625 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h70 => ctx.cL20 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL20 (r3135 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t13552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1621 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h14 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65))
    (fun h43 => t13551 ctx m h0 h7 h14 h28 h34 h43 h65 h81 h120 h130 h140 h160)
    (fun h44 => ctx.cL1 (r483 m) h14 h44)
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1 (r1209 m) h34 h46)
    (fun h47 => ctx.cL0 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_last h47) h34)

theorem t13553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1613 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h81 h31)
    (fun h32 => ctx.cL1 (r481 m) h14 h32)
    (fun h33 => t13546 ctx m h0 h7 h14 h28 h33 h65 h81 h120 h130 h140 h160 h180)
    (fun h34 => t13552 ctx m h0 h7 h14 h28 h34 h65 h81 h120 h130 h140 h160)
    (fun h35 => ctx.cL1 (r2667 m) (Seeds.swap_last h35) h160)

theorem t13554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t13553 ctx m h0 h7 h14 h28 h65 h81 h120 h130 h140 h160 h180)
    (fun h181 => ctx.cL1625 (r3759 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_first h160) (Seeds.swap_last h181) (Seeds.swap_last h120))
    (fun h182 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => ctx.cL20 (r897 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => ctx.cL1248 (r3759 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_first h160) (Seeds.swap_first h185))

theorem t13555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL49 m h0 h7 h14 h28 h79 h120)
    (fun h80 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h81 => t13554 ctx m h0 h7 h14 h28 h65 h81 h120 h130 h140 h160)
    (fun h82 => ctx.cL1627 m h0 h7 h28 h82 h120 h160)
    (fun h83 => ctx.cL1628 (r128 m) h7 (Seeds.swap_last h14) h83 (Seeds.swap_first h65) h28 (Seeds.swap_last (Seeds.swap_first h120)))

theorem t13556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1606 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14))
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL0 (r1593 m) (Seeds.swap_first h120) h130 h158)
    (fun h159 => t13535 ctx m h0 h7 h14 h28 h65 h120 h130 h140 h159)
    (fun h160 => t13555 ctx m h0 h7 h14 h28 h65 h120 h130 h140 h160)
    (fun h161 => ctx.cL20 (r1593 m) (Seeds.swap_first h120) h130 h161)

theorem t13557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1604 m h0 h7 h14 h28 h65 h127)
    (fun h128 => ctx.cL1 (r1233 m) h128 h140)
    (fun h129 => ctx.cL1605 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h65) (Seeds.swap_last h28))
    (fun h130 => t13556 ctx m h0 h7 h14 h28 h65 h120 h130 h140)
    (fun h131 => ctx.cL20 (r3 m) h0 h14 h131)

theorem t13558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h91 : W91 m) (h120 : W120 m) : False :=
  branch8 m
    (fun h48 => ctx.cL280 (r70 m) h48 h43 h21 (Seeds.swap_first h81))
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL1747 (r3643 m) (Seeds.swap_first h91) (Seeds.swap_first h17) (Seeds.swap_last h43) h7 h50)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1748 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h17 h81 h91 h52 h43)
    (fun h53 => ctx.cL1749 (r127 m) h7 h0 (Seeds.swap_first h21) (Seeds.swap_first h65) h53 (Seeds.swap_last (Seeds.swap_first h120)))

theorem t13559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h91 : W91 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL18 (r23 m) h18 h91 h140)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1740 (r202 m) (Seeds.swap_last h66) h91 (Seeds.swap_last h20) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h21 => t13558 ctx m h0 h7 h17 h21 h28 h43 h65 h81 h91 h120)
    (fun h22 => ctx.cL1750 (r27 m) (Seeds.swap_last h0) h31 h17 h22 h91 h131)
    (fun h23 => ctx.cL1434 (r1921 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h91) (Seeds.swap_last (Seeds.swap_first h131)) h23 (Seeds.swap_last h31))

theorem t13560 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h92 : W92 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1751 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h85 h17 h92 h140)
    (fun h86 => ctx.cL1 (r641 m) h86 h92)
    (fun h87 => ctx.cL1 (r1817 m) h81 h87)
    (fun h88 => ctx.cL1752 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h88 h17 h92 h43)
    (fun h89 => ctx.cL1753 (r3135 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h89) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h66)) h92)

theorem t13561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h31 : W31 m) (h43 : W43 m) (h66 : W66 m) (h95 : W95 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1754 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h95) (Seeds.swap_first h7) h20)
    (fun h21 => ctx.cL1755 (r253 m) h31 (Seeds.swap_last h0) h66 h21 h95 h131)
    (fun h22 => ctx.cL20 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) (Seeds.swap_last h22))
    (fun h23 => ctx.cL0 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) h23)

theorem t13562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => t13559 ctx m h0 h7 h17 h28 h31 h43 h65 h66 h81 h91 h120 h131 h140)
    (fun h92 => t13560 ctx m h7 h17 h43 h65 h66 h81 h92 h98 h140)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1658 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h94 h43)
    (fun h95 => t13561 ctx m h0 h7 h17 h31 h43 h66 h95 h131 h140)

theorem t13563 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h91 : W91 m) (h101 : W101 m) (h111 : W111 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1758 (r203 m) (Seeds.swap_last h66) h91 h81 h65 (Seeds.swap_last h102) (Seeds.swap_last h180))
    (fun h103 => ctx.cL1759 (r2949 m) (Seeds.swap_first h103) (Seeds.swap_first h65) h101 (Seeds.swap_first h81) h111 h66 (Seeds.swap_last h91))
    (fun h104 => ctx.cL1702 (r255 m) h31 h28 (Seeds.swap_first h101) h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL1760 (r203 m) (Seeds.swap_last h66) h91 h81 h65 (Seeds.swap_first h111) h106)
    (fun h107 => ctx.cL20 (r3983 m) (Seeds.swap_first h111) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h107)))

theorem t13564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h91 : W91 m) (h101 : W101 m) (h131 : W131 m) (h180 : W180 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r317 m) (Seeds.swap_last h31) h108)
    (fun h109 => ctx.cL1 (r585 m) (Seeds.swap_last h91) (Seeds.swap_last h109))
    (fun h110 => ctx.cL1757 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last h101) h110 (Seeds.swap_first h81) h91)
    (fun h111 => t13563 ctx m h28 h31 h65 h66 h81 h91 h101 h111 h180)
    (fun h112 => ctx.cL1761 (r27 m) (Seeds.swap_last h0) h31 h17 h112 h91 h131)
    (fun h113 => ctx.cL1762 (r524 m) h91 (Seeds.swap_last h66) (Seeds.swap_first h17) h113 (Seeds.swap_last h31) h0 (Seeds.swap_last (Seeds.swap_first h131)))

theorem t13565 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h92 : W92 m) (h180 : W180 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL671 (r3137 m) (Seeds.swap_first h81) (Seeds.swap_first h85) (Seeds.swap_last (Seeds.swap_first h65)) h180 h92 (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h86 => ctx.cL1 (r641 m) h86 h92)
    (fun h87 => ctx.cL1 (r1817 m) h81 h87)
    (fun h88 => ctx.cL1752 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h88 h17 h92 h43)
    (fun h89 => ctx.cL1763 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h66) (Seeds.swap_last h89) h92)

theorem t13566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h131 : W131 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => t13564 ctx m h0 h17 h28 h31 h65 h66 h81 h91 h101 h131 h180)
    (fun h92 => t13565 ctx m h7 h17 h43 h65 h66 h81 h92 h180)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1658 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h94 h43)
    (fun h95 => t13561 ctx m h0 h7 h17 h31 h43 h66 h95 h131 h140)

theorem t13567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => t13566 ctx m h0 h7 h17 h28 h31 h43 h65 h66 h81 h101 h131 h140 h180)
    (fun h181 => ctx.cL1 (r1875 m) (Seeds.swap_last h81) (Seeds.swap_last h181))
    (fun h182 => ctx.cL0 (r897 m) (Seeds.swap_last h120) h140 (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_last h183))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t13568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL0 (r1521 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 (Seeds.swap_last h97))
    (fun h98 => t13562 ctx m h0 h7 h17 h28 h31 h43 h65 h66 h81 h98 h120 h131 h140)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1756 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h81 h0 (Seeds.swap_first h7) (Seeds.swap_last h31) (Seeds.swap_first h100))
    (fun h101 => t13567 ctx m h0 h7 h17 h28 h31 h43 h65 h66 h81 h101 h120 h131 h140 h159)

theorem t13569 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h91 : W91 m) (h101 : W101 m) (h116 : W116 m) (h131 : W131 m) (h180 : W180 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1769 m) (Seeds.swap_last h180) h192)
    (fun h193 => ctx.cL1764 (r3375 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) h116 (Seeds.swap_first h65) (Seeds.swap_last h66) (Seeds.swap_first h193))
    (fun h194 => ctx.cL18 (r1523 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h194) (Seeds.swap_last h116))
    (fun h195 => ctx.cL1 (r2699 m) (Seeds.swap_last h131) h195)
    (fun h196 => ctx.cL1750 (r3991 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h196) (Seeds.swap_first h91) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h197 => ctx.cL1765 (r203 m) (Seeds.swap_last h66) h91 h81 h65 (Seeds.swap_last h116) h197)

theorem t13570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h91 : W91 m) (h101 : W101 m) (h131 : W131 m) (h180 : W180 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r437 m) (Seeds.swap_last h43) h114)
    (fun h115 => ctx.cL1 (r587 m) (Seeds.swap_last h91) (Seeds.swap_last h115))
    (fun h116 => t13569 ctx m h0 h34 h65 h66 h81 h91 h101 h116 h131 h180)
    (fun h117 => ctx.cL1 (r3377 m) h101 h117)
    (fun h118 => ctx.cL1619 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h43 h118)
    (fun h119 => ctx.cL1516 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last h101) (Seeds.swap_first h81) (Seeds.swap_last h119) h91)

theorem t13571 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h21 : W21 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h95 : W95 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r2895 m) (Seeds.swap_first h43) (Seeds.swap_first h159) h37)
    (fun h38 => ctx.cL1766 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h38 h34 (Seeds.swap_last (Seeds.swap_first h95)))
    (fun h39 => ctx.cL1767 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h34 h21 h131 (Seeds.swap_first h95))
    (fun h40 => ctx.cL18 (r1210 m) h34 h40 h95)
    (fun h41 => ctx.cL143 (r1522 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h95) (Seeds.swap_first h21) (Seeds.swap_first h34) h41)

theorem t13572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h95 : W95 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1754 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h95) (Seeds.swap_first h7) h20)
    (fun h21 => t13571 ctx m h0 h17 h21 h34 h43 h66 h95 h131 h159)
    (fun h22 => ctx.cL20 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) (Seeds.swap_last h22))
    (fun h23 => ctx.cL0 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) h23)

theorem t13573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => t13570 ctx m h0 h7 h17 h34 h43 h65 h66 h81 h91 h101 h131 h180)
    (fun h92 => t13565 ctx m h7 h17 h43 h65 h66 h81 h92 h180)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1658 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h94 h43)
    (fun h95 => t13572 ctx m h0 h7 h17 h34 h43 h66 h95 h131 h140 h159)

theorem t13574 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => t13573 ctx m h0 h7 h17 h34 h43 h65 h66 h81 h101 h131 h140 h159 h180)
    (fun h181 => ctx.cL1 (r1875 m) (Seeds.swap_last h81) (Seeds.swap_last h181))
    (fun h182 => ctx.cL0 (r897 m) (Seeds.swap_last h120) h140 (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_last h183))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t13575 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL329 (r2895 m) (Seeds.swap_first h43) (Seeds.swap_first h28) h96 h34)
    (fun h97 => ctx.cL0 (r1521 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 (Seeds.swap_last h97))
    (fun h98 => ctx.cL20 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r3973 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t13574 ctx m h0 h7 h17 h34 h43 h65 h66 h81 h101 h120 h131 h140 h159)

theorem t13576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => ctx.cL20 (r81 m) (Seeds.swap_last h30) h43 h159)
    (fun h31 => t13568 ctx m h0 h7 h17 h28 h31 h43 h65 h66 h81 h120 h131 h140 h159)
    (fun h32 => ctx.cL20 (r489 m) h32 (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h33 => ctx.cL20 (r2355 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 h43)
    (fun h34 => t13575 ctx m h0 h7 h17 h28 h34 h43 h65 h66 h81 h120 h131 h140 h159)
    (fun h35 => ctx.cL20 (r2667 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))

theorem t13577 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1746 (r126 m) h7 h0 h17 h28 h127 (Seeds.swap_first h159))
    (fun h128 => ctx.cL1 (r1233 m) h128 h140)
    (fun h129 => ctx.cL329 (r1593 m) (Seeds.swap_first h120) h129 h140 h159)
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => t13576 ctx m h0 h7 h17 h28 h43 h65 h66 h81 h120 h131 h140 h159)

theorem t13578 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h145 : W145 m) (h160 : W160 m) (h170 : W170 m) (h185 : W185 m) : False :=
  branch25 m
    (fun h150 => ctx.cL552 (r4041 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h129)) h150 (Seeds.swap_first h145))
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL1 (r1425 m) (Seeds.swap_last h152) (Seeds.swap_last h170))
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1521 (r899 m) (Seeds.swap_last h120) h145 h140 h129 h154 h160)
    (fun h155 => ctx.cL1547 (r4041 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h170) h155 h120)

theorem t13579 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h33 : W33 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h145 : W145 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1 (r1037 m) (Seeds.swap_last h33) h168)
    (fun h169 => ctx.cL1769 (r4001 m) (Seeds.swap_first h160) (Seeds.swap_first h169) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) h120 (Seeds.swap_last h145))
    (fun h170 => t13578 ctx m h17 h120 h129 h140 h145 h160 h170 h185)
    (fun h171 => ctx.cL1 (r2681 m) h160 h171)
    (fun h172 => ctx.cL1770 (r1125 m) h145 (Seeds.swap_last h120) (Seeds.swap_last h140) h160 (Seeds.swap_first h172))
    (fun h173 => ctx.cL1771 (r899 m) (Seeds.swap_last h120) h145 h129 h160 (Seeds.swap_first h173))

theorem t13580 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h81 : W81 m) (h140 : W140 m) (h146 : W146 m) : False :=
  branch8 m
    (fun h48 => ctx.cL594 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h140 h146 h48)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL1772 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h140 h43 (Seeds.swap_last h50))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1393 m) (Seeds.swap_last h52) (Seeds.swap_last h146))
    (fun h53 => ctx.cL1773 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h146 h43 h53)

theorem t13581 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h147 : W147 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL1653 (r1 m) h0 h7 h22 h28 h65 h73)
    (fun h74 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h75 => ctx.cL1775 (r1 m) h0 h7 h22 h28 h65 h75 h147)
    (fun h76 => ctx.cL1776 (r1 m) h0 h7 h22 h28 h76 h147)
    (fun h77 => ctx.cL20 (r725 m) (Seeds.swap_first h0) h22 h77)

theorem t13582 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h147 : W147 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1774 (r1618 m) (Seeds.swap_last (Seeds.swap_first h120)) h147 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h20)) (Seeds.swap_last h28))
    (fun h21 => ctx.cL1722 (r1618 m) (Seeds.swap_last (Seeds.swap_first h120)) h147 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h21)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h22 => t13581 ctx m h0 h7 h22 h28 h65 h66 h147)
    (fun h23 => ctx.cL1777 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h23 h147 h43)

theorem t13583 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r899 m) (Seeds.swap_last h120) h144)
    (fun h145 => t13579 ctx m h17 h33 h120 h129 h140 h145 h160 h185)
    (fun h146 => t13580 ctx m h7 h17 h28 h43 h81 h140 h146)
    (fun h147 => t13582 ctx m h0 h7 h17 h28 h43 h65 h66 h81 h120 h147)
    (fun h148 => ctx.cL1716 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h140 (Seeds.swap_last h148) h43)
    (fun h149 => ctx.cL1650 (r1 m) h0 h7 h28 h65 h120 h149)

theorem t13584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1 (r1875 m) (Seeds.swap_last h81) (Seeds.swap_last h181))
    (fun h182 => ctx.cL0 (r897 m) (Seeds.swap_last h120) h140 (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => ctx.cL20 (r897 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => t13583 ctx m h0 h7 h17 h28 h33 h43 h65 h66 h81 h120 h129 h140 h160 h185)

theorem t13585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1 (r1033 m) (Seeds.swap_last h33) (Seeds.swap_last h127))
    (fun h128 => ctx.cL1 (r1233 m) h128 h140)
    (fun h129 => t13584 ctx m h0 h7 h17 h28 h33 h43 h65 h66 h81 h120 h129 h140 h160)
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t13586 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h43 : W43 m) (h81 : W81 m) (h91 : W91 m) (h116 : W116 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1778 (r1949 m) (Seeds.swap_last h17) (Seeds.swap_first h150) (Seeds.swap_first h91) (Seeds.swap_first h7) (Seeds.swap_last h43) (Seeds.swap_last h116))
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL1658 (r873 m) h120 h127 h140 h152 h180)
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1622 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_first h91) (Seeds.swap_last h81) (Seeds.swap_last h154) (Seeds.swap_last h43) (Seeds.swap_first h7))
    (fun h155 => ctx.cL1779 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_first h91) (Seeds.swap_last h81) (Seeds.swap_last h155) (Seeds.swap_last h43) (Seeds.swap_last h116))

theorem t13587 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h91 : W91 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r437 m) (Seeds.swap_last h43) h114)
    (fun h115 => ctx.cL1 (r587 m) (Seeds.swap_last h91) (Seeds.swap_last h115))
    (fun h116 => t13586 ctx m h7 h17 h43 h81 h91 h116 h120 h127 h140 h180)
    (fun h117 => ctx.cL1 (r3377 m) h101 h117)
    (fun h118 => ctx.cL1619 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h43 h118)
    (fun h119 => ctx.cL1516 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last h101) (Seeds.swap_first h81) (Seeds.swap_last h119) h91)

theorem t13588 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h81 : W81 m) (h92 : W92 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1780 (r1039 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h54) (Seeds.swap_first h66) (Seeds.swap_last h92))
    (fun h55 => ctx.cL1781 (r1813 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140) h92 (Seeds.swap_last (Seeds.swap_first h43)) h55)
    (fun h56 => ctx.cL1 (r697 m) (Seeds.swap_last h56) (Seeds.swap_last h92))
    (fun h57 => ctx.cL1 (r1211 m) h34 h57)
    (fun h58 => ctx.cL1620 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h92 h43 h58)
    (fun h59 => ctx.cL1782 (r1039 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h59) (Seeds.swap_last h92))

theorem t13589 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h95 : W95 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1754 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h95) (Seeds.swap_first h7) h20)
    (fun h21 => ctx.cL1783 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h127 h34 (Seeds.swap_last (Seeds.swap_first h95)))
    (fun h22 => ctx.cL20 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) (Seeds.swap_last h22))
    (fun h23 => ctx.cL0 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) h23)

theorem t13590 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => t13587 ctx m h7 h17 h43 h65 h81 h91 h101 h120 h127 h140 h180)
    (fun h92 => t13588 ctx m h0 h7 h17 h34 h43 h66 h81 h92 h127 h140)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1658 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h94 h43)
    (fun h95 => t13589 ctx m h0 h7 h17 h34 h43 h95 h127 h140)

theorem t13591 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t13590 ctx m h0 h7 h17 h34 h43 h65 h66 h81 h101 h120 h127 h140 h180)
    (fun h181 => ctx.cL1 (r1875 m) (Seeds.swap_last h81) (Seeds.swap_last h181))
    (fun h182 => ctx.cL0 (r897 m) (Seeds.swap_last h120) h140 (Seeds.swap_last h182))
    (fun h183 => ctx.cL20 (r1239 m) h140 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL20 (r897 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => ctx.cL746 (r873 m) h120 h127 h140 h160 h185)

theorem t13592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => t13591 ctx m h0 h7 h17 h34 h43 h65 h66 h81 h101 h120 h127 h140 h160)
    (fun h128 => ctx.cL1 (r1233 m) h128 h140)
    (fun h129 => ctx.cL1784 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h0)) h65)
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t13593 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL329 (r2895 m) (Seeds.swap_first h43) (Seeds.swap_first h28) h96 h34)
    (fun h97 => ctx.cL0 (r1521 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 (Seeds.swap_last h97))
    (fun h98 => ctx.cL20 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r3973 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t13592 ctx m h0 h7 h17 h34 h43 h65 h66 h81 h101 h120 h140 h160)

theorem t13594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL20 (r2677 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => ctx.cL1768 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_first h81) h32 (Seeds.swap_first h17) (Seeds.swap_last h0))
    (fun h33 => t13585 ctx m h0 h7 h17 h28 h33 h43 h65 h66 h81 h120 h140 h160)
    (fun h34 => t13593 ctx m h0 h7 h17 h28 h34 h43 h65 h66 h81 h120 h140 h160)
    (fun h35 => ctx.cL1 (r2667 m) (Seeds.swap_last h35) h160)

theorem t13595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1656 (r24 m) (Seeds.swap_last h0) h43 h65 h156)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h159 => t13577 ctx m h0 h7 h17 h28 h43 h65 h66 h81 h120 h140 h159)
    (fun h160 => t13594 ctx m h0 h7 h17 h28 h43 h65 h66 h81 h120 h140 h160)
    (fun h161 => ctx.cL1288 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) h161 (Seeds.swap_first h17) (Seeds.swap_last h0))

theorem t13596 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL1 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h81 => t13595 ctx m h0 h7 h17 h28 h43 h65 h66 h81 h120 h140)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => ctx.cL1642 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h83 h66)

theorem t13597 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch11 m
    (fun h66 => t13596 ctx m h0 h7 h17 h28 h43 h65 h66 h120 h140)
    (fun h67 => ctx.cL1643 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h68 => ctx.cL195 (r3630 m) (Seeds.swap_first h68) (Seeds.swap_first h17) (Seeds.swap_last h43) h0 (Seeds.swap_first h120))
    (fun h69 => ctx.cL1644 (r126 m) h7 h0 h17 h69 h28 h140)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL1645 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h65)) h28)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t13557 ctx, t13597 ctx⟩

end SevenDirections.Checked.B176
