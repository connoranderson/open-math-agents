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
import FourLabels32
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels38
import FourLabels40
import FourLabels41
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 176. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B175

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL30 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W79 m → W124 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL501 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W181 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False
  cL502 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W100 m → W141 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL746 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL880 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W69 m → False
  cL794 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W66 m → W129 m → W139 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1081 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1145 : ∀ m : Model G, W0 m → W8 m → W44 m → W99 m → W121 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1156 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W129 m → W141 m → False
  cL1207 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W120 m → W158 m → False
  cL1161 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W131 m → W140 m → W185 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1292 : ∀ m : Model G, W0 m → W8 m → W83 m → W130 m → W159 m → False
  cL1373 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W160 m → False
  cL1314 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W120 m → False
  cL1506 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W124 m → W139 m → False
  cL1516 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W161 m → W183 m → False
  cL1421 : ∀ m : Model G, W0 m → W7 m → W46 m → W123 m → W131 m → W138 m → False
  cL1290 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W80 m → W124 m → False
  cL1274 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W124 m → W185 m → False
  cL1302 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W67 m → W130 m → False
  cL1379 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W125 m → W141 m → False
  cL1671 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1656 : ∀ m : Model G, W0 m → W43 m → W64 m → W138 m → False
  cL1606 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W99 m → False
  cL1706 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → False
  cL1643 : ∀ m : Model G, W0 m → W7 m → W16 m → W138 m → W157 m → False
  cL1664 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W81 m → False
  cL1665 : ∀ m : Model G, W0 m → W7 m → W25 m → W70 m → W81 m → False
  cL1658 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W120 m → False
  cL1625 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1624 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W99 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1626 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W180 m → False
  cL1669 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → False
  cL1687 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W142 m → False
  cL1660 : ∀ m : Model G, W0 m → W7 m → W27 m → W79 m → W185 m → False
  cL1705 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W161 m → False
  cL1662 : ∀ m : Model G, W0 m → W7 m → W28 m → W128 m → W160 m → False
  cL1703 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W140 m → False
  cL1661 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W157 m → False
  cL1700 : ∀ m : Model G, W0 m → W7 m → W43 m → W157 m → W182 m → False
  cL1620 : ∀ m : Model G, W0 m → W7 m → W46 m → W120 m → W160 m → False
  cL1712 : ∀ m : Model G, W0 m → W7 m → W120 m → W131 m → W143 m → False
  cL1710 : ∀ m : Model G, W0 m → W8 m → W16 m → W98 m → W185 m → False
  cL1638 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W156 m → False
  cL1609 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W64 m → W82 m → False
  cL1615 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W127 m → False
  cL1610 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W99 m → False
  cL1649 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W120 m → False
  cL1604 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W127 m → False
  cL1648 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W96 m → W120 m → False
  cL1632 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W120 m → W127 m → False
  cL1613 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W79 m → False
  cL1675 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W126 m → False
  cL1709 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W71 m → False
  cL1608 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W138 m → False
  cL1666 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W160 m → False
  cL1693 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W139 m → False
  cL1611 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W159 m → False
  cL1612 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W127 m → W160 m → False
  cL1672 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W82 m → False
  cL1695 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W83 m → False
  cL1621 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W159 m → False
  cL1699 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W80 m → False
  cL1657 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W125 m → W139 m → False
  cL1616 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W42 m → W143 m → False
  cL1631 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W45 m → W120 m → False
  cL1639 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W120 m → False
  cL1634 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W131 m → W156 m → False
  cL1647 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → False
  cL1696 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W127 m → False
  cL1653 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → False
  cL1622 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → False
  cL1642 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W35 m → W42 m → False
  cL1679 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W42 m → W127 m → False
  cL1697 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W44 m → W181 m → False
  cL1633 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W97 m → False
  cL1707 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W127 m → False
  cL1674 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W127 m → W182 m → False
  cL1640 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W129 m → W141 m → False
  cL1651 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W70 m → W156 m → False
  cL1731 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W79 m → W129 m → False
  cL1652 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W129 m → W159 m → False
  cL1655 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W63 m → W182 m → False
  cL1644 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W63 m → W130 m → False
  cL1690 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W82 m → W127 m → False
  cL1617 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W129 m → W139 m → False
  cL1688 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W143 m → False
  cL1676 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W66 m → W120 m → False
  cL1663 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W69 m → W185 m → False
  cL1686 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W101 m → W141 m → False
  cL1677 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W67 m → W80 m → False
  cL1618 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W69 m → W120 m → False
  cL1636 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W142 m → False
  cL1804 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W120 m → W143 m → False
  cL1678 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W67 m → W131 m → False
  cL1650 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W143 m → False
  cL1623 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W98 m → W120 m → False
  cL1682 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W183 m → False
  cL1667 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W120 m → W128 m → False
  cL1668 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W101 m → W141 m → False
  cL1627 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W160 m → False
  cL1670 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W183 m → False
  cL1701 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W142 m → W158 m → False
  cL1635 : ∀ m : Model G, W0 m → W7 m → W28 m → W124 m → W127 m → W140 m → False
  cL1614 : ∀ m : Model G, W0 m → W7 m → W29 m → W66 m → W100 m → W180 m → False
  cL1659 : ∀ m : Model G, W0 m → W7 m → W29 m → W67 m → W129 m → W185 m → False
  cL1692 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W97 m → W183 m → False
  cL1704 : ∀ m : Model G, W0 m → W7 m → W29 m → W70 m → W120 m → W131 m → False
  cL1713 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W120 m → W181 m → False
  cL1691 : ∀ m : Model G, W0 m → W7 m → W31 m → W45 m → W82 m → W138 m → False
  cL1605 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W69 m → W127 m → False
  cL1708 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W126 m → W141 m → False
  cL1645 : ∀ m : Model G, W0 m → W7 m → W32 m → W121 m → W161 m → W181 m → False
  cL1694 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W126 m → W141 m → False
  cL1685 : ∀ m : Model G, W0 m → W7 m → W42 m → W120 m → W128 m → W159 m → False
  cL1641 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W63 m → W120 m → False
  cL1683 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W67 m → W120 m → False
  cL1711 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W185 m → False
  cL1628 : ∀ m : Model G, W0 m → W8 m → W29 m → W35 m → W69 m → W126 m → False
  cL1689 : ∀ m : Model G, W0 m → W8 m → W32 m → W61 m → W158 m → W181 m → False
  cL1607 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W65 m → W69 m → False
  cL1673 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W120 m → W130 m → False
  cL1629 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W83 m → W139 m → False
  cL1637 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W65 m → W120 m → False
  cL1646 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W79 m → W141 m → False
  cL1681 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W35 m → W42 m → W61 m → False
  cL1698 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W63 m → W124 m → W156 m → False
  cL1684 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W66 m → W139 m → False
  cL1680 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W42 m → W70 m → W122 m → False
  ct13433 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W42 m → W80 m → W158 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1654 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W42 m → W80 m → W158 m → False
  cL1829 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W79 m → W141 m → W184 m → False
  cL1630 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W139 m → W156 m → W184 m → False
  ct13508 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W139 m → False
  ct13514 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W42 m → W65 m → W67 m → W82 m → W97 m → W120 m → W130 m → W140 m → W180 m → False

theorem L1654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h80 : W80 m) (h158 : W158 m) : False :=
  ctx.ct13433 m h0 h7 h16 h35 h42 h80 h158

theorem t13434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h79 : W79 m) (h125 : W125 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1731 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) h141 h125 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h184))
    (fun h127 => ctx.cL1161 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h125)) h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL1156 m h0 h7 h16 h79 h129 h141)
    (fun h130 => ctx.cL1506 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_last h79) (Seeds.swap_first h0) (Seeds.swap_first h7))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t13435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h79 : W79 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => ctx.cL1712 (r170 m) (Seeds.swap_last h7) h79 h141 h121 (Seeds.swap_first h184))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL1619 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h123))
    (fun h124 => ctx.cL927 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h16) (Seeds.swap_first h124))
    (fun h125 => t13434 ctx m h0 h7 h16 h42 h79 h125 h141 h184)

theorem L1829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h79 : W79 m) (h141 : W141 m) (h184 : W184 m) : False :=
  t13435 ctx m h0 h7 h16 h42 h79 h141 h184

theorem t13436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL8 (r3408 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h61))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL645 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_first h126) (Seeds.swap_first h156))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1379 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h184) (Seeds.swap_first h156) (Seeds.swap_first h139) (Seeds.swap_last h0) (Seeds.swap_first h126))

theorem t13437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cL1645 (r126 m) h7 h0 h80 h124 h184 h156)
    (fun h81 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => t13436 ctx m h0 h7 h28 h83 h124 h126 h139 h156 h184)

theorem t13438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h126 : W126 m) (h139 : W139 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t13437 ctx m h0 h7 h28 h124 h126 h139 h156 h184)
    (fun h125 => ctx.cL1804 (r2342 m) (Seeds.swap_first h156) h125 h126 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h139) (Seeds.swap_first h7))

theorem L1630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h126 : W126 m) (h139 : W139 m) (h156 : W156 m) (h184 : W184 m) : False :=
  t13438 ctx m h0 h7 h28 h126 h139 h156 h184

theorem t13439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h128 : W128 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h165 : W165 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1248 (r897 m) (Seeds.swap_last h120) h139 h128 h156)
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => ctx.cL1 (r1257 m) (Seeds.swap_last h128) h158)
    (fun h159 => ctx.cL1 (r2561 m) h159 h165)
    (fun h160 => ctx.cL1607 (r897 m) (Seeds.swap_last h120) h139 h146 h128 h136 h160 (Seeds.swap_first h165))
    (fun h161 => ctx.cL68 m h0 h7 h28 h65 h120 h161)

theorem t13440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h129 : W129 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h165 : W165 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1608 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h65)
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => ctx.cL1609 (r1119 m) h139 (Seeds.swap_last h120) (Seeds.swap_last h146) (Seeds.swap_last h158) h129 h136)
    (fun h159 => ctx.cL20 (r3081 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129)
    (fun h160 => ctx.cL880 (r897 m) (Seeds.swap_last h120) h139 h146 h129 h136 h160 (Seeds.swap_first h165))
    (fun h161 => ctx.cL68 m h0 h7 h28 h65 h120 h161)

theorem t13441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h165 : W165 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL18 (r998 m) h127 h139 (Seeds.swap_last h65))
    (fun h128 => t13439 ctx m h0 h7 h28 h65 h120 h128 h136 h139 h146 h165)
    (fun h129 => t13440 ctx m h0 h7 h28 h65 h120 h129 h136 h139 h146 h165)
    (fun h130 => ctx.cL639 (r897 m) (Seeds.swap_last h120) h139 h146 h130 h136 (Seeds.swap_first h165))
    (fun h131 => ctx.cL1137 (r897 m) (Seeds.swap_last h120) h139 h146 h131 h136 (Seeds.swap_first h165))

theorem t13442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h39 : W39 m) (h65 : W65 m) (h73 : W73 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h197 : W197 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL18 (r508 m) (Seeds.swap_last h14) (Seeds.swap_last h20) h197)
    (fun h15 => ctx.cL1616 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h129 h120 (Seeds.swap_last h65))
    (fun h16 => ctx.cL1617 m h0 h7 h16 h65 h129 h139)
    (fun h17 => ctx.cL1618 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h20 (Seeds.swap_last h17) (Seeds.swap_first h129) h73)

theorem t13443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h39 : W39 m) (h65 : W65 m) (h73 : W73 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h166 : W166 m) (h186 : W186 m) (h197 : W197 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL18 (r998 m) h127 h139 (Seeds.swap_last h65))
    (fun h128 => ctx.cL1615 (r897 m) (Seeds.swap_last h120) h139 h146 h128 h136 h186)
    (fun h129 => t13442 ctx m h0 h7 h20 h39 h65 h73 h120 h129 h139 h197)
    (fun h130 => ctx.cL1619 (r4479 m) (Seeds.swap_first h146) (Seeds.swap_first h136) (Seeds.swap_first h166) (Seeds.swap_last h120) h130)
    (fun h131 => ctx.cL1620 (r979 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h73)) (Seeds.swap_last (Seeds.swap_first h197)))

theorem t13444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h39 : W39 m) (h65 : W65 m) (h87 : W87 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h166 : W166 m) (h186 : W186 m) (h197 : W197 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1614 (r624 m) (Seeds.swap_last h20) (Seeds.swap_last h72) h39 h7 h28 (Seeds.swap_first h120))
    (fun h73 => t13443 ctx m h0 h7 h20 h39 h65 h73 h120 h136 h139 h146 h166 h186 h197)
    (fun h74 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h75 => ctx.cL0 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) h87)
    (fun h76 => ctx.cL1 (r2089 m) (Seeds.swap_last h76) (Seeds.swap_last h136))
    (fun h77 => ctx.cL20 (r3141 m) (Seeds.swap_first h87) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h77)))

theorem t13445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h40 : W40 m) (h49 : W49 m) (h87 : W87 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h186 : W186 m) (h197 : W197 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1622 (r2074 m) h136 (Seeds.swap_last (Seeds.swap_first h150)) (Seeds.swap_last (Seeds.swap_first h20)) (Seeds.swap_first h197) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h40)))
    (fun h151 => ctx.cL1122 (r4447 m) (Seeds.swap_first h40) (Seeds.swap_first h20) (Seeds.swap_last h151) (Seeds.swap_last (Seeds.swap_first h197)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h152 => ctx.cL1 (r1361 m) h146 h152)
    (fun h153 => ctx.cL1623 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 (Seeds.swap_last h20) (Seeds.swap_first h139) h153 h49)
    (fun h154 => ctx.cL1 (r2075 m) h136 h154)
    (fun h155 => ctx.cL1624 (r1791 m) (Seeds.swap_last h186) (Seeds.swap_last h136) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h155)) (Seeds.swap_first h139))

theorem t13446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h40 : W40 m) (h65 : W65 m) (h87 : W87 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h186 : W186 m) (h197 : W197 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1621 (r830 m) (Seeds.swap_last (Seeds.swap_first h48)) h40 h20 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65))
    (fun h49 => t13445 ctx m h0 h7 h20 h40 h49 h87 h120 h136 h139 h146 h186 h197)
    (fun h50 => ctx.cL1 (r603 m) h20 h50)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1329 m) h40 h52)
    (fun h53 => ctx.cL0 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) h40)

theorem t13447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h65 : W65 m) (h87 : W87 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h166 : W166 m) (h186 : W186 m) (h197 : W197 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1613 (r127 m) h7 h0 (Seeds.swap_last h20) (Seeds.swap_first h65) h87 h37)
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => t13444 ctx m h0 h7 h20 h28 h39 h65 h87 h120 h136 h139 h146 h166 h186 h197)
    (fun h40 => t13446 ctx m h0 h7 h20 h28 h40 h65 h87 h120 h136 h139 h146 h186 h197)
    (fun h41 => ctx.cL1 (r2787 m) (Seeds.swap_last h41) h166)

theorem t13448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h65 : W65 m) (h87 : W87 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h166 : W166 m) (h186 : W186 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1793 m) (Seeds.swap_last h186) (Seeds.swap_last h192))
    (fun h193 => ctx.cL1610 (r1791 m) (Seeds.swap_last h186) (Seeds.swap_last h136) h193 (Seeds.swap_first h120) (Seeds.swap_first h146) (Seeds.swap_first h139))
    (fun h194 => ctx.cL1 (r2099 m) (Seeds.swap_last h136) h194)
    (fun h195 => ctx.cL1611 (r897 m) (Seeds.swap_last h120) h139 h146 h136 h166 h195)
    (fun h196 => ctx.cL1612 (r897 m) (Seeds.swap_last h120) h139 h146 h136 h186 h196)
    (fun h197 => t13447 ctx m h0 h7 h20 h28 h65 h87 h120 h136 h139 h146 h166 h186 h197)

theorem t13449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h65 : W65 m) (h87 : W87 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h166 : W166 m) : False :=
  branch31 m
    (fun h186 => t13448 ctx m h0 h7 h20 h28 h65 h87 h120 h136 h139 h146 h166 h186)
    (fun h187 => ctx.cL1625 (r4479 m) (Seeds.swap_first h146) (Seeds.swap_first h136) (Seeds.swap_first h166) (Seeds.swap_last h187) (Seeds.swap_last h120))
    (fun h188 => ctx.cL1 (r2097 m) (Seeds.swap_last h136) h188)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL20 (r899 m) (Seeds.swap_last h120) h146 h190)
    (fun h191 => ctx.cL1626 (r4761 m) (Seeds.swap_last (Seeds.swap_first h166)) (Seeds.swap_last (Seeds.swap_first h191)) (Seeds.swap_last (Seeds.swap_first h136)) h120 (Seeds.swap_first h139))

theorem t13450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) (h166 : W166 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL49 (r1 m) h0 h7 h20 h28 h85 h120)
    (fun h86 => ctx.cL1 (r627 m) (Seeds.swap_last h20) h86)
    (fun h87 => t13449 ctx m h0 h7 h20 h28 h65 h87 h120 h136 h139 h146 h166)
    (fun h88 => ctx.cL1627 (r1 m) h0 h7 h28 h88 h120 h166)
    (fun h89 => ctx.cL1628 (r130 m) h7 (Seeds.swap_last h20) h89 (Seeds.swap_first h65) h28 (Seeds.swap_last (Seeds.swap_first h120)))

theorem t13451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h136 : W136 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1606 (r1026 m) h162 (Seeds.swap_last h28) h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h20))
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL0 (r1595 m) (Seeds.swap_first h120) h136 h164)
    (fun h165 => t13441 ctx m h0 h7 h28 h65 h120 h136 h139 h146 h165)
    (fun h166 => t13450 ctx m h0 h7 h20 h28 h65 h120 h136 h139 h146 h166)
    (fun h167 => ctx.cL20 (r1595 m) (Seeds.swap_first h120) h136 h167)

theorem t13452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL1604 (r1 m) h0 h7 h20 h28 h65 h133)
    (fun h134 => ctx.cL1 (r1353 m) h134 h146)
    (fun h135 => ctx.cL1605 (r1594 m) (Seeds.swap_first h120) h135 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h20)) (Seeds.swap_last h65) (Seeds.swap_last h28))
    (fun h136 => t13451 ctx m h0 h7 h20 h28 h65 h120 h136 h139 h146)
    (fun h137 => ctx.cL20 (r5 m) h0 h20 h137)

theorem t13453 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h23 : W23 m) (h32 : W32 m) (h46 : W46 m) (h49 : W49 m) (h80 : W80 m) (h87 : W87 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1634 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 h80 h23 h46 (Seeds.swap_last h54))
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL1635 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 h46 h49 h56)
    (fun h57 => ctx.cL1 (r1217 m) h46 h57)
    (fun h58 => ctx.cL0 (r1577 m) (Seeds.swap_first h15) (Seeds.swap_last h23) h58)
    (fun h59 => ctx.cL20 (r1577 m) (Seeds.swap_first h15) (Seeds.swap_last h23) (Seeds.swap_last h59))

theorem t13454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h23 : W23 m) (h28 : W28 m) (h46 : W46 m) (h49 : W49 m) (h65 : W65 m) (h80 : W80 m) (h87 : W87 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1633 (r26 m) (Seeds.swap_last h0) h31 h28 h7 h46 h80)
    (fun h32 => t13453 ctx m h7 h15 h23 h32 h46 h49 h80 h87)
    (fun h33 => ctx.cL1636 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h65)) h28 h33)
    (fun h34 => ctx.cL1 (r1209 m) h34 h46)
    (fun h35 => ctx.cL1637 m h0 h7 h15 h28 h35 h65 h120)

theorem t13455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h23 : W23 m) (h28 : W28 m) (h49 : W49 m) (h65 : W65 m) (h80 : W80 m) (h87 : W87 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1632 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h23 h80 h42 h49)
    (fun h43 => ctx.cL1 (r377 m) h43 h49)
    (fun h44 => ctx.cL1 (r553 m) (Seeds.swap_last h44) (Seeds.swap_last h80))
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => t13454 ctx m h0 h7 h15 h23 h28 h46 h49 h65 h80 h87 h120)
    (fun h47 => ctx.cL1081 (r4081 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h15) (Seeds.swap_last h7))

theorem t13456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h49 : W49 m) (h65 : W65 m) (h80 : W80 m) (h87 : W87 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => ctx.cL20 (r517 m) h80 (Seeds.swap_last h12) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h15 => t13455 ctx m h0 h7 h15 h23 h28 h49 h65 h80 h87 h120 h139)
    (fun h16 => ctx.cL1638 (r3637 m) (Seeds.swap_first h80) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)) h23 h49)
    (fun h17 => ctx.cL1639 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 h80 h23 h17 h49)

theorem t13457 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h83 : W83 m) (h87 : W87 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r75 m) (Seeds.swap_last h12) (Seeds.swap_last h42))
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL1640 (r782 m) (Seeds.swap_first h42) h28 h7 h14 h83 (Seeds.swap_first h65))
    (fun h15 => ctx.cL280 (r64 m) h42 h49 h15 (Seeds.swap_first h87))
    (fun h16 => ctx.cL329 (r805 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))
    (fun h17 => ctx.cL1641 (r1449 m) (Seeds.swap_first h7) h17 h23 (Seeds.swap_last h83) h139 h42)

theorem t13458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h49 : W49 m) (h65 : W65 m) (h83 : W83 m) (h87 : W87 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => t13457 ctx m h7 h23 h28 h42 h49 h65 h83 h87 h139)
    (fun h43 => ctx.cL1 (r377 m) h43 h49)
    (fun h44 => ctx.cL329 (r4087 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h7))
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1373 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_last h46) (Seeds.swap_last h65) (Seeds.swap_last h83))
    (fun h47 => ctx.cL1 (r3361 m) h47 h83)

theorem t13459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h49 : W49 m) (h65 : W65 m) (h87 : W87 m) (h120 : W120 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1631 (r1819 m) h87 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h79) (Seeds.swap_first h146) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h49)))
    (fun h80 => t13456 ctx m h0 h7 h23 h28 h49 h65 h80 h87 h120 h139)
    (fun h81 => ctx.cL1 (r1817 m) h81 h87)
    (fun h82 => ctx.cL794 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h82))
    (fun h83 => t13458 ctx m h0 h7 h23 h28 h49 h65 h83 h87 h120 h139)

theorem t13460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h49 : W49 m) (h65 : W65 m) (h72 : W72 m) (h120 : W120 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r225 m) (Seeds.swap_last h72) (Seeds.swap_last h84))
    (fun h85 => ctx.cL1 (r457 m) (Seeds.swap_last h49) (Seeds.swap_last h85))
    (fun h86 => ctx.cL20 (r173 m) (Seeds.swap_last h7) h86 h146)
    (fun h87 => t13459 ctx m h0 h7 h23 h28 h49 h65 h87 h120 h139 h146)
    (fun h88 => ctx.cL1 (r2043 m) h23 h88)
    (fun h89 => ctx.cL1642 (r127 m) h7 h0 h23 (Seeds.swap_first h65) h89 h72)

theorem t13461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h49 : W49 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch12 m
    (fun h72 => t13460 ctx m h0 h7 h23 h28 h49 h65 h72 h120 h139 h146)
    (fun h73 => ctx.cL1643 (r2900 m) (Seeds.swap_first h49) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h73))
    (fun h74 => ctx.cL195 (r4350 m) (Seeds.swap_first h74) (Seeds.swap_first h23) (Seeds.swap_last h49) h0 (Seeds.swap_first h120))
    (fun h75 => ctx.cL1644 (r127 m) h7 h0 h23 h75 h28 h146)
    (fun h76 => ctx.cL1 (r2041 m) h23 h76)
    (fun h77 => ctx.cL1645 (r4586 m) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_first h146) (Seeds.swap_last (Seeds.swap_first h77)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h65)) h28)

theorem t13462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch8 m
    (fun h48 => L1630 ctx (r4476 m) (Seeds.swap_first h146) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h48)) (Seeds.swap_last h120) (Seeds.swap_first h0) h28 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h49 => t13461 ctx m h0 h7 h23 h28 h49 h65 h120 h139 h146)
    (fun h50 => ctx.cL0 (r1451 m) (Seeds.swap_first h7) h23 h50)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1393 m) (Seeds.swap_last h52) (Seeds.swap_last h146))
    (fun h53 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t13463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h146 : W146 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t13452 ctx m h0 h7 h20 h28 h65 h120 h139 h146)
    (fun h21 => ctx.cL1629 (r1580 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_first h0) h146 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h65)) h28)
    (fun h22 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h23 => t13462 ctx m h0 h7 h23 h28 h65 h120 h139 h146)

theorem t13464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h38 : W38 m) (h48 : W48 m) (h72 : W72 m) (h86 : W86 m) (h91 : W91 m) (h139 : W139 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r113 m) (Seeds.swap_last h48) (Seeds.swap_last h54))
    (fun h55 => ctx.cL1 (r577 m) (Seeds.swap_last h55) (Seeds.swap_last h91))
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL1648 (r829 m) (Seeds.swap_last (Seeds.swap_first h48)) h22 h57 h7 h139 (Seeds.swap_last h86))
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL1649 (r4327 m) (Seeds.swap_first h38) (Seeds.swap_first h22) (Seeds.swap_first h59) (Seeds.swap_last h72) (Seeds.swap_last h91) (Seeds.swap_last h0))

theorem t13465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h38 : W38 m) (h48 : W48 m) (h72 : W72 m) (h86 : W86 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r227 m) (Seeds.swap_last h72) (Seeds.swap_last h90))
    (fun h91 => t13464 ctx m h0 h7 h22 h38 h48 h72 h86 h91 h139)
    (fun h92 => ctx.cL1 (r641 m) h86 h92)
    (fun h93 => ctx.cL1650 (r829 m) (Seeds.swap_last (Seeds.swap_first h48)) h22 h7 (Seeds.swap_first h147) (Seeds.swap_last h86) h93)
    (fun h94 => ctx.cL1651 (r3166 m) (Seeds.swap_first h147) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_first h48) (Seeds.swap_last h94))
    (fun h95 => ctx.cL1652 (r3166 m) (Seeds.swap_first h147) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last h22) (Seeds.swap_last (Seeds.swap_first h95)))

theorem t13466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h86 : W86 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch12 m
    (fun h72 => t13465 ctx m h0 h7 h22 h38 h48 h72 h86 h139 h147)
    (fun h73 => ctx.cL1653 (r1 m) h0 h7 h22 h28 h65 h73)
    (fun h74 => ctx.cL1 (r633 m) h74 h86)
    (fun h75 => ctx.cL1616 (r828 m) (Seeds.swap_last (Seeds.swap_first h48)) h22 h38 h7 (Seeds.swap_first h0) h75)
    (fun h76 => ctx.cL1647 (r1 m) h0 h7 h22 h28 h48 h76)
    (fun h77 => ctx.cL20 (r4359 m) (Seeds.swap_first h86) (Seeds.swap_first h77) (Seeds.swap_first h65))

theorem t13467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h86 : W86 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL1647 (r28 m) (Seeds.swap_last h0) h37 h28 h22 (Seeds.swap_last h48) h65)
    (fun h38 => t13466 ctx m h0 h7 h22 h28 h38 h48 h65 h86 h139 h147)
    (fun h39 => ctx.cL1314 (r828 m) (Seeds.swap_last (Seeds.swap_first h48)) h22 h39 h7 h28 (Seeds.swap_last h86))
    (fun h40 => ctx.cL1 (r1321 m) h22 h40)
    (fun h41 => ctx.cL672 (r1 m) h0 h7 h22 h28 h41 h65)

theorem t13468 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h38 : W38 m) (h43 : W43 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h106 : W106 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1657 (r789 m) (Seeds.swap_first h48) h28 h43 h38 (Seeds.swap_first h106) h96)
    (fun h97 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h98 => ctx.cL20 (r1131 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1658 (r2265 m) (Seeds.swap_last (Seeds.swap_first h73)) h106 h65 h100 h86)
    (fun h101 => ctx.cL0 (r1131 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h101))

theorem t13469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h38 : W38 m) (h43 : W43 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h106 : W106 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1656 (r24 m) (Seeds.swap_last h0) h43 h65 h156)
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => t13468 ctx m h28 h38 h43 h48 h65 h73 h86 h106 h158)
    (fun h159 => ctx.cL18 (r1725 m) h135 h147 h159)
    (fun h160 => ctx.cL1659 (r126 m) h7 h0 (Seeds.swap_first h65) h43 h139 h160)
    (fun h161 => ctx.cL1660 (r609 m) h38 (Seeds.swap_last h48) (Seeds.swap_first h106) h43 h161)

theorem t13470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h47 : W47 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h106 : W106 m) (h120 : W120 m) (h139 : W139 m) (h191 : W191 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1661 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)) h0)
    (fun h80 => ctx.cL1662 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) h80 h47)
    (fun h81 => ctx.cL1663 (r3385 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h7) (Seeds.swap_first h48) (Seeds.swap_last h23))
    (fun h82 => ctx.cL753 (r2265 m) (Seeds.swap_last (Seeds.swap_first h73)) h106 h65 (Seeds.swap_last (Seeds.swap_first h191)) h82)
    (fun h83 => ctx.cL1 (r3361 m) h47 h83)

theorem t13471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h106 : W106 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) (h191 : W191 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1 (r65 m) h42 h48)
    (fun h43 => t13469 ctx m h0 h7 h28 h38 h43 h48 h65 h73 h86 h106 h135 h139 h147)
    (fun h44 => ctx.cL342 m h0 h7 h44 h139)
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1516 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) (Seeds.swap_last h7) h46 (Seeds.swap_first h139))
    (fun h47 => t13470 ctx m h0 h7 h23 h28 h47 h48 h65 h73 h86 h106 h120 h139 h191)

theorem t13472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h106 : W106 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1785 m) (Seeds.swap_last h135) (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1905 m) (Seeds.swap_last h147) (Seeds.swap_last h187))
    (fun h188 => ctx.cL1625 (r2265 m) (Seeds.swap_last (Seeds.swap_first h73)) h106 h65 (Seeds.swap_first h188) h86)
    (fun h189 => ctx.cL0 (r2505 m) (Seeds.swap_last (Seeds.swap_first h135)) h189 (Seeds.swap_last h147))
    (fun h190 => ctx.cL20 (r2573 m) (Seeds.swap_last h65) (Seeds.swap_last h190) (Seeds.swap_last h86))
    (fun h191 => t13471 ctx m h0 h7 h23 h28 h38 h48 h65 h73 h86 h106 h120 h135 h139 h147 h191)

theorem t13473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) (h165 : W165 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r345 m) (Seeds.swap_last h73) (Seeds.swap_last h102))
    (fun h103 => ctx.cL746 (r609 m) h38 (Seeds.swap_last h48) (Seeds.swap_last h103) h28 (Seeds.swap_last h165))
    (fun h104 => ctx.cL1 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => t13472 ctx m h0 h7 h23 h28 h38 h48 h65 h73 h86 h106 h120 h135 h139 h147)
    (fun h107 => ctx.cL20 (r4371 m) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_first h107) h28)

theorem t13474 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h48 : W48 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h139 : W139 m) (h152 : W152 m) (h188 : W188 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1666 (r171 m) (Seeds.swap_last h7) h79 h86 h23 h48 h152)
    (fun h80 => ctx.cL1667 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) (Seeds.swap_first h152) (Seeds.swap_last h7) h80)
    (fun h81 => ctx.cL1668 (r1813 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139) h23 h152 h48)
    (fun h82 => ctx.cL1198 (r2949 m) (Seeds.swap_first h103) (Seeds.swap_first h65) (Seeds.swap_last h86) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h188)))
    (fun h83 => ctx.cL1669 (r2949 m) (Seeds.swap_first h103) (Seeds.swap_first h65) (Seeds.swap_last h86) h83 (Seeds.swap_last (Seeds.swap_first h188)))

theorem t13475 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h48 : W48 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) (h188 : W188 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1664 (r2127 m) (Seeds.swap_last h188) (Seeds.swap_last h147) (Seeds.swap_last h135) (Seeds.swap_last (Seeds.swap_first h150)) (Seeds.swap_first h139))
    (fun h151 => ctx.cL1665 (r1725 m) h135 (Seeds.swap_first h120) h188 h151 h139)
    (fun h152 => t13474 ctx m h7 h23 h48 h65 h86 h103 h139 h152 h188)
    (fun h153 => ctx.cL1670 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) (Seeds.swap_last h153) (Seeds.swap_last h7) (Seeds.swap_first h139))
    (fun h154 => ctx.cL1 (r2069 m) (Seeds.swap_last h23) h154)
    (fun h155 => ctx.cL1671 (r897 m) (Seeds.swap_last h120) h139 h155 (Seeds.swap_last h188))

theorem t13476 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h43 : W43 m) (h48 : W48 m) (h86 : W86 m) (h103 : W103 m) (h139 : W139 m) (h165 : W165 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r473 m) (Seeds.swap_last h103) (Seeds.swap_last h114))
    (fun h115 => ctx.cL1672 (r377 m) h43 h48 (Seeds.swap_first h28) h115 (Seeds.swap_last h103) h39)
    (fun h116 => ctx.cL1 (r683 m) (Seeds.swap_last h86) h116)
    (fun h117 => ctx.cL1673 (r789 m) (Seeds.swap_first h48) h28 h43 h39 (Seeds.swap_first h165) (Seeds.swap_last h103) h117)
    (fun h118 => ctx.cL1674 (r4402 m) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_first h118) (Seeds.swap_last h48) (Seeds.swap_first h23) (Seeds.swap_last h7) (Seeds.swap_first h139))
    (fun h119 => ctx.cL1675 (r376 m) h43 h48 (Seeds.swap_last h7) h119 (Seeds.swap_last h86) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t13477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h47 : W47 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h139 : W139 m) (h191 : W191 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1676 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h103) (Seeds.swap_last h73) (Seeds.swap_first h65) h79 (Seeds.swap_first h191))
    (fun h80 => ctx.cL1662 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) h80 h47)
    (fun h81 => ctx.cL1663 (r3385 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h7) (Seeds.swap_first h48) (Seeds.swap_last h23))
    (fun h82 => ctx.cL1290 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h82) h47 (Seeds.swap_last h0))
    (fun h83 => ctx.cL1 (r3361 m) h47 h83)

theorem t13478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h139 : W139 m) (h165 : W165 m) (h191 : W191 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1 (r65 m) h42 h48)
    (fun h43 => t13476 ctx m h7 h23 h28 h39 h43 h48 h86 h103 h139 h165)
    (fun h44 => ctx.cL342 m h0 h7 h44 h139)
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.cL1516 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) (Seeds.swap_last h7) h46 (Seeds.swap_first h139))
    (fun h47 => t13477 ctx m h0 h7 h23 h28 h47 h48 h65 h73 h86 h103 h120 h139 h191)

theorem t13479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) (h165 : W165 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1785 m) (Seeds.swap_last h135) (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1905 m) (Seeds.swap_last h147) (Seeds.swap_last h187))
    (fun h188 => t13475 ctx m h7 h23 h48 h65 h86 h103 h120 h135 h139 h147 h188)
    (fun h189 => ctx.cL0 (r2505 m) (Seeds.swap_last (Seeds.swap_first h135)) h189 (Seeds.swap_last h147))
    (fun h190 => ctx.cL20 (r2573 m) (Seeds.swap_last h65) (Seeds.swap_last h190) (Seeds.swap_last h86))
    (fun h191 => t13478 ctx m h0 h7 h23 h28 h39 h48 h65 h73 h86 h103 h120 h139 h165 h191)

theorem t13480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) (h165 : W165 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r345 m) (Seeds.swap_last h73) (Seeds.swap_last h102))
    (fun h103 => t13479 ctx m h0 h7 h23 h28 h39 h48 h65 h73 h86 h103 h120 h135 h139 h147 h165)
    (fun h104 => ctx.cL1 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL746 (r789 m) (Seeds.swap_first h48) h28 h39 (Seeds.swap_first h165) (Seeds.swap_first h106))
    (fun h107 => ctx.cL20 (r981 m) h39 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h107)))

theorem t13481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) (h165 : W165 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL20 (r111 m) (Seeds.swap_last h48) h37 (Seeds.swap_first h165))
    (fun h38 => t13473 ctx m h0 h7 h23 h28 h38 h48 h65 h73 h86 h120 h135 h139 h147 h165)
    (fun h39 => t13480 ctx m h0 h7 h23 h28 h39 h48 h65 h73 h86 h120 h135 h139 h147 h165)
    (fun h40 => ctx.cL1677 (r1 m) h0 h7 h28 h40 h73 h86)
    (fun h41 => ctx.cL329 (r2263 m) (Seeds.swap_last (Seeds.swap_first h73)) h41 (Seeds.swap_last h0) (Seeds.swap_first h23))

theorem t13482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h120 : W120 m) (h135 : W135 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch27 m
    (fun h162 => ctx.cL20 (r2391 m) (Seeds.swap_last (Seeds.swap_first h162)) (Seeds.swap_first h135) (Seeds.swap_first h147))
    (fun h163 => ctx.cL20 (r3111 m) (Seeds.swap_last (Seeds.swap_first h163)) (Seeds.swap_first h147) (Seeds.swap_first h135))
    (fun h164 => ctx.cL1655 (r127 m) h7 h0 h23 h73 h28 (Seeds.swap_last h164))
    (fun h165 => t13481 ctx m h0 h7 h23 h28 h48 h65 h73 h86 h120 h135 h139 h147 h165)
    (fun h166 => ctx.cL20 (r2799 m) h166 (Seeds.swap_last (Seeds.swap_first h135)) (Seeds.swap_last (Seeds.swap_first h147)))
    (fun h167 => ctx.cL20 (r3519 m) h167 (Seeds.swap_last (Seeds.swap_first h147)) (Seeds.swap_last (Seeds.swap_first h135)))

theorem t13483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h73 : W73 m) (h86 : W86 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL0 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_first h133))
    (fun h134 => ctx.cL20 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h134)))
    (fun h135 => t13482 ctx m h0 h7 h23 h28 h48 h65 h73 h86 h120 h135 h139 h147)
    (fun h136 => ctx.cL1 (r2065 m) (Seeds.swap_last h23) h136)
    (fun h137 => ctx.cL1678 (r1 m) h0 h7 h28 h65 h73 h137)

theorem t13484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h66 : W66 m) (h133 : W133 m) (h166 : W166 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1145 (r1519 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) h23 (Seeds.swap_first h133) (Seeds.swap_last h31))
    (fun h32 => ctx.cL1683 (r29 m) (Seeds.swap_last h0) h38 h32 h23 h66 h133)
    (fun h33 => ctx.cL20 (r1519 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => ctx.cL1669 (r789 m) (Seeds.swap_first h48) h28 h38 h34 (Seeds.swap_first h166))
    (fun h35 => ctx.cL1198 (r789 m) (Seeds.swap_first h48) h28 h38 (Seeds.swap_last h35) (Seeds.swap_first h166))

theorem t13485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h66 : W66 m) (h86 : W86 m) (h133 : W133 m) (h139 : W139 m) (h166 : W166 m) (h200 : W200 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL1292 (r4650 m) (Seeds.swap_first h200) (Seeds.swap_first h86) (Seeds.swap_last h48) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => t13484 ctx m h0 h15 h23 h28 h38 h48 h66 h133 h166)
    (fun h16 => ctx.cL1684 m h0 h7 h16 h28 h65 h66 h139)
    (fun h17 => ctx.cL1685 (r4563 m) (Seeds.swap_first h23) (Seeds.swap_first h86) (Seeds.swap_first h200) (Seeds.swap_first h7) h17 h139)

theorem t13486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h133 : W133 m) (h139 : W139 m) (h166 : W166 m) (h200 : W200 m) : False :=
  branch11 m
    (fun h66 => t13485 ctx m h0 h7 h23 h28 h38 h48 h65 h66 h86 h133 h139 h166 h200)
    (fun h67 => ctx.cL501 (r2201 m) (Seeds.swap_first h67) (Seeds.swap_first h75) h65 h103 h86 (Seeds.swap_last h200))
    (fun h68 => ctx.cL853 (r3251 m) (Seeds.swap_first h65) (Seeds.swap_first h103) h200 (Seeds.swap_first h75) (Seeds.swap_last h68))
    (fun h69 => ctx.cL1 (r1697 m) h69 h75)
    (fun h70 => ctx.cL1686 (r471 m) (Seeds.swap_last h103) (Seeds.swap_last h86) (Seeds.swap_first h65) (Seeds.swap_first h75) h70 (Seeds.swap_first h200))
    (fun h71 => ctx.cL502 (r471 m) (Seeds.swap_last h103) (Seeds.swap_last h86) (Seeds.swap_first h65) (Seeds.swap_first h75) h71 (Seeds.swap_first h200))

theorem t13487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h133 : W133 m) (h139 : W139 m) (h147 : W147 m) (h166 : W166 m) : False :=
  branch33 m
    (fun h198 => ctx.cL1 (r1907 m) (Seeds.swap_last h147) (Seeds.swap_last h198))
    (fun h199 => ctx.cL1682 (r4357 m) (Seeds.swap_first h86) (Seeds.swap_first h23) (Seeds.swap_last h48) (Seeds.swap_last h199) (Seeds.swap_last h7) (Seeds.swap_first h139))
    (fun h200 => t13486 ctx m h0 h7 h23 h28 h38 h48 h65 h75 h86 h103 h133 h139 h166 h200)
    (fun h201 => ctx.cL1660 (r1005 m) h133 h120 h166 h139 h201)
    (fun h202 => ctx.cL1671 (r1119 m) h139 (Seeds.swap_last h120) h166 h202)
    (fun h203 => ctx.cL1687 (r471 m) (Seeds.swap_last h103) (Seeds.swap_last h86) (Seeds.swap_first h65) (Seeds.swap_first h75) (Seeds.swap_last (Seeds.swap_first h203)))

theorem t13488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h133 : W133 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1065 m) (Seeds.swap_last h133) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL1681 (r788 m) (Seeds.swap_first h48) h28 h7 h38 (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h164))
    (fun h165 => ctx.cL20 (r2385 m) (Seeds.swap_last (Seeds.swap_first h133)) h165 h147)
    (fun h166 => t13487 ctx m h0 h7 h23 h28 h38 h48 h65 h75 h86 h103 h120 h133 h139 h147 h166)
    (fun h167 => ctx.cL20 (r3053 m) (Seeds.swap_last (Seeds.swap_first h28)) h167 h38)

theorem t13489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => t13488 ctx m h0 h7 h23 h28 h38 h48 h65 h75 h86 h103 h120 h133 h139 h147)
    (fun h134 => ctx.cL0 (r29 m) (Seeds.swap_last h0) h38 (Seeds.swap_last h134))
    (fun h135 => ctx.cL1 (r1777 m) (Seeds.swap_last h75) (Seeds.swap_last h135))
    (fun h136 => ctx.cL1 (r2065 m) (Seeds.swap_last h23) h136)
    (fun h137 => ctx.cL1688 (r127 m) h7 h0 h23 h48 h103 (Seeds.swap_last h137))

theorem t13490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h38 : W38 m) (h48 : W48 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1680 (r788 m) (Seeds.swap_first h48) h28 h7 (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h147) h102)
    (fun h103 => t13489 ctx m h0 h7 h23 h28 h38 h48 h65 h75 h86 h103 h120 h139 h147)
    (fun h104 => ctx.cL1 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL1689 (r2066 m) (Seeds.swap_last h23) (Seeds.swap_last h147) (Seeds.swap_last h75) (Seeds.swap_first h7) (Seeds.swap_first h106) h28)
    (fun h107 => ctx.cL20 (r4371 m) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_first h107) h28)

theorem t13491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL1679 (r28 m) (Seeds.swap_last h0) h37 h28 h23 (Seeds.swap_last h48) h120)
    (fun h38 => t13490 ctx m h0 h7 h23 h28 h38 h48 h65 h75 h86 h120 h139 h147)
    (fun h39 => ctx.cL20 (r2041 m) h23 (Seeds.swap_last h75) (Seeds.swap_last h39))
    (fun h40 => ctx.cL1690 (r127 m) h7 h0 h23 h28 h40 h147)
    (fun h41 => ctx.cL0 (r2041 m) h23 (Seeds.swap_last h75) (Seeds.swap_first h41))

theorem t13492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h86 : W86 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch12 m
    (fun h72 => L1654 ctx (r788 m) (Seeds.swap_first h48) h28 h7 (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h120) (Seeds.swap_last h72))
    (fun h73 => t13483 ctx m h0 h7 h23 h28 h48 h65 h73 h86 h120 h139 h147)
    (fun h74 => ctx.cL1 (r633 m) h74 h86)
    (fun h75 => t13491 ctx m h0 h7 h23 h28 h48 h65 h75 h86 h120 h139 h147)
    (fun h76 => ctx.cL1 (r2041 m) h23 h76)
    (fun h77 => ctx.cL20 (r4359 m) (Seeds.swap_first h86) (Seeds.swap_first h77) (Seeds.swap_first h65))

theorem t13493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h86 : W86 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r99 m) (Seeds.swap_last h18) (Seeds.swap_last h48))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r627 m) (Seeds.swap_last h20) h86)
    (fun h21 => ctx.cL1625 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h147 h86 (Seeds.swap_last (Seeds.swap_first h48)))
    (fun h22 => t13467 ctx m h0 h7 h22 h28 h48 h65 h86 h139 h147)
    (fun h23 => t13492 ctx m h0 h7 h23 h28 h48 h65 h86 h120 h139 h147)

theorem t13494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h48 : W48 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1646 (r402 m) h85 (Seeds.swap_last h7) (Seeds.swap_first h65) h48 (Seeds.swap_first h28) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h86 => t13493 ctx m h0 h7 h28 h48 h65 h86 h120 h139 h147)
    (fun h87 => ctx.cL1 (r1897 m) (Seeds.swap_last h87) (Seeds.swap_last h147))
    (fun h88 => ctx.cL1691 (r1844 m) h147 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h88) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h89 => ctx.cL1692 (r3528 m) (Seeds.swap_last h89) (Seeds.swap_last (Seeds.swap_first h147)) h48 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h28) h0)

theorem t13495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h147 : W147 m) : False :=
  branch8 m
    (fun h48 => t13494 ctx m h0 h7 h28 h48 h65 h120 h139 h147)
    (fun h49 => ctx.cL0 (r379 m) h49 (Seeds.swap_last h7) (Seeds.swap_first h147))
    (fun h50 => ctx.cL20 (r1843 m) h147 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h50)))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1693 (r1618 m) (Seeds.swap_last (Seeds.swap_first h120)) h147 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h52))
    (fun h53 => ctx.cL1694 (r1618 m) (Seeds.swap_last (Seeds.swap_first h120)) h147 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h28) (Seeds.swap_last h53))

theorem t13496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h120 : W120 m) (h139 : W139 m) (h178 : W178 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1 (r401 m) h79 h85)
    (fun h80 => ctx.cL1700 (r4443 m) (Seeds.swap_first h22) (Seeds.swap_first h50) (Seeds.swap_first h178) h139 h80)
    (fun h81 => ctx.cL1701 (r1813 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139) (Seeds.swap_last h22) (Seeds.swap_last h50) (Seeds.swap_last h178))
    (fun h82 => ctx.cL794 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h82))
    (fun h83 => ctx.cL140 (r4443 m) (Seeds.swap_first h22) (Seeds.swap_first h50) (Seeds.swap_first h178) h7 h83)

theorem t13497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h106 : W106 m) (h120 : W120 m) (h137 : W137 m) (h139 : W139 m) (h148 : W148 m) (h162 : W162 m) (h170 : W170 m) : False :=
  branch29 m
    (fun h174 => ctx.cL1 (r1163 m) (Seeds.swap_last h139) h174)
    (fun h175 => ctx.cL1699 (r1391 m) h170 (Seeds.swap_last h162) (Seeds.swap_first h137) (Seeds.swap_last h175) (Seeds.swap_first h148) h120)
    (fun h176 => ctx.cL1 (r1433 m) (Seeds.swap_last h170) (Seeds.swap_last h176))
    (fun h177 => ctx.cL30 (r1133 m) (Seeds.swap_last h28) h162 h50 h177 h170 (Seeds.swap_last h106))
    (fun h178 => t13496 ctx m h0 h7 h22 h28 h50 h65 h85 h120 h139 h178)
    (fun h179 => ctx.cL1702 (r1121 m) h139 h148 h179 h162)

theorem t13498 (ctx : Inputs G) (m : Model G) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h106 : W106 m) (h162 : W162 m) (h173 : W173 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1693 (r617 m) h50 (Seeds.swap_last h54) (Seeds.swap_last h37) (Seeds.swap_first h106) h28 (Seeds.swap_first h173))
    (fun h55 => ctx.cL1619 (r2773 m) h106 (Seeds.swap_last (Seeds.swap_first h37)) (Seeds.swap_last (Seeds.swap_first h162)) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_last h55))
    (fun h56 => ctx.cL1 (r617 m) h50 h56)
    (fun h57 => ctx.cL1704 (r2259 m) (Seeds.swap_last (Seeds.swap_first h37)) h106 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h173)) h50 h57)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL1 (r4227 m) (Seeds.swap_last h59) h173)

theorem t13499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h106 : W106 m) (h120 : W120 m) (h137 : W137 m) (h139 : W139 m) (h148 : W148 m) (h162 : W162 m) (h191 : W191 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1 (r1073 m) (Seeds.swap_last h162) (Seeds.swap_last h168))
    (fun h169 => ctx.cL1698 (r2391 m) (Seeds.swap_last (Seeds.swap_first h162)) h137 h169 h120 (Seeds.swap_last (Seeds.swap_first h191)) (Seeds.swap_first h148) h139)
    (fun h170 => t13497 ctx m h0 h7 h22 h28 h50 h65 h85 h106 h120 h137 h139 h148 h162 h170)
    (fun h171 => ctx.cL1703 (r1119 m) h139 (Seeds.swap_last h120) h162 (Seeds.swap_first h171) h191)
    (fun h172 => ctx.cL1 (r2795 m) h137 h172)
    (fun h173 => t13498 ctx m h22 h28 h37 h50 h106 h162 h173)

theorem t13500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h106 : W106 m) (h120 : W120 m) (h137 : W137 m) (h139 : W139 m) (h148 : W148 m) (h162 : W162 m) : False :=
  branch31 m
    (fun h186 => ctx.cL0 (r1029 m) h162 h120 (Seeds.swap_first h186))
    (fun h187 => ctx.cL1697 (r1 m) h0 h7 h22 h37 h50 h187)
    (fun h188 => ctx.cL1 (r2121 m) (Seeds.swap_last h148) (Seeds.swap_last h188))
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL1 (r2817 m) (Seeds.swap_last h137) h190)
    (fun h191 => t13499 ctx m h0 h7 h22 h28 h37 h50 h65 h85 h106 h120 h137 h139 h148 h162 h191)

theorem t13501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h106 : W106 m) (h120 : W120 m) (h137 : W137 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch27 m
    (fun h162 => t13500 ctx m h0 h7 h22 h28 h37 h50 h65 h85 h106 h120 h137 h139 h148 h162)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL0 (r1619 m) (Seeds.swap_last (Seeds.swap_first h120)) h148 (Seeds.swap_last h164))
    (fun h165 => ctx.cL20 (r615 m) h50 (Seeds.swap_last h37) (Seeds.swap_last (Seeds.swap_first h165)))
    (fun h166 => ctx.cL1 (r2793 m) h137 h166)
    (fun h167 => ctx.cL1705 (r1 m) h0 h7 h28 h50 h167)

theorem t13502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h106 : W106 m) (h120 : W120 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL1696 (r1 m) h0 h7 h22 h28 h50 h133)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL329 (r29 m) (Seeds.swap_last h0) h37 h22 (Seeds.swap_first h135))
    (fun h136 => ctx.cL1 (r2073 m) h136 h148)
    (fun h137 => t13501 ctx m h0 h7 h22 h28 h37 h50 h65 h85 h106 h120 h137 h139 h148)

theorem t13503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h65 : W65 m) (h85 : W85 m) (h120 : W120 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h103 => ctx.cL1 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h103))
    (fun h104 => ctx.cL1 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => t13502 ctx m h0 h7 h22 h28 h37 h50 h65 h85 h106 h120 h139 h148)
    (fun h107 => ctx.cL329 (r4395 m) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_first h107) (Seeds.swap_last h37) (Seeds.swap_first h28))

theorem t13504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h50 : W50 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t13503 ctx m h0 h7 h22 h28 h37 h50 h65 h85 h120 h139 h148)
    (fun h86 => ctx.cL1 (r673 m) (Seeds.swap_last h50) (Seeds.swap_last h86))
    (fun h87 => ctx.cL1706 (r1818 m) h87 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last h50))
    (fun h88 => ctx.cL0 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h88 (Seeds.swap_last h50))
    (fun h89 => ctx.cL18 (r4467 m) (Seeds.swap_last (Seeds.swap_first h22)) (Seeds.swap_last (Seeds.swap_first h89)) h139)

theorem t13505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h37 : W37 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch8 m
    (fun h48 => ctx.cL20 (r67 m) h48 h7 (Seeds.swap_first h148))
    (fun h49 => ctx.cL20 (r379 m) h49 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h148)))
    (fun h50 => t13504 ctx m h0 h7 h22 h28 h37 h50 h65 h120 h139 h148)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1323 m) h22 h52)
    (fun h53 => ctx.cL20 (r4825 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h148)) (Seeds.swap_last h7))

theorem t13506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => t13505 ctx m h0 h7 h22 h28 h37 h65 h120 h139 h148)
    (fun h38 => ctx.cL18 (r1450 m) (Seeds.swap_first h7) h148 h38)
    (fun h39 => ctx.cL1302 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h22 h7 h120 h65)
    (fun h40 => ctx.cL1 (r1321 m) h22 h40)
    (fun h41 => ctx.cL672 (r1 m) h0 h7 h22 h28 h41 h65)

theorem t13507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h148 : W148 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h21 => ctx.cL1695 (r1580 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_first h0) h148 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h22 => t13506 ctx m h0 h7 h22 h28 h65 h120 h139 h148)
    (fun h23 => ctx.cL1 (r2067 m) (Seeds.swap_last h23) h148)

theorem t13508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r899 m) (Seeds.swap_last h120) h144)
    (fun h145 => ctx.cL1 (r1121 m) h139 h145)
    (fun h146 => t13463 ctx m h0 h7 h28 h65 h120 h139 h146)
    (fun h147 => t13495 ctx m h0 h7 h28 h65 h120 h139 h147)
    (fun h148 => t13507 ctx m h0 h7 h28 h65 h120 h139 h148)
    (fun h149 => ctx.cL1650 (r1 m) h0 h7 h28 h65 h120 h149)

theorem t13509 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h42 : W42 m) (h59 : W59 m) (h82 : W82 m) (h140 : W140 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1709 (r64 m) h42 h49 h7 h59 h21 (Seeds.swap_first h82))
    (fun h50 => ctx.cL1421 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h140 h50 (Seeds.swap_last (Seeds.swap_first h59)) (Seeds.swap_first h42))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1710 (r1333 m) h52 (Seeds.swap_last h21) (Seeds.swap_last (Seeds.swap_first h59)) (Seeds.swap_last h140) h82)
    (fun h53 => ctx.cL1702 (r784 m) (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h59) h21)

theorem t13510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h82 : W82 m) (h140 : W140 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL1 (r485 m) h14 h55)
    (fun h56 => ctx.cL1707 (r725 m) (Seeds.swap_first h0) h21 h14 h33 h56 h67)
    (fun h57 => ctx.cL18 (r863 m) h21 h57 h82)
    (fun h58 => ctx.cL1708 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h82 h140 h42 h58)
    (fun h59 => t13509 ctx m h7 h21 h28 h42 h59 h82 h140)

theorem t13511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h85 : W85 m) (h97 : W97 m) (h120 : W120 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1620 (r2228 m) (Seeds.swap_first h102) h65 (Seeds.swap_last h0) (Seeds.swap_last h85) (Seeds.swap_first h22))
    (fun h103 => ctx.cL1 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h103))
    (fun h104 => ctx.cL1711 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) h22)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL857 (r3249 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last h106) (Seeds.swap_first h180) (Seeds.swap_last h82) (Seeds.swap_first h85))
    (fun h107 => ctx.cL1619 (r783 m) (Seeds.swap_first h42) h28 h33 (Seeds.swap_last h97) h107)

theorem t13512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h97 : W97 m) (h120 : W120 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t13511 ctx m h0 h22 h28 h33 h42 h65 h82 h85 h97 h120 h180)
    (fun h86 => ctx.cL1122 (r85 m) (Seeds.swap_last h42) h14 h22 (Seeds.swap_last h86) (Seeds.swap_last h140))
    (fun h87 => ctx.cL377 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h87) (Seeds.swap_last h0) h22)
    (fun h88 => ctx.cL1274 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h88) (Seeds.swap_last h0) h22)
    (fun h89 => ctx.cL1712 (r3627 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) h7 h22 h89)

theorem t13513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h23 : W23 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1713 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_last h23) (Seeds.swap_last (Seeds.swap_first h67)) h90)
    (fun h91 => ctx.cL1 (r509 m) (Seeds.swap_last h14) h91)
    (fun h92 => ctx.cL1207 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_last h23) h67 h92)
    (fun h93 => ctx.cL1 (r1937 m) h82 h93)
    (fun h94 => ctx.cL1 (r2045 m) h23 h94)
    (fun h95 => ctx.cL753 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h97) (Seeds.swap_last h95))

theorem t13514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1658 (r85 m) (Seeds.swap_last h42) h14 h7 h20 (Seeds.swap_last h140))
    (fun h21 => t13510 ctx m h0 h7 h14 h21 h28 h33 h42 h67 h82 h140)
    (fun h22 => t13512 ctx m h0 h7 h14 h22 h28 h33 h42 h65 h82 h97 h120 h140 h180)
    (fun h23 => t13513 ctx m h0 h14 h23 h33 h65 h67 h82 h97 h130 h180)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1654 ctx, L1829 ctx, L1630 ctx, t13508 ctx, t13514 ctx⟩

end SevenDirections.Checked.B175
