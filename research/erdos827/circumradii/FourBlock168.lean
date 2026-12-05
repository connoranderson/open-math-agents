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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 169. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B168

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL146 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W122 m → W126 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL58 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W66 m → W96 m → W129 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL348 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W80 m → False
  cL464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W184 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL354 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W98 m → W120 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL532 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W83 m → W125 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL390 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W182 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL472 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W129 m → W138 m → False
  cL660 : ∀ m : Model G, W0 m → W7 m → W121 m → W130 m → W143 m → W160 m → False
  cL392 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W83 m → W184 m → False
  cL496 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W64 m → W126 m → False
  cL356 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W61 m → W143 m → False
  cL393 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W64 m → W69 m → W127 m → False
  cL487 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W69 m → W127 m → W139 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL736 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W96 m → W120 m → False
  cL737 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W126 m → False
  cL843 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W139 m → W160 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL906 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W130 m → W185 m → False
  cL1035 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W101 m → W156 m → False
  cL1004 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W138 m → W158 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL991 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W181 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL917 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W120 m → W130 m → False
  cL1033 : ∀ m : Model G, W0 m → W7 m → W28 m → W98 m → W125 m → W141 m → False
  cL1026 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W42 m → W122 m → False
  cL974 : ∀ m : Model G, W0 m → W7 m → W35 m → W44 m → W66 m → W124 m → False
  cL1039 : ∀ m : Model G, W0 m → W7 m → W43 m → W122 m → W129 m → W140 m → False
  cL867 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W65 m → W120 m → False
  cL793 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W65 m → W70 m → False
  cL999 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W80 m → W143 m → False
  cL851 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W66 m → W121 m → W131 m → False
  cL1053 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W70 m → W120 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1238 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W98 m → W120 m → False
  cL1132 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W79 m → W100 m → False
  cL1176 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W160 m → False
  cL1209 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W43 m → W126 m → False
  cL1210 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W124 m → W183 m → False
  cL1074 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W100 m → W120 m → False
  cL1138 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W98 m → False
  cL1079 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W65 m → W120 m → W143 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1383 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W138 m → False
  cL1402 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1495 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W143 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1429 : ∀ m : Model G, W0 m → W7 m → W34 m → W121 m → W161 m → False
  cL1425 : ∀ m : Model G, W0 m → W7 m → W45 m → W120 m → W142 m → False
  cL1595 : ∀ m : Model G, W0 m → W7 m → W47 m → W124 m → W131 m → False
  cL1401 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W180 m → False
  cL1373 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W160 m → False
  cL1314 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W120 m → False
  cL1419 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W101 m → False
  cL1469 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W127 m → False
  cL1270 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W97 m → W126 m → False
  cL1318 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W66 m → False
  cL1454 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W66 m → False
  cL1465 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W98 m → False
  cL1453 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W65 m → W139 m → False
  cL1458 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W67 m → W131 m → False
  cL1387 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W131 m → W141 m → False
  cL1260 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W67 m → W120 m → False
  cL1246 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W83 m → W129 m → False
  cL1572 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W128 m → W156 m → False
  cL1564 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W80 m → W101 m → False
  cL1257 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W143 m → False
  cL1591 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W143 m → W158 m → False
  cL1354 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W126 m → W185 m → False
  cL1242 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W66 m → W120 m → False
  cL1468 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W79 m → W127 m → W143 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1671 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1825 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W99 m → False
  cL1643 : ∀ m : Model G, W0 m → W7 m → W16 m → W138 m → W157 m → False
  cL1658 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W120 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1705 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W161 m → False
  cL1662 : ∀ m : Model G, W0 m → W7 m → W28 m → W128 m → W160 m → False
  cL1797 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W142 m → False
  cL1808 : ∀ m : Model G, W0 m → W7 m → W29 m → W69 m → W126 m → False
  cL1820 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W122 m → False
  cL1774 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W126 m → False
  cL1747 : ∀ m : Model G, W0 m → W7 m → W46 m → W138 m → W156 m → False
  cL1796 : ∀ m : Model G, W0 m → W7 m → W99 m → W120 m → W156 m → False
  cL1638 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W156 m → False
  cL1609 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W64 m → W82 m → False
  cL1738 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W98 m → W140 m → False
  cL1675 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W126 m → False
  cL1722 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → False
  cL1666 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W160 m → False
  cL1823 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W129 m → W159 m → False
  cL1695 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W83 m → False
  cL1800 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W120 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1616 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W42 m → W143 m → False
  cL1631 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W45 m → W120 m → False
  cL1749 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W71 m → W120 m → False
  cL1639 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W120 m → False
  cL1715 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W126 m → False
  cL1779 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W70 m → W81 m → False
  cL1721 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W127 m → W159 m → False
  cL1634 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W131 m → W156 m → False
  cL1810 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W120 m → False
  cL1714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W67 m → W131 m → False
  cL1647 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → False
  cL1696 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W127 m → False
  cL1653 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → False
  cL1622 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → False
  cL1776 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W141 m → False
  ct13019 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W35 m → W42 m → False

theorem t12945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h61 : W61 m) (h79 : W79 m) (h100 : W100 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL866 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h143 (Seeds.swap_first h79))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL991 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h79 (Seeds.swap_last h143) h124 (Seeds.swap_last h158))
    (fun h125 => ctx.cL1446 (r722 m) (Seeds.swap_first h0) h15 h28 h125 h100)

theorem t12946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h79 : W79 m) (h100 : W100 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12945 ctx m h0 h7 h15 h28 h61 h79 h100 h143 h158)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1465 (r26 m) (Seeds.swap_last h0) h31 h28 h7 (Seeds.swap_first h63) h79)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1591 m h0 h7 h28 h65 h143 h158)

theorem t12947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h79 : W79 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.six24 (r852 m) h15 h79 (Seeds.swap_first h7) h99 h31 (Seeds.swap_first h0))
    (fun h100 => t12946 ctx m h0 h7 h15 h28 h31 h79 h100 h143 h158)
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t12948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12947 ctx m h0 h7 h15 h28 h31 h42 h79 h143 h158)
    (fun h32 => ctx.cL282 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h28) (Seeds.swap_first h7))
    (fun h33 => ctx.cL1695 (r722 m) (Seeds.swap_first h0) h15 h7 h33 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h143))
    (fun h34 => ctx.cL1722 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h15 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h143))
    (fun h35 => ctx.cL1808 (r782 m) (Seeds.swap_first h42) h28 (Seeds.swap_last (Seeds.swap_first h35)) h143 (Seeds.swap_last h79))

theorem t12949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL1666 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_first h79))
    (fun h128 => ctx.cL1318 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h128 h120 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h129 => ctx.cL859 (r852 m) h15 (Seeds.swap_first h0) h129 (Seeds.swap_first h143) h28 h79)
    (fun h130 => ctx.cL1564 (r852 m) h15 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h42)) h28 h159)
    (fun h131 => Seeds.unit6 (r2606 m) (Seeds.swap_last h159) (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t12950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t12949 ctx m h0 h7 h15 h28 h42 h79 h120 h143 h159)
    (fun h121 => ctx.cL866 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h143 (Seeds.swap_first h79))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL1004 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h15) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t12951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1800 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h79 h42 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t12948 ctx m h0 h7 h15 h28 h42 h79 h143 h158)
    (fun h159 => t12950 ctx m h0 h7 h15 h28 h42 h79 h143 h159)
    (fun h160 => ctx.cL1513 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h79 (Seeds.swap_last h143) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t12952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL999 (r782 m) (Seeds.swap_first h42) h28 h7 h31 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h120) (Seeds.swap_first h63))
    (fun h32 => ctx.cL1138 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_last h120) (Seeds.swap_first h42) h143 h32 h15)
    (fun h33 => ctx.cL1695 (r722 m) (Seeds.swap_first h0) h15 h7 h33 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h143))
    (fun h34 => ctx.cL1722 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h15 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h143))
    (fun h35 => ctx.cL1079 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 (Seeds.swap_last h143) h42 (Seeds.swap_first h35))

theorem t12953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t12952 ctx m h0 h7 h15 h28 h42 h63 h80 h120 h143 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL1387 (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h158) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h80))
    (fun h159 => ctx.cL393 (r782 m) (Seeds.swap_first h42) h28 h7 h15 (Seeds.swap_first h159) h143 (Seeds.swap_last h80))
    (fun h160 => Seeds.unit107 (r2872 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last h0))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t12954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => t12953 ctx m h0 h7 h15 h28 h42 h63 h80 h120 h143)
    (fun h121 => ctx.cL1468 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h121) (Seeds.swap_last h80) (Seeds.swap_first h63))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL188 (r126 m) h7 h0 (Seeds.swap_first h15) h63 h42 h124 (Seeds.swap_last h143))
    (fun h125 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t12955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1079 m h0 h7 h15 h28 h65 h120 h143)
    (fun h121 => ctx.cL1053 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h143) h121 h42)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL604 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h65)) h124 h42)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t12956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL487 (r782 m) (Seeds.swap_first h42) h28 h7 h15 h143 (Seeds.swap_last h80) (Seeds.swap_last h61))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t12954 ctx m h0 h7 h15 h28 h42 h63 h80 h143)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t12955 ctx m h0 h7 h15 h28 h42 h65 h80 h143)

theorem t12957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => ctx.cL1638 (r60 m) h42 h7 (Seeds.swap_first h82) (Seeds.swap_first h125) h128)
    (fun h129 => ctx.cL348 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h82 h61 h129)
    (fun h130 => ctx.cL12 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h131 => ctx.cL1210 (r4134 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0))

theorem t12958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL851 (r126 m) h7 h0 h61 h82 h42 h124 (Seeds.swap_last h143))
    (fun h125 => t12957 ctx m h0 h7 h15 h42 h61 h82 h125 h143)

theorem t12959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => ctx.cL866 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 (Seeds.swap_last h143) h121 (Seeds.swap_last h158))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL1210 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h0 (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h28)) h42)
    (fun h125 => ctx.cL506 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h82) (Seeds.swap_last h143))

theorem t12960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL573 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h156) (Seeds.swap_first h82) (Seeds.swap_first h63))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t12959 ctx m h0 h7 h15 h28 h42 h63 h82 h143 h158)
    (fun h159 => ctx.cL1797 (r4134 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h63))
    (fun h160 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t12961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1079 m h0 h7 h15 h28 h65 h120 h143)
    (fun h121 => ctx.cL1257 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h65)) h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL1260 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 (Seeds.swap_last (Seeds.swap_first h65)) h124 h42)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t12962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h82 : W82 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12958 ctx m h0 h7 h15 h28 h42 h61 h82 h143)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t12960 ctx m h0 h7 h15 h28 h42 h63 h82 h143)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t12961 ctx m h0 h7 h15 h28 h42 h65 h82 h143)

theorem t12963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t12951 ctx m h0 h7 h15 h28 h42 h79 h143)
    (fun h80 => t12956 ctx m h0 h7 h15 h28 h42 h80 h143)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t12962 ctx m h0 h7 h15 h28 h42 h82 h143)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem L1616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h143 : W143 m) : False :=
  t12963 ctx m h0 h7 h15 h28 h42 h143

theorem t12964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1373 (r2192 m) (Seeds.swap_first h61) h71 (Seeds.swap_first h156) h81 (Seeds.swap_first h45))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL906 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 (Seeds.swap_first h45) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL1572 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t12965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL1209 (r1152 m) (Seeds.swap_last h45) (Seeds.swap_last h140) h7 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) h101)
    (fun h141 => Seeds.unit6 (r1826 m) h141 (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h142 => ctx.cL1425 m h0 h7 h45 h120 h142)
    (fun h143 => t12964 ctx m h0 h7 h15 h29 h45 h61 h71 h81 h120 h143)

theorem t12966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL1246 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h120) h71)
    (fun h98 => ctx.cL1039 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h29))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t12965 ctx m h0 h7 h15 h29 h45 h61 h71 h81 h101 h120)

theorem t12967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h61 : W61 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1318 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL1658 (r126 m) h7 h0 h61 h68 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h69 => Seeds.five3 (r3780 m) (Seeds.swap_last h45) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h29))
    (fun h70 => ctx.cL974 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last h29) h45 h120 h70)
    (fun h71 => t12966 ctx m h0 h7 h15 h29 h45 h61 h71 h81 h120)

theorem t12968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r2813 m) h181 (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h182 => ctx.cL717 (r3192 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h143) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0)
    (fun h183 => ctx.cL1609 (r3414 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63))
    (fun h184 => ctx.cL68 (r126 m) h7 h0 h63 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h184)
    (fun h185 => ctx.cL1662 (r3194 m) (Seeds.swap_last (Seeds.swap_first h81)) h185 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) h0)

theorem t12969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL917 (r126 m) h7 h0 h63 h45 (Seeds.swap_last (Seeds.swap_first h120)) h140)
    (fun h141 => Seeds.unit6 (r1826 m) h141 (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h142 => ctx.cL1425 m h0 h7 h45 h120 h142)
    (fun h143 => t12968 ctx m h0 h7 h15 h29 h45 h63 h81 h120 h143)

theorem t12970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12967 ctx m h0 h7 h15 h29 h45 h61 h81 h120)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t12969 ctx m h0 h7 h15 h29 h45 h63 h81 h120)
    (fun h64 => Seeds.unit60 (r2827 m) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t12971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit52 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h79 h45)
    (fun h80 => ctx.cL342 (r722 m) (Seeds.swap_first h0) h15 h45 h80)
    (fun h81 => t12970 ctx m h0 h7 h15 h29 h45 h81 h120)
    (fun h82 => ctx.cL20 (r1932 m) h82 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h83 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem L1631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h120 : W120 m) : False :=
  t12971 ctx m h0 h7 h15 h29 h45 h120

theorem t12972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL6 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_first h81) (Seeds.swap_last h61))
    (fun h43 => ctx.cL3 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) (Seeds.swap_last h61) h15)
    (fun h44 => ctx.cL1820 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h61 (Seeds.swap_last (Seeds.swap_first h71)) h44)
    (fun h45 => L1631 ctx m h0 h7 h15 h29 h45 h120)
    (fun h46 => ctx.cL1595 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h71)) h46 (Seeds.swap_first h29))
    (fun h47 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t12973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => L1616 ctx (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h139 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h140 => ctx.cL1454 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h82 h140 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h141 => ctx.cL1825 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h71))
    (fun h142 => ctx.cL1671 (r126 m) h7 h0 h71 h142)
    (fun h143 => ctx.cL126 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) h120 (Seeds.swap_last h7) (Seeds.swap_last h82) h143)

theorem t12974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h61 : W61 m) (h71 : W71 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1083 (r170 m) (Seeds.swap_last h7) h79 h61 (Seeds.swap_first h15) (Seeds.swap_first h71))
    (fun h80 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => t12972 ctx m h0 h7 h15 h29 h61 h71 h81 h120)
    (fun h82 => t12973 ctx m h0 h7 h15 h29 h61 h71 h82 h120)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t12975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h71 : W71 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12974 ctx m h0 h7 h15 h29 h61 h71 h120)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL867 (r126 m) h7 h0 (Seeds.swap_first h15) h63 h71 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h64 => ctx.cL1198 (r126 m) h7 h0 h64 h71 (Seeds.swap_first h29))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h71 : W71 m) (h120 : W120 m) : False :=
  t12975 ctx m h0 h7 h15 h29 h71 h120

theorem t12976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cK61 m h0 h7 h26 h63 h120)
    (fun h64 => ctx.cL390 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h32))
    (fun h65 => ctx.cL1662 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last h32) h16)

theorem L1639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h120 : W120 m) : False :=
  t12976 ctx m h0 h7 h16 h26 h32 h120

theorem t12977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1035 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_first h32) h26 h63)
    (fun h64 => ctx.cL496 m h0 h7 h16 h26 h32 h64 h126)
    (fun h65 => ctx.cL1662 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last h32) h16)

theorem L1715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h126 : W126 m) : False :=
  t12977 ctx m h0 h7 h16 h26 h32 h126

theorem t12978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1419 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h70) h65 h81)
    (fun h32 => ctx.cL1671 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h81) h26)
    (fun h33 => ctx.cL793 m h0 h7 h16 h26 h33 h65 h70)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL660 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h0) h35 h70 h16)

theorem t12979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1675 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 (Seeds.swap_last h16) h70 h26)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t12978 ctx m h0 h7 h16 h26 h65 h70 h81)

theorem L1779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h70 : W70 m) (h81 : W81 m) : False :=
  t12979 ctx m h0 h7 h16 h26 h70 h81

theorem t12980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL218 (r998 m) h127 h120 h159 (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL1774 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h0))
    (fun h45 => ctx.cL1738 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h65) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL637 m h0 h7 h26 h47 h127)

theorem t12981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h64 => ctx.cL1796 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h159))
    (fun h65 => t12980 ctx m h0 h7 h16 h26 h35 h65 h120 h127 h159)

theorem t12982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1314 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h127)
    (fun h32 => ctx.cL14 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t12981 ctx m h0 h7 h16 h26 h35 h120 h127 h159)

theorem t12983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t12982 ctx m h0 h7 h16 h26 h120 h127 h159)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem L1721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h127 : W127 m) (h159 : W159 m) : False :=
  t12983 ctx m h0 h7 h16 h26 h127 h159

theorem t12984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1658 m h0 h7 h26 h44 h120)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL573 (r170 m) (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t12985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t12984 ctx m h0 h7 h26 h44 h131 h156)
    (fun h45 => ctx.cL525 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h31 h16 h131)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL472 (r2366 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h16))

theorem t12986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12985 ctx m h0 h7 h16 h26 h31 h131 h156)
    (fun h32 => ctx.cL1619 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_first h131) (Seeds.swap_first h0) h26)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h131 : W131 m) (h156 : W156 m) : False :=
  t12986 ctx m h0 h7 h16 h26 h131 h156

theorem t12987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2953 m) (Seeds.swap_last h120) (Seeds.swap_last h66) (Seeds.swap_last h31) (Seeds.swap_last h27))
    (fun h67 => ctx.cL1383 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h43 (Seeds.swap_first h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.six28 (r966 m) (Seeds.swap_last h101) h16 h43 (Seeds.swap_first h69) h27 h7)
    (fun h70 => ctx.cL1797 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h27) (Seeds.swap_last h7) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t12988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12987 ctx m h0 h7 h16 h27 h31 h43 h101 h120)
    (fun h32 => ctx.cL356 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h16 h120 h101)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)

theorem t12989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => ctx.cL736 m h0 h7 h16 h27 h96 h120)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL354 m h0 h7 h16 h27 h98 h120)
    (fun h99 => ctx.cL1058 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h99) h16 (Seeds.swap_last h120))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t12988 ctx m h0 h7 h16 h27 h43 h101 h120)

theorem L1810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h120 : W120 m) : False :=
  t12989 ctx m h0 h7 h16 h27 h43 h120

theorem t12990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL806 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h27)) h67 h0)
    (fun h80 => Seeds.six25 (r804 m) h32 (Seeds.swap_last h67) (Seeds.swap_first h0) (Seeds.swap_first h131) h16 (Seeds.swap_last h80))
    (fun h81 => ctx.cL585 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h67 h81)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL1702 (r128 m) h7 h16 h83 h67)

theorem t12991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => ctx.cL130 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h131) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t12990 ctx m h0 h7 h16 h27 h32 h64 h67 h131 h182)
    (fun h183 => ctx.cL1747 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h67) h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t12992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL146 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h16 h131 (Seeds.swap_last h62) h67)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => t12991 ctx m h0 h7 h16 h27 h32 h64 h67 h131)
    (fun h65 => ctx.cL1458 m h0 h7 h16 h65 h67 h131)

theorem t12993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t12992 ctx m h0 h7 h16 h27 h32 h67 h131)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h67 : W67 m) (h131 : W131 m) : False :=
  t12993 ctx m h0 h7 h16 h27 h67 h131

theorem t12994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1643 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_last h81) (Seeds.swap_last h70))
    (fun h121 => ctx.cL1033 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_last h121) (Seeds.swap_first h81) (Seeds.swap_first h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL659 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_first h124) (Seeds.swap_first h70))
    (fun h125 => ctx.cL1402 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h81))

theorem t12995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL843 (r782 m) (Seeds.swap_first h42) h28 h7 h16 (Seeds.swap_last h61) (Seeds.swap_first h70))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t12994 ctx m h0 h7 h16 h28 h42 h63 h70 h81 h139)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL881 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139) (Seeds.swap_first h70) (Seeds.swap_first h65))

theorem t12996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cK61 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139) h7 (Seeds.swap_first h80))
    (fun h81 => t12995 ctx m h0 h7 h16 h28 h42 h70 h81 h139)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t12997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL843 (r782 m) (Seeds.swap_first h42) h28 h7 h16 (Seeds.swap_last h61) (Seeds.swap_first h70))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1429 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t12998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1270 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h70) (Seeds.swap_last h28))
    (fun h121 => ctx.cL1176 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL659 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_first h124) (Seeds.swap_first h70))
    (fun h125 => t12997 ctx m h0 h7 h16 h28 h42 h70 h125)

theorem t12999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t12996 ctx m h0 h7 h16 h28 h42 h70 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t12998 ctx m h0 h7 h16 h28 h42 h70 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => ctx.cL1495 m h0 h7 h28 h70 h143)

theorem L1647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) : False :=
  t12999 ctx m h0 h7 h16 h28 h42 h70

theorem t13000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h127 : W127 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cK61 (r252 m) h31 (Seeds.swap_last h0) h66 h16 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1074 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h44) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h28))
    (fun h70 => ctx.cL1453 (r26 m) (Seeds.swap_last h0) h31 h28 h44 h70 h158)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t13001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h127 : W127 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t13000 ctx m h0 h16 h28 h31 h44 h127 h142 h158)
    (fun h159 => ctx.cL1774 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h0))
    (fun h160 => ctx.cL342 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_first h160) h28)
    (fun h161 => ctx.cL1705 m h0 h7 h28 h44 h161)

theorem t13002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h127 : W127 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t13001 ctx m h0 h7 h16 h28 h31 h44 h127 h142)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL764 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h7) h28)

theorem t13003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t13002 ctx m h0 h7 h16 h28 h44 h127 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h127 : W127 m) : False :=
  t13003 ctx m h0 h7 h16 h28 h44 h127

theorem t13004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL438 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) h158 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_first h67))
    (fun h159 => L1749 ctx (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) (Seeds.swap_first h159) h7 h32 (Seeds.swap_first h65))
    (fun h160 => ctx.cL1401 (r488 m) h32 (Seeds.swap_last h42) h65 (Seeds.swap_first h160) (Seeds.swap_last h121))
    (fun h161 => Seeds.five2 (r768 m) h28 (Seeds.swap_first h0) h32 h161)

theorem t13005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t13004 ctx m h0 h7 h28 h32 h42 h65 h67 h121)
    (fun h33 => ctx.cL1242 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h16 (Seeds.swap_last (Seeds.swap_first h42)) h121 h67)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL672 m h0 h7 h16 h28 h35 h65)

theorem t13006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h121 : W121 m) : False :=
  branch7 m
    (fun h42 => t13005 ctx m h0 h7 h16 h28 h42 h65 h67 h121)
    (fun h43 => ctx.cL1643 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h44 => ctx.cL209 m h0 h7 h28 h44 h65 h67)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL177 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h65) h16 (Seeds.swap_last h67))

theorem t13007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1354 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h7) (Seeds.swap_first h67) h16)
    (fun h121 => t13006 ctx m h0 h7 h16 h28 h65 h67 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL197 m h0 h7 h16 h28 h67 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) : False :=
  t13007 ctx m h0 h7 h16 h28 h65 h67

theorem t13008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL105 m h0 h7 h16 h61 h70 h124 h126)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL58 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h0 h70 h124 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h28))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL737 m h0 h7 h16 h28 h65 h126)

theorem t13009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1808 (r170 m) (Seeds.swap_last h7) h79 h16 (Seeds.swap_first h28) h124)
    (fun h80 => ctx.cL60 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h124) (Seeds.swap_first h28))
    (fun h81 => t13008 ctx m h0 h7 h16 h28 h70 h81 h124 h126)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t13010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL1469 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t13009 ctx m h0 h7 h16 h28 h70 h124 h126)
    (fun h125 => ctx.cL1238 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) h125 (Seeds.swap_last h28) (Seeds.swap_last h70))

theorem L1622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h126 : W126 m) : False :=
  t13010 ctx m h0 h7 h16 h28 h70 h126

theorem t13011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h70 : W70 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => L1622 ctx m h0 h7 h16 h28 h70 h126)
    (fun h127 => ctx.cL333 (r3384 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7) (Seeds.swap_last h127) (Seeds.swap_first h70))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL237 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_first h47) (Seeds.swap_last h28))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit60 (r679 m) h47 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t13012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h70 : W70 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1270 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h70) (Seeds.swap_last h28))
    (fun h121 => ctx.cL1176 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => t13011 ctx m h0 h7 h16 h28 h47 h70 h125 h141)

theorem t13013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => L1647 ctx m h0 h7 h16 h28 h42 h70)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t13012 ctx m h0 h7 h16 h28 h47 h70 h141)

theorem L1776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h141 : W141 m) : False :=
  t13013 ctx m h0 h7 h16 h28 h70 h141

theorem t13014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h120 : W120 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1132 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h29) h0 (Seeds.swap_first h35))
    (fun h80 => ctx.cL1658 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139) (Seeds.swap_last h156) (Seeds.swap_first h80))
    (fun h81 => ctx.cL532 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) h7 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h81))
    (fun h82 => ctx.cL392 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last h16) h35)
    (fun h83 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t13015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t13014 ctx m h0 h7 h16 h29 h35 h42 h64 h120 h139 h156)
    (fun h121 => ctx.cL342 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last h35) (Seeds.swap_first h42))
    (fun h122 => ctx.cL1026 m h0 h7 h29 h35 h42 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1705 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) h35 h16)
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL464 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) (Seeds.swap_last h156) h63)
    (fun h64 => t13015 ctx m h0 h7 h16 h29 h35 h42 h64 h139 h156)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t13017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1823 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h35))
    (fun h121 => ctx.cL342 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last h35) (Seeds.swap_first h42))
    (fun h122 => ctx.cL1026 m h0 h7 h29 h35 h42 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t13016 ctx m h0 h7 h16 h29 h35 h42 h139 h156)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t13017 ctx m h0 h7 h29 h35 h42 h141)
    (fun h142 => ctx.cL573 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h29) (Seeds.swap_first h35))
    (fun h143 => Seeds.unit60 (r2113 m) (Seeds.swap_last h143) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t13019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) : False :=
  branch26 m
    (fun h156 => t13018 ctx m h0 h7 h16 h29 h35 h42 h156)
    (fun h157 => ctx.cL329 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h42) (Seeds.swap_last h35))
    (fun h158 => ctx.cL329 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h29))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1616 ctx, L1631 ctx, L1749 ctx, L1639 ctx, L1715 ctx, L1779 ctx, L1721 ctx, L1634 ctx, L1810 ctx, L1714 ctx, L1647 ctx, L1696 ctx, L1653 ctx, L1622 ctx, L1776 ctx, t13019 ctx⟩

end SevenDirections.Checked.B168
