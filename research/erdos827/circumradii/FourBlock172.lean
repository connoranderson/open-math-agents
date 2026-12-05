import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels07
import FourLabels08
import FourLabels09
import FourLabels10
import FourLabels11
import FourLabels12
import FourLabels13
import FourLabels14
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

/-! Conditional deductions for the seven-point chord proof, block 173. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B172

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL54 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W81 m → W130 m → W140 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL371 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W124 m → W180 m → False
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL357 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W122 m → W160 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL383 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W97 m → W130 m → False
  cL514 : ∀ m : Model G, W0 m → W7 m → W125 m → W129 m → W139 m → W160 m → False
  cL569 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W120 m → W160 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL491 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W66 m → W124 m → False
  cL640 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W120 m → W128 m → W143 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL1020 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W140 m → W180 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL945 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W67 m → W120 m → False
  cL878 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W96 m → W125 m → False
  cL812 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W141 m → W184 m → False
  cL990 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W122 m → W129 m → False
  cL969 : ∀ m : Model G, W0 m → W7 m → W28 m → W81 m → W124 m → W127 m → W140 m → False
  cL1204 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W79 m → False
  cL1212 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1197 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W125 m → W139 m → False
  cL1151 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W131 m → W157 m → False
  cL1098 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W120 m → W129 m → W140 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1245 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → False
  cL1587 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W128 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1429 : ∀ m : Model G, W0 m → W7 m → W34 m → W121 m → W161 m → False
  cL1595 : ∀ m : Model G, W0 m → W7 m → W47 m → W124 m → W131 m → False
  cL1487 : ∀ m : Model G, W0 m → W7 m → W47 m → W127 m → W159 m → False
  cL1373 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W160 m → False
  cL1328 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W141 m → False
  cL1453 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W65 m → W139 m → False
  cL1548 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W64 m → W69 m → False
  cL1506 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W124 m → W139 m → False
  cL1288 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W131 m → W138 m → False
  cL1408 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W121 m → W139 m → False
  cL1387 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W131 m → W141 m → False
  cL1510 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W68 m → False
  cL1481 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W181 m → False
  cL1588 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W143 m → False
  cL1564 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W80 m → W101 m → False
  cL1566 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W140 m → W156 m → False
  cL1443 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W69 m → W124 m → False
  cL1274 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W124 m → W185 m → False
  cL1433 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W83 m → False
  cL1436 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W63 m → W121 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1656 : ∀ m : Model G, W0 m → W43 m → W64 m → W138 m → False
  cL1770 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1626 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W180 m → False
  cL1669 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → False
  cL1662 : ∀ m : Model G, W0 m → W7 m → W28 m → W128 m → W160 m → False
  cL1808 : ∀ m : Model G, W0 m → W7 m → W29 m → W69 m → W126 m → False
  cL1727 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W128 m → False
  cL1789 : ∀ m : Model G, W0 m → W7 m → W33 m → W44 m → W159 m → False
  cL1703 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W140 m → False
  cL1710 : ∀ m : Model G, W0 m → W8 m → W16 m → W98 m → W185 m → False
  cL1742 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W47 m → W82 m → False
  cL1609 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W64 m → W82 m → False
  cL1737 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W124 m → False
  cL1809 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W67 m → False
  cL1649 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W120 m → False
  cL1632 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W120 m → W127 m → False
  cL1693 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W139 m → False
  cL1827 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W97 m → W129 m → False
  cL1695 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W83 m → False
  cL1751 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W65 m → False
  cL1631 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W45 m → W120 m → False
  cL1749 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W71 m → W120 m → False
  cL1720 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W141 m → W159 m → False
  cL1652 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W129 m → W159 m → False
  cL1663 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W69 m → W185 m → False
  cL1795 : ∀ m : Model G, W0 m → W7 m → W26 m → W98 m → W120 m → W156 m → False
  cL1804 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W120 m → W143 m → False
  cL1670 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W183 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1701 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W142 m → W158 m → False
  cL1757 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W120 m → W183 m → False
  cL1635 : ∀ m : Model G, W0 m → W7 m → W28 m → W124 m → W127 m → W140 m → False
  cL1717 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W131 m → W183 m → False
  cL1750 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W97 m → W124 m → False
  cL1828 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W143 m → False
  cL1614 : ∀ m : Model G, W0 m → W7 m → W29 m → W66 m → W100 m → W180 m → False
  cL1659 : ∀ m : Model G, W0 m → W7 m → W29 m → W67 m → W129 m → W185 m → False
  cL1692 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W97 m → W183 m → False
  cL1704 : ∀ m : Model G, W0 m → W7 m → W29 m → W70 m → W120 m → W131 m → False
  cL1781 : ∀ m : Model G, W0 m → W7 m → W29 m → W70 m → W120 m → W180 m → False
  cL1732 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W101 m → W124 m → False
  cL1754 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W124 m → W143 m → False
  cL1761 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W97 m → W124 m → False
  cL1726 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W120 m → W128 m → False
  ct13299 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W120 m → W181 m → False

theorem t13225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six28 (r852 m) (Seeds.swap_last (Seeds.swap_first h83)) h28 h44 h63 h15 h31)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL1408 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h44) (Seeds.swap_first h142) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t13226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h83 : W83 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL331 (r1634 m) (Seeds.swap_last (Seeds.swap_first h15)) h142 h61 (Seeds.swap_last h158) h28)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13225 ctx m h0 h7 h15 h28 h44 h63 h83 h142 h158)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1587 (r126 m) h7 h0 (Seeds.swap_first h65) h83 h142)

theorem t13227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h83 : W83 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t13226 ctx m h0 h7 h15 h28 h44 h83 h142 h158)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL14 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h142))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t13228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t13227 ctx m h0 h7 h15 h28 h83 h142 h158)
    (fun h16 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L1701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h142 : W142 m) (h158 : W158 m) : False :=
  t13228 ctx m h0 h7 h28 h83 h142 h158

theorem t13229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h100 : W100 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1702 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h28))
    (fun h80 => ctx.cL6 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h100) h63 h0)
    (fun h81 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h82 => ctx.cL1670 m h0 h7 h28 h82 h120 h183)
    (fun h83 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))

theorem t13230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h100 : W100 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13229 ctx m h0 h7 h28 h63 h100 h120 h183)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem L1757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h100 : W100 m) (h120 : W120 m) (h183 : W183 m) : False :=
  t13230 ctx m h0 h7 h28 h100 h120 h183

theorem t13231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL568 m h0 h7 h14 h28 h79 h140)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => ctx.cL969 m h0 h7 h28 h81 h124 h127 h140)
    (fun h82 => ctx.cL1446 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h35) (Seeds.swap_last h127) h28)
    (fun h83 => ctx.cK61 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h83) (Seeds.swap_last h140))

theorem t13232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t13231 ctx m h0 h7 h14 h28 h35 h42 h124 h127 h140)
    (fun h43 => Seeds.five2 (r3654 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL1487 m h0 h7 h47 h127 h159)

theorem t13233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1619 (r26 m) (Seeds.swap_last h0) h31 h14 h127 h159)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL1737 m h0 h7 h14 h28 h34 h124)
    (fun h35 => t13232 ctx m h0 h7 h14 h28 h35 h124 h127 h140 h159)

theorem t13234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t13233 ctx m h0 h7 h14 h28 h124 h127 h140 h159)
    (fun h15 => ctx.cL1212 (r914 m) (Seeds.swap_last h15) h140 h127 (Seeds.swap_first h7) (Seeds.swap_first h0) h124)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL525 (r126 m) h7 h0 h17 h124 h127 (Seeds.swap_first h159))

theorem t13235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL424 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h182) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h32 => ctx.cL1274 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) h140 (Seeds.swap_first h0) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL1631 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_last h34) (Seeds.swap_last h124) (Seeds.swap_last h28) h140)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t13236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1663 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h28) (Seeds.swap_first h7))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t13235 ctx m h0 h28 h124 h127 h140 h160 h182)
    (fun h183 => ctx.cL20 (r1238 m) h140 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit6 (r1046 m) (Seeds.swap_last h127) (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h185 => ctx.cL333 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h28)))

theorem t13237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t13234 ctx m h0 h7 h28 h124 h127 h140 h159)
    (fun h160 => t13236 ctx m h0 h7 h28 h124 h127 h140 h160)
    (fun h161 => ctx.cL329 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_last h127) (Seeds.swap_first h124))

theorem L1635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  t13237 ctx m h0 h7 h28 h124 h127 h140

theorem t13238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h32 : W32 m) (h43 : W43 m) (h69 : W69 m) (h122 : W122 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1513 (r2220 m) (Seeds.swap_first h96) h29 (Seeds.swap_last h32) (Seeds.swap_first h158) h138)
    (fun h97 => ctx.cL297 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL1720 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h183) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h101 => ctx.cK61 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h158)) h32)

theorem t13239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h62 : W62 m) (h69 : W69 m) (h122 : W122 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t13238 ctx m h0 h29 h32 h43 h69 h122 h138 h158 h183)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL1703 (r2934 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h29) (Seeds.swap_first h45) (Seeds.swap_first h138) (Seeds.swap_last h32))
    (fun h46 => ctx.cL347 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h183)) h7)
    (fun h47 => ctx.cL20 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) h29)

theorem t13240 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h69 : W69 m) (h122 : W122 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1288 m h0 h7 h16 h61 h131 h138)
    (fun h62 => t13239 ctx m h0 h7 h29 h32 h62 h69 h122 h138 h158 h183)
    (fun h63 => ctx.cL1703 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h131) (Seeds.swap_last h32) (Seeds.swap_first h138))
    (fun h64 => ctx.cL1588 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h32 (Seeds.swap_last h131))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t13241 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h69 : W69 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL878 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h183 (Seeds.swap_first h69) (Seeds.swap_first h7))
    (fun h122 => t13240 ctx m h0 h7 h16 h29 h32 h69 h122 h131 h138 h158 h183)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1513 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_first h183) (Seeds.swap_last h131) (Seeds.swap_first h32))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => ctx.cK61 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_first h131) (Seeds.swap_last h66) (Seeds.swap_first h0))
    (fun h67 => ctx.cL1373 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => t13241 ctx m h0 h7 h16 h29 h32 h69 h131 h138 h158 h183)
    (fun h70 => ctx.cL568 (r3782 m) (Seeds.swap_first h158) (Seeds.swap_first h131) (Seeds.swap_first h32) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t13243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL947 (r1946 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h122 => ctx.cL357 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h17))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1513 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_first h183) (Seeds.swap_last h131) (Seeds.swap_first h32))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t13242 ctx m h0 h7 h16 h29 h32 h131 h138 h158 h183)
    (fun h17 => t13243 ctx m h0 h7 h17 h29 h32 h131 h138 h158 h183)

theorem t13245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL12 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last h183) h138)
    (fun h157 => ctx.cL93 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) h138 (Seeds.swap_first h32) h131 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => t13244 ctx m h0 h7 h29 h32 h131 h138 h158 h183)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h32))

theorem t13246 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.six19 (r2654 m) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h183) h29 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h120))
    (fun h121 => ctx.cL20 (r2582 m) h183 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1548 (r1236 m) h140 (Seeds.swap_last h15) (Seeds.swap_first h131) (Seeds.swap_first h32) (Seeds.swap_first h7) h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13247 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t13246 ctx m h7 h15 h29 h32 h131 h140 h157 h183)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL514 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h32) h131 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t13248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1566 m h0 h7 h29 h32 h140 h156)
    (fun h157 => t13247 ctx m h0 h7 h29 h32 h131 h140 h157 h183)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h32))

theorem t13249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => t13245 ctx m h0 h7 h29 h32 h131 h138 h183)
    (fun h139 => ctx.cL20 (r2696 m) (Seeds.swap_last h131) (Seeds.swap_last h183) (Seeds.swap_last h139))
    (fun h140 => t13248 ctx m h0 h7 h29 h32 h131 h140 h183)
    (fun h141 => Seeds.unit59 (r1910 m) (Seeds.swap_last h32) h141 (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h183))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem L1717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h131 : W131 m) (h183 : W183 m) : False :=
  t13249 ctx m h0 h7 h29 h32 h131 h183

theorem t13250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1443 m h0 h7 h29 h34 h69 h124)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL1656 (r26 m) (Seeds.swap_last h0) h44 h71 (Seeds.swap_last h156))

theorem t13251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1429 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h7 (Seeds.swap_last h97) (Seeds.swap_first h63))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => t13250 ctx m h0 h7 h29 h34 h44 h63 h97 h124 h129 h156)
    (fun h45 => ctx.cK69 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_last h45) (Seeds.swap_last h29) (Seeds.swap_last h97))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t13252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t13251 ctx m h0 h7 h29 h34 h63 h97 h124 h129 h156)
    (fun h130 => ctx.cL383 m h0 h7 h29 h34 h97 h130)
    (fun h131 => ctx.cL1595 (r3990 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124))

theorem t13253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL899 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) h14)
    (fun h15 => t13252 ctx m h0 h7 h15 h29 h34 h63 h97 h124 h156)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL404 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last h97))

theorem t13254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h97 : W97 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1710 (r876 m) h126 (Seeds.swap_first h0) h124 (Seeds.swap_last h45) h97)
    (fun h127 => ctx.cL1481 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cL781 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h130 => ctx.cL383 m h0 h7 h29 h34 h97 h130)
    (fun h131 => ctx.cL1595 (r3990 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124))

theorem t13255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1429 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h7 (Seeds.swap_last h97) (Seeds.swap_first h63))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.five3 (r744 m) h7 h44 h160 (Seeds.swap_first h63))
    (fun h45 => t13254 ctx m h0 h7 h29 h34 h45 h97 h124 h160)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t13256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => t13253 ctx m h0 h7 h29 h34 h63 h97 h124 h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t13255 ctx m h0 h7 h29 h34 h63 h97 h124 h160)
    (fun h161 => ctx.cL597 (r126 m) h7 h0 h63 h34 h161)

theorem t13257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1436 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h97 (Seeds.swap_last h0) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h7))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t13256 ctx m h0 h7 h29 h34 h63 h97 h124)
    (fun h64 => ctx.cL1197 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_first h34) (Seeds.swap_last h0))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h97 : W97 m) (h124 : W124 m) : False :=
  t13257 ctx m h0 h7 h29 h34 h97 h124

theorem t13258 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1137 (r872 m) h120 h127 (Seeds.swap_first h0) h143 (Seeds.swap_first h7) (Seeds.swap_last h29))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.six28 (r2546 m) (Seeds.swap_last h7) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h143 (Seeds.swap_last h29) (Seeds.swap_last h34))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t13259 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => ctx.cL415 (r722 m) (Seeds.swap_first h0) h15 h7 h34 (Seeds.swap_last h29) (Seeds.swap_first h143))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t13258 ctx m h0 h7 h17 h29 h34 h120 h143)

theorem L1828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h143 : W143 m) : False :=
  t13259 ctx m h0 h7 h29 h34 h120 h143

theorem t13260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h120 : W120 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1248 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 h29 (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL1506 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) (Seeds.swap_last h7) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => ctx.cL1433 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h100 h66 (Seeds.swap_first h31) (Seeds.swap_first h180) h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL491 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) (Seeds.swap_last h161) (Seeds.swap_first h180) (Seeds.swap_first h31) (Seeds.swap_last h7))

theorem t13261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => t13260 ctx m h0 h7 h29 h31 h61 h66 h100 h120 h180)
    (fun h121 => ctx.cL1245 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h180) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.six52 (r1832 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h61) (Seeds.swap_first h66) (Seeds.swap_first h31) h124 (Seeds.swap_last (Seeds.swap_first h7)) h180)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t13261 ctx m h0 h7 h29 h31 h61 h66 h100 h180)
    (fun h32 => ctx.cL1809 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h100 (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_first h180))
    (fun h33 => ctx.cL1649 (r272 m) h61 h66 (Seeds.swap_last h0) h100 (Seeds.swap_first h33) (Seeds.swap_first h180))
    (fun h34 => Seeds.five36 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t13263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h122 : W122 m) (h130 : W130 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => ctx.cL4 (r1112 m) h122 h138 (Seeds.swap_last h158) h180 (Seeds.swap_first h66))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL569 (r158 m) h66 h62 h0 h100 (Seeds.swap_last h180) (Seeds.swap_first h140))
    (fun h141 => Seeds.unit61 (r1337 m) (Seeds.swap_first h141) (Seeds.swap_last h158) (Seeds.swap_last h122) (Seeds.swap_first h180) (Seeds.swap_first h100))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => L1717 ctx (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) h143 h130 (Seeds.swap_first h66))

theorem t13264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h122 : W122 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1808 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h180) h127)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => t13263 ctx m h0 h7 h29 h62 h66 h80 h100 h122 h130 h158 h180)
    (fun h131 => ctx.cL1018 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h131) (Seeds.swap_first h66) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_first h80))

theorem t13265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h100 : W100 m) (h122 : W122 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => t13264 ctx m h0 h7 h29 h62 h66 h80 h100 h122 h158 h180)
    (fun h81 => ctx.cL1695 (r168 m) (Seeds.swap_last h7) h62 h81 h0 h66 h100)
    (fun h82 => Seeds.unit6 (r1754 m) (Seeds.swap_last h180) h82 h100)
    (fun h83 => ctx.cL812 (r4032 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h7))

theorem t13266 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h100 : W100 m) (h122 : W122 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1328 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h100) (Seeds.swap_first h156) (Seeds.swap_first h180) h66)
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => t13265 ctx m h0 h7 h29 h62 h66 h100 h122 h158 h180)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL1652 (r4032 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h0))

theorem t13267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL1245 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h180) (Seeds.swap_first h7))
    (fun h122 => t13266 ctx m h0 h7 h29 h62 h66 h100 h122 h180)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h64 : W64 m) (h66 : W66 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1204 (r1740 m) h180 (Seeds.swap_last h64) (Seeds.swap_first h120) (Seeds.swap_first h66) h0 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h121 => ctx.cL1245 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h180) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t13269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h66 : W66 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13262 ctx m h0 h7 h29 h61 h66 h100 h180)
    (fun h62 => t13267 ctx m h0 h7 h29 h62 h66 h100 h180)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => t13268 ctx m h0 h7 h29 h64 h66 h180)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h66 : W66 m) (h100 : W100 m) (h180 : W180 m) : False :=
  t13269 ctx m h0 h7 h29 h66 h100 h180

theorem t13270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL643 (r2478 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit80 (r1772 m) (Seeds.swap_last (Seeds.swap_first h14)) h139 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h7) (Seeds.swap_first h185) h63)
    (fun h140 => ctx.cL601 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h129) (Seeds.swap_last h33) (Seeds.swap_first h185) (Seeds.swap_last h67))
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => ctx.cL1662 (r3920 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h185) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t13271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL14 (r2478 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h62))
    (fun h63 => t13270 ctx m h0 h7 h14 h29 h33 h63 h67 h129 h185)
    (fun h64 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t13272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t13271 ctx m h0 h7 h14 h29 h33 h67 h129 h185)
    (fun h15 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h16 => ctx.cK61 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 (Seeds.swap_first h129) h67)
    (fun h17 => ctx.cL1453 (r126 m) h7 h0 h17 h67 (Seeds.swap_first h29) h129)

theorem t13273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.five21 (r4160 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h33 => t13272 ctx m h0 h7 h29 h33 h67 h129 h185)
    (fun h34 => ctx.cL900 m h0 h7 h34 h67 h185)
    (fun h35 => ctx.cL1510 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h0) h29)

theorem L1659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  t13273 ctx m h0 h7 h29 h67 h129 h185

theorem t13274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h82 : W82 m) (h97 : W97 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL945 (r296 m) (Seeds.swap_last h61) h97 (Seeds.swap_last h68) (Seeds.swap_last h0) (Seeds.swap_last h7) h183)
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => ctx.cL115 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h97) h63 h0)
    (fun h64 => ctx.cL1669 (r126 m) h7 h0 h64 h68 (Seeds.swap_first h29))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t13275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h97 : W97 m) (h128 : W128 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL1789 (r126 m) h7 h0 h81 h68 (Seeds.swap_first h183))
    (fun h82 => t13274 ctx m h0 h7 h29 h68 h82 h97 h183)
    (fun h83 => ctx.cL1727 m h0 h7 h29 h83 h128)

theorem t13276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h97 : W97 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t13275 ctx m h0 h7 h29 h68 h97 h128 h183)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L1692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h97 : W97 m) (h183 : W183 m) : False :=
  t13276 ctx m h0 h7 h29 h68 h97 h183

theorem t13277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h70 : W70 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL1151 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_first h61) (Seeds.swap_last h70))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL1827 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h142 => ctx.cL640 (r126 m) h7 h0 h61 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h131))
    (fun h143 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t13278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h70 : W70 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => ctx.cL1751 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h70 (Seeds.swap_first h29))
    (fun h16 => t13277 ctx m h0 h7 h16 h29 h61 h70 h120 h131)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t13279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h70 : W70 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13278 ctx m h0 h7 h29 h61 h70 h120 h131)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1804 (r126 m) h7 h0 h63 h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h131))
    (fun h64 => ctx.cL511 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0 h70 (Seeds.swap_last h131))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h70 : W70 m) (h120 : W120 m) (h131 : W131 m) : False :=
  t13279 ctx m h0 h7 h29 h70 h120 h131

theorem t13280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h70 : W70 m) (h120 : W120 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1693 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h29) (Seeds.swap_last h70))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => L1704 ctx m h0 h7 h29 h70 h120 h131)

theorem L1781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h70 : W70 m) (h120 : W120 m) (h180 : W180 m) : False :=
  t13280 ctx m h0 h7 h29 h70 h120 h180

theorem t13281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => ctx.cL11 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_first h61) (Seeds.swap_last h0) (Seeds.swap_first h80))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL4 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h61) (Seeds.swap_last h0))
    (fun h183 => ctx.cL20 (r2580 m) h183 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h184 => ctx.cL990 (r272 m) h61 h66 (Seeds.swap_last h0) h29 (Seeds.swap_last h7) h184 (Seeds.swap_last h124))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t13282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => t13281 ctx m h0 h7 h29 h61 h66 h80 h101 h124)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL1808 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h101) (Seeds.swap_last h124) (Seeds.swap_last h7))
    (fun h70 => Seeds.unit60 (r1344 m) h124 h70 h101)
    (fun h71 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t13283 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1098 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last h182) h80 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h156) (Seeds.swap_last h101))
    (fun h157 => ctx.cL1770 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h124) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h158 => ctx.cL11 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h80) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL54 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) h80 (Seeds.swap_first h67) (Seeds.swap_last h160) (Seeds.swap_last h101))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t13284 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cK69 (r1688 m) h63 (Seeds.swap_first h66) h182 h80 (Seeds.swap_last h101))
    (fun h67 => t13283 ctx m h7 h29 h63 h67 h80 h101 h124 h182)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit60 (r1344 m) h124 h70 h101)
    (fun h71 => ctx.cL1626 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_first h71) h63 (Seeds.swap_last (Seeds.swap_first h124)))

theorem t13285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t13284 ctx m h7 h29 h63 h80 h101 h124 h182)
    (fun h183 => ctx.cL1749 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h183 h0 h80 h29)
    (fun h184 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t13286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13282 ctx m h0 h7 h29 h61 h80 h101 h124)
    (fun h62 => ctx.cL1609 (r168 m) (Seeds.swap_last h7) h62 h80 h0 (Seeds.swap_first h29) h101)
    (fun h63 => t13285 ctx m h0 h7 h29 h63 h80 h101 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) : False :=
  t13286 ctx m h0 h7 h29 h80 h101 h124

theorem t13287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1387 (r126 m) h7 h0 h61 h80 (Seeds.swap_last h143) h127)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL1408 (r126 m) h7 h0 h61 h80 h124 h129)
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t13288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1632 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h124) (Seeds.swap_last h63))
    (fun h127 => ctx.cL1020 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t13289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1204 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) h80 (Seeds.swap_first h66))
    (fun h67 => t13288 ctx m h0 h7 h29 h63 h67 h80 h124 h143 h182)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL111 (r126 m) h7 h0 h80 h71 h124 (Seeds.swap_last h143))

theorem t13290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL114 (r1856 m) (Seeds.swap_last h124) h180 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h80) (Seeds.swap_first h0))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t13289 ctx m h0 h7 h29 h63 h80 h124 h143 h182)
    (fun h183 => ctx.cL1749 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h183 h0 h80 h29)
    (fun h184 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t13291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13287 ctx m h0 h7 h29 h61 h80 h124 h143)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t13290 ctx m h0 h7 h29 h63 h80 h124 h143)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  t13291 ctx m h0 h7 h29 h80 h124 h143

theorem t13292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL371 m h0 h7 h14 h29 h124 h180)
    (fun h15 => L1732 ctx (r422 m) h97 (Seeds.swap_last h61) (Seeds.swap_first h82) (Seeds.swap_last h0) (Seeds.swap_first h15) (Seeds.swap_first h180))
    (fun h16 => ctx.cL455 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h97 (Seeds.swap_last h0) h82 h16)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t13293 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => t13292 ctx m h0 h7 h29 h61 h82 h97 h124 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL188 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h97 (Seeds.swap_last h0) h183 (Seeds.swap_last h7) h82)
    (fun h184 => ctx.cL1429 (r126 m) h7 h0 h82 h124 h184)
    (fun h185 => ctx.cL440 (r126 m) h7 h0 h61 h82 (Seeds.swap_first h29) h185)

theorem t13294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13293 ctx m h0 h7 h29 h61 h82 h97 h124)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => ctx.cL342 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last h82) (Seeds.swap_first h97))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) : False :=
  t13294 ctx m h0 h7 h29 h82 h97 h124

theorem t13295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h82 : W82 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => ctx.cL1695 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h128 h120 (Seeds.swap_last h29))
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem L1726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h82 : W82 m) (h120 : W120 m) (h128 : W128 m) : False :=
  t13295 ctx m h0 h7 h29 h82 h120 h128

theorem t13296 (ctx : Inputs G) (m : Model G) (h29 : W29 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h120 : W120 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1742 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h157 => Seeds.unit6 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h157) (Seeds.swap_last h181))
    (fun h158 => Seeds.unit74 (r2802 m) h120 h181 h158 (Seeds.swap_first h83))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL1566 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) h120 (Seeds.swap_last h160) h83 (Seeds.swap_first h139))
    (fun h161 => ctx.cL1564 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 (Seeds.swap_last h61) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t13297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t13296 ctx m h29 h61 h83 h97 h120 h139 h181)
    (fun h140 => ctx.cL270 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h97) h120 (Seeds.swap_last h7) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => ctx.cL309 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t13298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h83 : W83 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t13297 ctx m h0 h7 h29 h61 h83 h97 h120 h181)
    (fun h98 => ctx.cL1795 (r126 m) h7 h0 h61 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h120)) h181)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL597 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h120)) h0)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t13299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h83 : W83 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13298 ctx m h0 h7 h29 h61 h83 h120 h181)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL123 (r1860 m) h181 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1701 ctx, L1757 ctx, L1635 ctx, L1717 ctx, L1750 ctx, L1828 ctx, L1614 ctx, L1659 ctx, L1692 ctx, L1704 ctx, L1781 ctx, L1732 ctx, L1754 ctx, L1761 ctx, L1726 ctx, t13299 ctx⟩

end SevenDirections.Checked.B172
