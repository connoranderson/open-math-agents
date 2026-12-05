import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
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
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 165. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B164

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL287 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W159 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL39 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W131 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL382 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W122 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL606 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W161 m → False
  cL545 : ∀ m : Model G, W0 m → W7 m → W29 m → W100 m → W120 m → W128 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL577 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W80 m → W100 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL913 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W142 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL952 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W71 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL921 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W82 m → W141 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL910 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W142 m → False
  cL740 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W130 m → False
  cL1037 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W184 m → False
  cL813 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W79 m → W123 m → W141 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1133 : ∀ m : Model G, W0 m → W7 m → W34 m → W45 m → W142 m → False
  cL1211 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W161 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1229 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W65 m → False
  cL1117 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W100 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1402 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1551 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → False
  cL1528 : ∀ m : Model G, W0 m → W7 m → W28 m → W96 m → W125 m → False
  cL1254 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W68 m → False
  cL1587 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W128 m → False
  cL1425 : ∀ m : Model G, W0 m → W7 m → W45 m → W120 m → W142 m → False
  cL1487 : ∀ m : Model G, W0 m → W7 m → W47 m → W127 m → W159 m → False
  cL1590 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W79 m → W125 m → False
  cL1521 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W71 m → False
  cL1397 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W44 m → W66 m → False
  cL1299 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W143 m → W160 m → False
  cL1339 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W129 m → W185 m → False
  cL1261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W96 m → False
  cL1312 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → W69 m → False
  cL1266 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W80 m → W159 m → False
  cL1403 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W79 m → W123 m → False
  cL1358 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W99 m → False
  cL1387 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W131 m → W141 m → False
  cL1246 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W83 m → W129 m → False
  cL1396 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W66 m → W129 m → False
  cL1536 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W139 m → W182 m → False
  cL1262 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W156 m → W185 m → False
  cL1526 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W128 m → W160 m → False
  cL1257 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W143 m → False
  cL1568 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W122 m → W126 m → False
  cL1566 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W140 m → W156 m → False
  cL1422 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W67 m → W129 m → False
  cL1271 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W98 m → W156 m → False
  cL1531 : ∀ m : Model G, W0 m → W7 m → W29 m → W101 m → W143 m → W180 m → False
  cL1517 : ∀ m : Model G, W0 m → W7 m → W33 m → W68 m → W139 m → W180 m → False
  cL1484 : ∀ m : Model G, W0 m → W7 m → W33 m → W71 m → W140 m → W183 m → False
  cL1472 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W69 m → W130 m → False
  cL1476 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W66 m → W129 m → W158 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1671 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → False
  cL1825 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W99 m → False
  cL1606 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W99 m → False
  cL1815 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W81 m → False
  cL1706 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → False
  cL1664 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W81 m → False
  cL1786 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W62 m → False
  ct12651 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W44 m → W120 m → W142 m → False
  ct12654 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W64 m → W79 m → W120 m → W142 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1658 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W120 m → False
  cL1625 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1624 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W99 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1626 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W180 m → False
  cL1669 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → False
  cL1687 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W142 m → False
  cL1660 : ∀ m : Model G, W0 m → W7 m → W27 m → W79 m → W185 m → False
  cL1744 : ∀ m : Model G, W0 m → W7 m → W27 m → W99 m → W181 m → False
  cL1705 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W161 m → False
  cL1793 : ∀ m : Model G, W0 m → W7 m → W28 m → W97 m → W142 m → False
  cL1662 : ∀ m : Model G, W0 m → W7 m → W28 m → W128 m → W160 m → False
  cL1763 : ∀ m : Model G, W0 m → W7 m → W28 m → W142 m → W161 m → False
  cL1797 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W142 m → False
  cL1826 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W141 m → False
  cL1808 : ∀ m : Model G, W0 m → W7 m → W29 m → W69 m → W126 m → False
  cL1727 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W128 m → False

theorem t12655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch26 m
    (fun h156 => ctx.cK61 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h157 => Seeds.six17 (r1032 m) (Seeds.swap_last (Seeds.swap_first h0)) h65 h157 (Seeds.swap_first h44) (Seeds.swap_last h79) h100 h26)
    (fun h158 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h159 => ctx.cL1351 m h0 h7 h26 h44 h159)
    (fun h160 => ctx.cL20 (r368 m) h26 (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t12656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h100 : W100 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12655 ctx m h0 h7 h26 h31 h44 h65 h79 h100 h120)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL970 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h34 => ctx.cL251 m h0 h7 h26 h34 h44 h120)
    (fun h35 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))

theorem t12657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => ctx.cL138 m h0 h7 h16 h26 h79 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t12656 ctx m h0 h7 h16 h26 h44 h65 h79 h100 h120 h142)
    (fun h101 => ctx.cL545 (r126 m) h7 h0 (Seeds.swap_first h65) h101 (Seeds.swap_last (Seeds.swap_first h120)) h142)

theorem t12658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h79 : W79 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cK61 m h0 h7 h26 h63 h120)
    (fun h64 => ctx.ct12654 m h0 h7 h16 h26 h44 h64 h79 h120 h142)
    (fun h65 => t12657 ctx m h0 h7 h16 h26 h44 h65 h79 h120 h142)

theorem t12659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1786 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h69) (Seeds.swap_first h44))
    (fun h70 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL547 m h0 h7 h26 h44 h71)

theorem t12660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h83 : W83 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cK61 m h0 h7 h26 h63 h120)
    (fun h64 => t12659 ctx m h0 h7 h16 h26 h44 h64 h83 h120 h142)
    (fun h65 => ctx.cL36 (r722 m) (Seeds.swap_first h0) h16 h65 (Seeds.swap_first h83))

theorem t12661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t12658 ctx m h0 h7 h16 h26 h44 h79 h120 h142)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL1330 m h0 h7 h26 h44 h81)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t12660 ctx m h0 h7 h16 h26 h44 h83 h120 h142)

theorem t12662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.ct12651 m h0 h7 h15 h26 h44 h120 h142)
    (fun h16 => t12661 ctx m h0 h7 h16 h26 h44 h120 h142)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t12663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t12662 ctx m h0 h7 h26 h44 h120 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) : False :=
  t12663 ctx m h0 h7 h26 h44 h120

theorem L1625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) : False :=
  ctx.cK61 m h0 h7 h26 h63 h120

theorem t12664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h82 : W82 m) (h99 : W99 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1083 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h99) (Seeds.swap_first h82))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL913 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h99) h15)
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => ctx.cL637 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) h47 (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h0))

theorem t12665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h99 : W99 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1825 (r126 m) h7 h0 (Seeds.swap_last h14) h82 (Seeds.swap_first h99))
    (fun h15 => t12664 ctx m h0 h7 h15 h26 h82 h99)
    (fun h16 => ctx.cL1487 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h0) h16)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem L1624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h99 : W99 m) : False :=
  t12665 ctx m h0 h7 h26 h82 h99

theorem t12666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => L1658 ctx m h0 h7 h26 h44 h120)
    (fun h45 => ctx.cL1425 m h0 h7 h45 h120 h142)
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => Seeds.five2 (r2964 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))

theorem L1619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h120 : W120 m) (h142 : W142 m) : False :=
  t12666 ctx m h0 h7 h26 h120 h142

theorem t12667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h125 : W125 m) (h180 : W180 m) : False :=
  t12667 ctx m h0 h7 h26 h125 h180

theorem t12668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL813 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h27 h0 (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL1706 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last h44))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL1254 (r126 m) h7 h0 (Seeds.swap_first h65) h83 h44)

theorem t12669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t12668 ctx m h0 h7 h27 h44 h65 h120 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t12670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => t12669 ctx m h0 h7 h27 h44 h65 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cK74 m h0 h7 h27 h65 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) : False :=
  t12670 ctx m h0 h7 h27 h44 h65

theorem t12671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1403 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h27 h0 (Seeds.swap_last h142))
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => ctx.cL1815 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h142) h0)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => ctx.cL1587 (r126 m) h7 h0 (Seeds.swap_first h65) h83 h142)

theorem L1687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h142 : W142 m) : False :=
  t12671 ctx m h0 h7 h27 h65 h142

theorem t12672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h64 : W64 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL753 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 (Seeds.swap_last h185))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL1513 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 (Seeds.swap_last h185))
    (fun h125 => ctx.cL1590 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t12673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL753 (r126 m) h7 h0 h61 h27 h185)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => t12672 ctx m h0 h7 h27 h64 h79 h185)
    (fun h65 => ctx.cL1513 m h0 h7 h27 h65 h185)

theorem L1660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h79 : W79 m) (h185 : W185 m) : False :=
  t12673 ctx m h0 h7 h27 h79 h185

theorem t12674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h62 : W62 m) (h99 : W99 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => ctx.cL287 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h99 (Seeds.swap_first h181))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL1330 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h7))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))

theorem t12675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h99 : W99 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL921 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h181) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h62 => t12674 ctx m h0 h7 h27 h62 h99 h181)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L1744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h99 : W99 m) (h181 : W181 m) : False :=
  t12675 ctx m h0 h7 h27 h99 h181

theorem t12676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h79 : W79 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1566 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last h35) h28 h79 (Seeds.swap_last h96))
    (fun h97 => ctx.cL1551 m h0 h7 h28 h44 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cK61 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h44)) h35)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t12677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1568 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) h15 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h161))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL622 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h44 (Seeds.swap_first h161))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t12676 ctx m h0 h7 h15 h28 h35 h44 h79 h161)

theorem t12678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h99 : W99 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL577 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h127 h31 h28 (Seeds.swap_first h161))
    (fun h128 => ctx.cL733 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_first h99) (Seeds.swap_last h142) (Seeds.swap_last h128))
    (fun h129 => ctx.cL6 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h129 h31 h28)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => ctx.cL455 m h0 h7 h15 h28 h131 h161)

theorem t12679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h99 : W99 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL1211 m h0 h7 h44 h121 h161)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five0 (r1982 m) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h125 => t12678 ctx m h0 h7 h15 h28 h31 h44 h99 h125 h142 h161)

theorem t12680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h83 : W83 m) (h99 : W99 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12679 ctx m h0 h7 h15 h28 h31 h44 h61 h99 h142 h161)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL143 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_last h28) (Seeds.swap_first h63) h15 (Seeds.swap_first h83))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL606 m h0 h7 h28 h44 h65 h161)

theorem t12681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h83 : W83 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL1551 m h0 h7 h28 h44 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => t12680 ctx m h0 h7 h15 h28 h31 h44 h83 h99 h142 h161)
    (fun h100 => ctx.cL717 (r722 m) (Seeds.swap_first h0) h15 h7 h31 h44 h100)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t12682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1531 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last h35) (Seeds.swap_first h161) (Seeds.swap_first h83) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1536 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h181) (Seeds.swap_first h83) h7)
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => ctx.cL1246 (r2580 m) h183 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h0) (Seeds.swap_last h142))
    (fun h184 => ctx.cL1037 m h0 h7 h28 h120 h142 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t12683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => t12682 ctx m h0 h7 h15 h28 h35 h44 h63 h83 h96 h120 h142 h161)
    (fun h121 => ctx.cL1211 m h0 h7 h44 h121 h161)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five0 (r1982 m) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h125 => ctx.cL1472 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h161 (Seeds.swap_last h44) (Seeds.swap_last h142) (Seeds.swap_first h96) (Seeds.swap_last h35))

theorem t12684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h83 : W83 m) (h96 : W96 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL143 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) h35 h83 (Seeds.swap_first h15))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t12683 ctx m h0 h7 h15 h28 h35 h44 h63 h83 h96 h142 h161)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL606 m h0 h7 h28 h44 h65 h161)

theorem t12685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h83 : W83 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => t12684 ctx m h0 h7 h15 h28 h35 h44 h83 h96 h142 h161)
    (fun h97 => ctx.cL1551 m h0 h7 h28 h44 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL1299 (r722 m) (Seeds.swap_first h0) h15 h7 (Seeds.swap_last h35) (Seeds.swap_first h83) h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t12686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h83 : W83 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12681 ctx m h0 h7 h15 h28 h31 h44 h83 h142 h161)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL622 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h44 (Seeds.swap_first h161))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t12685 ctx m h0 h7 h15 h28 h35 h44 h83 h142 h161)

theorem t12687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t12677 ctx m h0 h7 h15 h28 h44 h79 h142 h161)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t12686 ctx m h0 h7 h15 h28 h44 h83 h142 h161)

theorem t12688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1606 (r1998 m) (Seeds.swap_last h142) (Seeds.swap_last h81) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0))
    (fun h67 => ctx.cL910 m h0 h7 h16 h28 h67 h142)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL281 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h70 => ctx.cL1257 (r26 m) (Seeds.swap_last h0) h31 h16 h70 h125 (Seeds.swap_first h161))
    (fun h71 => ctx.cL952 m h0 h7 h28 h44 h71)

theorem t12689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h100 : W100 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1484 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h79) (Seeds.swap_last h16))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t12688 ctx m h0 h7 h16 h28 h31 h44 h81 h100 h125 h142 h161 h180)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t12690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h100 : W100 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t12689 ctx m h0 h7 h16 h28 h31 h44 h100 h125 h142 h161 h180)
    (fun h181 => ctx.cL1664 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h44) (Seeds.swap_first h161) (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t12691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL1551 m h0 h7 h28 h44 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL1476 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h161 (Seeds.swap_last h44) (Seeds.swap_first h99) (Seeds.swap_first h31) h16)
    (fun h100 => t12690 ctx m h0 h7 h16 h28 h31 h44 h100 h125 h142 h161)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t12692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL448 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h7 h16)
    (fun h121 => ctx.cL1211 m h0 h7 h44 h121 h161)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five0 (r1982 m) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h125 => t12691 ctx m h0 h7 h16 h28 h31 h44 h125 h142 h161)

theorem t12693 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12692 ctx m h0 h7 h16 h28 h31 h44 h142 h161)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL622 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h44 (Seeds.swap_first h161))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL687 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h142) (Seeds.swap_first h161) h28)

theorem t12694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t12687 ctx m h0 h7 h15 h28 h44 h142 h161)
    (fun h16 => t12693 ctx m h0 h7 h16 h28 h44 h142 h161)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t12695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t12694 ctx m h0 h7 h28 h44 h142 h161)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h161 : W161 m) : False :=
  t12695 ctx m h0 h7 h28 h44 h161

theorem t12696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL1551 m h0 h7 h28 h44 h97)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL14 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h142))
    (fun h47 => Seeds.unit74 (r1345 m) h142 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) h97)

theorem L1793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h97 : W97 m) (h142 : W142 m) : False :=
  t12696 ctx m h0 h7 h28 h97 h142

theorem t12697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h63 : W63 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => ctx.cL1517 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h160) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t12698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit100 (r3702 m) (Seeds.swap_last (Seeds.swap_first h15)) h61 (Seeds.swap_first h128) (Seeds.swap_first h160) h7)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t12697 ctx m h0 h15 h28 h63 h128 h160)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1526 m h0 h7 h28 h65 h128 h160)

theorem t12699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h128 : W128 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1262 (r126 m) h7 h0 h63 h28 h181 h160)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1526 m h0 h7 h28 h65 h128 h160)

theorem t12700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h128 : W128 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t12699 ctx m h0 h7 h28 h120 h128 h160 h181)
    (fun h121 => ctx.cL1229 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) h160 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => ctx.cL740 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128))

theorem t12701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h68 : W68 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1396 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h28))
    (fun h181 => t12700 ctx m h0 h7 h28 h128 h160 h181)
    (fun h182 => ctx.cL1339 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h182) (Seeds.swap_last h28) (Seeds.swap_first h7))
    (fun h183 => L1660 ctx (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h7))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r600 m) h28 h128 h185)

theorem t12702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h68 : W68 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL672 (r782 m) (Seeds.swap_first h42) h28 h7 h31 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h160))
    (fun h43 => ctx.cL1671 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h44 => ctx.cL342 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h160) (Seeds.swap_first h44) (Seeds.swap_last h28))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t12701 ctx m h0 h7 h17 h28 h31 h46 h68 h128 h160)
    (fun h47 => ctx.cL1671 m h0 h7 h47 h128)

theorem t12703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h68 : W68 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12702 ctx m h0 h7 h17 h28 h31 h68 h128 h160)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => ctx.cL219 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h160 (Seeds.swap_last h68))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t12704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t12703 ctx m h0 h7 h17 h28 h68 h128 h160)
    (fun h69 => ctx.cL329 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h128) (Seeds.swap_last h69) (Seeds.swap_first h0))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t12705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t12698 ctx m h0 h7 h15 h28 h128 h160)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => t12704 ctx m h0 h7 h17 h28 h128 h160)

theorem L1662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h128 : W128 m) (h160 : W160 m) : False :=
  t12705 ctx m h0 h7 h28 h128 h160

theorem t12706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => L1705 ctx m h0 h7 h28 h44 h161)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL14 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h142))
    (fun h47 => ctx.cL14 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))

theorem L1763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h142 : W142 m) (h161 : W161 m) : False :=
  t12706 ctx m h0 h7 h28 h142 h161

theorem t12707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h44 : W44 m) (h67 : W67 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1358 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_first h29) h0 (Seeds.swap_first h34))
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => ctx.cL39 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 h67 (Seeds.swap_first h29) h34)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL1271 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_last h15) (Seeds.swap_last h67) (Seeds.swap_first h131) h0)

theorem t12708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h44 : W44 m) (h67 : W67 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL1248 (r722 m) (Seeds.swap_first h0) h15 h34 h127)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cL1422 m h0 h7 h29 h44 h67 h129)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => t12707 ctx m h0 h7 h15 h29 h34 h44 h67 h131 h142)

theorem t12709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h44 : W44 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1397 m h0 h7 h15 h29 h44 h66)
    (fun h67 => t12708 ctx m h0 h7 h15 h29 h34 h44 h67 h142)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL1671 (r126 m) h7 h0 h71 h142)

theorem t12710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t12709 ctx m h0 h7 h15 h29 h34 h44 h142)
    (fun h45 => ctx.cL1133 m h0 h7 h34 h45 h142)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem t12711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t12710 ctx m h0 h7 h15 h29 h34 h142)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L1797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h142 : W142 m) : False :=
  t12711 ctx m h0 h7 h29 h34 h142

theorem t12712 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h128 : W128 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1122 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL1248 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 h141)
    (fun h83 => ctx.cL274 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_first h31) (Seeds.swap_first h7) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t12713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h68 : W68 m) (h128 : W128 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12712 ctx m h7 h15 h29 h31 h68 h128 h141)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => ctx.cL1706 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h7 (Seeds.swap_last h68))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.cL1254 m h0 h7 h29 h35 h68)

theorem t12714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h68 : W68 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t12713 ctx m h0 h7 h15 h29 h68 h128 h141)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t12715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t12714 ctx m h0 h7 h15 h29 h68 h141)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => ctx.cL957 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h141) (Seeds.swap_first h7) h29)

theorem L1826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h141 : W141 m) : False :=
  t12715 ctx m h0 h7 h29 h68 h141

theorem t12716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h126 : W126 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1261 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h31 h7 (Seeds.swap_first h0) h122)
    (fun h43 => ctx.cL1312 m h0 h7 h16 h31 h43 h69)
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.six52 (r876 m) h182 (Seeds.swap_first h143) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h101)) h126 h122 (Seeds.swap_last h16))
    (fun h46 => ctx.cL382 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_last h80) (Seeds.swap_first h29) h46 (Seeds.swap_first h122))
    (fun h47 => ctx.cL195 (r390 m) h62 (Seeds.swap_last h7) h47 (Seeds.swap_first h122) (Seeds.swap_first h126))

theorem t12717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL542 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h29))
    (fun h141 => ctx.cL1117 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) h141 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h29))
    (fun h142 => Seeds.five7 (r176 m) h62 h80 (Seeds.swap_first h122) (Seeds.swap_last h142) (Seeds.swap_first h126))
    (fun h143 => t12716 ctx m h0 h7 h16 h29 h31 h62 h69 h80 h101 h122 h126 h143 h182)

theorem t12718 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five0 (r1160 m) (Seeds.swap_last h126) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h62))
    (fun h182 => t12717 ctx m h0 h7 h16 h29 h31 h62 h69 h80 h101 h122 h126 h182)
    (fun h183 => ctx.cL1387 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) h122 h183 (Seeds.swap_first h80))
    (fun h184 => Seeds.five6 (r3270 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h184) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h185 => ctx.cL36 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h185) h62)

theorem t12719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => L1705 ctx (r302 m) h96 (Seeds.swap_last h62) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_first h126))
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL1521 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h62) h126)
    (fun h101 => t12718 ctx m h0 h7 h16 h29 h31 h62 h69 h80 h101 h122 h126)

theorem t12720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t12719 ctx m h0 h7 h16 h29 h31 h62 h69 h80 h122 h126)
    (fun h32 => ctx.cL1568 m h0 h7 h29 h32 h122 h126)
    (fun h33 => Seeds.unit6 (r866 m) h126 h33 h69)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL625 (r2934 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h29) (Seeds.swap_last h0) (Seeds.swap_first h69) h35 (Seeds.swap_first h126))

theorem t12721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => L1705 ctx (r302 m) h96 (Seeds.swap_last h62) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_first h126))
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL1266 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h100) h122)
    (fun h101 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))

theorem t12722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h80 : W80 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t12720 ctx m h0 h7 h16 h29 h62 h69 h80 h122 h126)
    (fun h17 => t12721 ctx m h0 h7 h17 h29 h62 h69 h80 h122 h126)

theorem t12723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL333 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h126 (Seeds.swap_first h83) h7)
    (fun h32 => ctx.cL1568 m h0 h7 h29 h32 h122 h126)
    (fun h33 => Seeds.unit6 (r866 m) h126 h33 h69)
    (fun h34 => ctx.cL143 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) h69 (Seeds.swap_first h29) h34)
    (fun h35 => ctx.cL625 (r2934 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h29) (Seeds.swap_last h0) (Seeds.swap_first h69) h35 (Seeds.swap_first h126))

theorem t12724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => t12722 ctx m h0 h7 h29 h62 h69 h80 h122 h126)
    (fun h81 => Seeds.unit60 (r1387 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL970 m h0 h7 h29 h82 h126)
    (fun h83 => t12723 ctx m h0 h7 h29 h62 h69 h83 h122 h126)

theorem t12725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL1528 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h69) (Seeds.swap_first h7))
    (fun h122 => t12724 ctx m h0 h7 h29 h62 h69 h122 h126)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t12726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h69 : W69 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL927 (r126 m) h7 h0 h61 (Seeds.swap_first h29) (Seeds.swap_first h126))
    (fun h62 => t12725 ctx m h0 h7 h29 h62 h69 h126)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL1402 (r126 m) h7 h0 h64 (Seeds.swap_first h29) (Seeds.swap_first h126))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h69 : W69 m) (h126 : W126 m) : False :=
  t12726 ctx m h0 h7 h29 h69 h126

theorem t12727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h83 : W83 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => ctx.cL1815 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last h128) h7)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem L1727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h83 : W83 m) (h128 : W128 m) : False :=
  t12727 ctx m h0 h7 h29 h83 h128

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1658 ctx, L1625 ctx, L1624 ctx, L1619 ctx, L1626 ctx, L1669 ctx, L1687 ctx, L1660 ctx, L1744 ctx, L1705 ctx, L1793 ctx, L1662 ctx, L1763 ctx, L1797 ctx, L1826 ctx, L1808 ctx, L1727 ctx⟩

end SevenDirections.Checked.B164
