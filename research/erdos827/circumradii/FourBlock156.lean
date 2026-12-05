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

/-! Conditional deductions for the seven-point chord proof, block 157. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B156

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL2 : ∀ m : Model G, W0 m → W7 m → W25 m → W80 m → W124 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL96 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W69 m → W96 m → False
  cL256 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W123 m → W158 m → False
  cL30 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W79 m → W124 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL217 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W80 m → W143 m → False
  cL97 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W79 m → W129 m → W138 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False
  cL489 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W185 m → False
  cL693 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W70 m → W83 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL662 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W42 m → W97 m → False
  cL437 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W98 m → W140 m → False
  cL444 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W66 m → W79 m → False
  cL668 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W82 m → W120 m → False
  cL450 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W121 m → W131 m → False
  cL590 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W66 m → W120 m → W139 m → False
  cL582 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W42 m → W61 m → W69 m → False
  cL534 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W79 m → W127 m → False
  cL393 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W64 m → W69 m → W127 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL809 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W126 m → W184 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL824 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W120 m → W159 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL917 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W120 m → W130 m → False
  cL968 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W101 m → W126 m → False
  cL855 : ∀ m : Model G, W0 m → W7 m → W43 m → W121 m → W130 m → W139 m → False
  cL834 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → W160 m → False
  cL1002 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W63 m → False
  cL942 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W143 m → W159 m → False
  cL784 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W61 m → W120 m → False
  cL788 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W139 m → False
  cL835 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W43 m → W82 m → W129 m → False
  cL828 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W67 m → W122 m → W131 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1193 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W180 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1068 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W141 m → False
  cL1124 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W47 m → W126 m → False
  cL1076 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W61 m → W125 m → False
  cL1238 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W98 m → W120 m → False
  cL1131 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W81 m → W100 m → False
  cL1138 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W98 m → False
  cL1201 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W184 m → False
  cL1155 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W80 m → W121 m → W182 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1579 : ∀ m : Model G, W0 m → W7 m → W27 m → W81 m → W100 m → False
  cL1245 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → False
  cL1530 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → False
  cL1429 : ∀ m : Model G, W0 m → W7 m → W34 m → W121 m → W161 m → False
  cL1425 : ∀ m : Model G, W0 m → W7 m → W45 m → W120 m → W142 m → False
  cL1424 : ∀ m : Model G, W0 m → W7 m → W125 m → W126 m → W143 m → False
  cL1373 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W160 m → False
  cL1419 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W101 m → False
  cL1469 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W127 m → False
  cL1428 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W127 m → W141 m → False
  cL1455 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W66 m → W124 m → False
  cL1434 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W68 m → W124 m → False
  cL1413 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W66 m → W121 m → False
  cL1492 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W181 m → False
  cL1479 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W181 m → False
  cL1339 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W129 m → W185 m → False
  cL1261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W96 m → False
  cL1374 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W67 m → W121 m → False
  cL1556 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W66 m → W83 m → False
  cL1465 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W98 m → False
  cL1453 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W65 m → W139 m → False
  cL1548 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W64 m → W69 m → False
  cL1286 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W98 m → W159 m → False
  cL1451 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W63 m → W157 m → False
  cL1510 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W68 m → False
  cL1481 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W181 m → False
  cL1407 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W67 m → W97 m → False
  cL1313 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W66 m → W129 m → False
  cL1423 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W98 m → W184 m → False
  cL1460 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W185 m → False
  cL1274 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W124 m → W185 m → False
  cL1420 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W79 m → False
  cL1247 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W46 m → W139 m → False
  cL1302 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W67 m → W130 m → False
  cL1476 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W66 m → W129 m → W158 m → False
  cL1342 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W79 m → False
  ct12012 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W65 m → W66 m → W79 m → W142 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1368 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W66 m → W79 m → False
  cL1300 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W100 m → W120 m → False
  cL1584 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W66 m → W98 m → W120 m → False
  cL1514 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W66 m → W129 m → W138 m → False
  cL1395 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W79 m → W127 m → False
  cL1580 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W32 m → W66 m → W143 m → False
  cL1244 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W129 m → W158 m → False
  cL1273 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W61 m → W120 m → W142 m → False
  cL1311 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W69 m → W127 m → False
  cL1275 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W65 m → W69 m → W127 m → False
  cL1539 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W66 m → W81 m → W182 m → False
  cL1356 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W127 m → W141 m → False
  cL1494 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W66 m → W127 m → W157 m → False
  cL1333 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W63 m → W121 m → False
  cL1459 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W62 m → W67 m → W131 m → False
  cL1340 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W42 m → W63 m → W120 m → False
  cL1376 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W43 m → W66 m → W139 m → False
  cL1534 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W67 m → W81 m → W129 m → False
  cL1477 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W67 m → W129 m → W183 m → False
  cL1561 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W69 m → W79 m → W126 m → False
  cL1308 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W70 m → W125 m → W126 m → False

theorem t12013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1261 (r1478 m) (Seeds.swap_first h66) h63 h0 h79 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142))
    (fun h64 => ctx.cL444 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h64) (Seeds.swap_last h44) h26 (Seeds.swap_last h66) h0)
    (fun h65 => ctx.ct12012 m h0 h7 h16 h26 h44 h65 h66 h79 h142)

theorem t12014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t12013 ctx m h0 h7 h16 h26 h44 h66 h79 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) : False :=
  t12014 ctx m h0 h7 h16 h26 h44 h66 h79

theorem t12015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1556 (r170 m) (Seeds.swap_last h7) h79 h63 h0 h26 (Seeds.swap_first h100))
    (fun h80 => Seeds.five2 (r194 m) h80 h7 h63 (Seeds.swap_first h100))
    (fun h81 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h82 => ctx.cL668 m h0 h7 h16 h26 h63 h82 h120)
    (fun h83 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))

theorem L1300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h100 : W100 m) (h120 : W120 m) : False :=
  t12015 ctx m h0 h7 h16 h26 h63 h100 h120

theorem t12016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h66 : W66 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL437 (r62 m) h42 h26 h7 h33 (Seeds.swap_last h0) (Seeds.swap_last h66) (Seeds.swap_last h120))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL256 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_last h120) h33 h66)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL489 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66) (Seeds.swap_last h26) (Seeds.swap_last h120))

theorem t12017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h66 : W66 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1469 (r26 m) (Seeds.swap_last h0) h31 h26 h7 h98 h120)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => t12016 ctx m h0 h7 h16 h26 h33 h66 h98 h120)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL1238 m h0 h7 h26 h35 h98 h120)

theorem L1584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h66 : W66 m) (h98 : W98 m) (h120 : W120 m) : False :=
  t12017 ctx m h0 h7 h16 h26 h66 h98 h120

theorem t12018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL1420 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) h158 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h7 h138)
    (fun h123 => ctx.cL6 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7 h16)
    (fun h124 => ctx.cL1247 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h129 (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last h27))
    (fun h125 => ctx.cL393 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h16 h125 (Seeds.swap_first h129) h66)

theorem t12019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL561 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h129 (Seeds.swap_first h0) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h158 => t12018 ctx m h0 h7 h16 h27 h32 h66 h129 h138 h158)
    (fun h159 => ctx.cL20 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h159))
    (fun h160 => ctx.cL645 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last h45) (Seeds.swap_first h160) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h161 => ctx.cL342 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_first h161) h27)

theorem t12020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h66 : W66 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1076 m h0 h7 h16 h45 h61 h125)
    (fun h62 => ctx.cL1286 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h129 (Seeds.swap_first h161) (Seeds.swap_last h27) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL1407 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_first h66) (Seeds.swap_first h138) h129)
    (fun h65 => ctx.cL857 m h0 h7 h16 h27 h65 h66)

theorem t12021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit61 (r2041 m) h122 h129 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h161) h35)
    (fun h123 => ctx.cL6 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7 h16)
    (fun h124 => ctx.cL1247 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h129 (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last h27))
    (fun h125 => t12020 ctx m h0 h7 h16 h27 h45 h66 h125 h129 h138 h161)

theorem t12022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL561 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h129 (Seeds.swap_first h0) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h158 => ctx.cL662 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last h45) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h129) h16 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h159 => ctx.cL20 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h159))
    (fun h160 => ctx.cL645 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last h45) (Seeds.swap_first h160) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h161 => t12021 ctx m h0 h7 h16 h27 h35 h45 h66 h129 h138 h161)

theorem t12023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL342 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_first h129) h16)
    (fun h32 => t12019 ctx m h0 h7 h16 h27 h32 h45 h66 h129 h138)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t12022 ctx m h0 h7 h16 h27 h35 h45 h66 h129 h138)

theorem t12024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2777 m) h66 h42 (Seeds.swap_first h138))
    (fun h43 => ctx.cL1453 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h129 (Seeds.swap_first h0) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t12023 ctx m h0 h7 h16 h27 h45 h66 h129 h138)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1313 m h0 h7 h27 h47 h66 h129)

theorem L1514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) : False :=
  t12024 ctx m h0 h7 h16 h27 h66 h129 h138

theorem t12025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h79 : W79 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => ctx.cL900 (r998 m) h127 h120 (Seeds.swap_first h31) (Seeds.swap_last h16) (Seeds.swap_first h79))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL927 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h16) (Seeds.swap_first h124))
    (fun h125 => Seeds.six4 (r2700 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h61) (Seeds.swap_last h0))

theorem t12026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h79 : W79 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => t12025 ctx m h0 h7 h16 h28 h31 h42 h61 h79 h127)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL1138 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_last h44) (Seeds.swap_first h28) (Seeds.swap_first h16) (Seeds.swap_last h31))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL534 m h0 h7 h16 h31 h47 h79 h127)

theorem t12027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h79 : W79 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12026 ctx m h0 h7 h16 h28 h31 h61 h79 h127)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1465 (r26 m) (Seeds.swap_last h0) h31 h28 h7 (Seeds.swap_first h63) h79)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1122 (r252 m) h31 (Seeds.swap_last h0) h65 (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h127)))

theorem L1395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h79 : W79 m) (h127 : W127 m) : False :=
  t12027 ctx m h0 h7 h16 h28 h31 h79 h127

theorem t12028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h66 : W66 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL917 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_last h156) (Seeds.swap_last h0) h28)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL582 (r782 m) (Seeds.swap_first h42) h28 h7 h32 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h158) h143)
    (fun h159 => ctx.cL942 m h0 h7 h16 h28 h42 h143 h159)
    (fun h160 => ctx.cL716 (r86 m) (Seeds.swap_last h42) h32 h16 h28 (Seeds.swap_last h0) (Seeds.swap_first h160))
    (fun h161 => ctx.cL20 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)

theorem t12029 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h66 : W66 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL438 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h66) (Seeds.swap_last h43) h28 (Seeds.swap_first h143))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL859 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_last h99) (Seeds.swap_first h143) h28)
    (fun h100 => ctx.cL1374 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h100)) h143 h32)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t12030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h66 : W66 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t12028 ctx m h0 h7 h16 h28 h32 h42 h66 h143)
    (fun h43 => t12029 ctx m h7 h16 h28 h32 h43 h66 h143)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem L1580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h66 : W66 m) (h143 : W143 m) : False :=
  t12030 ctx m h0 h7 h16 h28 h32 h66 h143

theorem t12031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL263 (r26 m) (Seeds.swap_last h0) h31 h28 h43 (Seeds.swap_first h129))
    (fun h32 => ctx.cL1302 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h66) (Seeds.swap_last h43) (Seeds.swap_first h16) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h33 => ctx.cL450 (r1034 m) (Seeds.swap_last h33) h158 (Seeds.swap_first h129) (Seeds.swap_last h28) h43 (Seeds.swap_last (Seeds.swap_first h96)) h66)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cK74 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h158) (Seeds.swap_last h28) (Seeds.swap_last h43))

theorem t12032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit80 (r3790 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h16))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit61 (r639 m) (Seeds.swap_first h28) h96 (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h158)) h184)
    (fun h185 => ctx.cL788 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last h129) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h158))

theorem t12033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL97 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h43 h158 (Seeds.swap_first h63) (Seeds.swap_last h96))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t12032 ctx m h0 h16 h28 h33 h43 h65 h70 h80 h96 h129 h158)

theorem t12034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL263 (r26 m) (Seeds.swap_last h0) h31 h28 h43 (Seeds.swap_first h129))
    (fun h32 => ctx.cL590 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h43) (Seeds.swap_first h70) (Seeds.swap_first h158) (Seeds.swap_last h0) h7)
    (fun h33 => t12033 ctx m h0 h7 h16 h28 h33 h43 h70 h80 h96 h129 h158)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cK74 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h158) (Seeds.swap_last h28) (Seeds.swap_last h43))

theorem t12035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h70 : W70 m) (h96 : W96 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t12034 ctx m h0 h7 h16 h28 h43 h70 h80 h96 h129 h158)
    (fun h81 => ctx.cL233 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h0 h70 h43 (Seeds.swap_last h158))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t12036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h96 : W96 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t12031 ctx m h0 h16 h28 h43 h66 h96 h129 h158)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t12035 ctx m h0 h7 h16 h28 h43 h70 h96 h129 h158)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t12037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h100 : W100 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.six4 (r872 m) (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_first h43) (Seeds.swap_first h80) (Seeds.swap_last h16) h158 (Seeds.swap_first h32))
    (fun h81 => Seeds.five21 (r1752 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h81) h100 (Seeds.swap_last h28))
    (fun h82 => ctx.cL1510 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h43) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t12038 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h100 : W100 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.six66 (r3992 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h158) (Seeds.swap_last h28))
    (fun h81 => Seeds.five21 (r1752 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h81) h100 (Seeds.swap_last h28))
    (fun h82 => ctx.cL835 m h0 h7 h16 h33 h43 h82 h129)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t12039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h100 : W100 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL263 (r26 m) (Seeds.swap_last h0) h31 h28 h43 (Seeds.swap_first h129))
    (fun h32 => t12037 ctx m h0 h7 h16 h28 h32 h43 h100 h129 h158)
    (fun h33 => t12038 ctx m h0 h7 h16 h28 h33 h43 h100 h129 h158)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t12040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t12036 ctx m h0 h7 h16 h28 h43 h96 h129 h158)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL1339 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h99) h16 (Seeds.swap_first h129))
    (fun h100 => t12039 ctx m h0 h7 h16 h28 h43 h100 h129 h158)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem L1244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h129 : W129 m) (h158 : W158 m) : False :=
  t12040 ctx m h0 h7 h16 h28 h43 h129 h158

theorem t12041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => ctx.cL784 m h0 h7 h16 h28 h44 h61 h120)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1068 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_first h0) (Seeds.swap_first h61) (Seeds.swap_last h47))

theorem L1273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h120 : W120 m) (h142 : W142 m) : False :=
  t12041 ctx m h0 h7 h16 h28 h61 h120 h142

theorem t12042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL1274 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h127) (Seeds.swap_last h0) h97 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h45))
    (fun h98 => ctx.cL1465 m h0 h7 h16 h31 h69 h98)
    (fun h99 => ctx.cL6 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45 h7)
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL143 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_last h16) h69 h27 h101)

theorem t12043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL49 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h7 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h27 => t12042 ctx m h0 h7 h16 h27 h31 h45 h69 h127)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => ctx.cL327 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h127) (Seeds.swap_last h0) h29 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h45))

theorem L1311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  t12043 ctx m h0 h7 h16 h31 h45 h69 h127

theorem t12044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL49 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h7 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h27 => ctx.cL1455 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h127 h65)
    (fun h28 => ctx.cL327 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h127) h31 h28 (Seeds.swap_last h69) (Seeds.swap_last h65))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h127 : W127 m) : False :=
  t12044 ctx m h0 h7 h16 h31 h65 h69 h127

theorem t12045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h127 : W127 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.cL437 (r272 m) h61 h66 (Seeds.swap_last h0) h100 (Seeds.swap_last h31) h42 (Seeds.swap_first h127))
    (fun h43 => Seeds.six26 (r966 m) (Seeds.swap_first h31) h127 (Seeds.swap_last (Seeds.swap_first h0)) h43 (Seeds.swap_first h81) h66)
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL824 (r252 m) h31 (Seeds.swap_last h0) h66 (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h182))

theorem t12046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h127 : W127 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => ctx.cL12 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h99))
    (fun h100 => t12045 ctx m h0 h7 h16 h31 h61 h66 h81 h100 h127 h182)
    (fun h101 => ctx.cL617 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 (Seeds.swap_last h16) (Seeds.swap_last h182) h101)

theorem t12047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h127 : W127 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12046 ctx m h0 h7 h16 h31 h61 h66 h81 h127 h182)
    (fun h62 => ctx.cL1351 (r252 m) h31 (Seeds.swap_last h0) h66 (Seeds.swap_last h62) (Seeds.swap_first h182))
    (fun h63 => ctx.cL1248 (r1478 m) (Seeds.swap_first h66) h63 h81 h182)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL643 (r156 m) h66 h0 h65 (Seeds.swap_first h16) (Seeds.swap_first h127) h182)

theorem t12048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six69 (r3050 m) (Seeds.swap_last h7) h66 (Seeds.swap_last h100) (Seeds.swap_first h31) (Seeds.swap_first h81) h16 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h62 => ctx.cL1351 (r252 m) h31 (Seeds.swap_last h0) h66 (Seeds.swap_last h62) (Seeds.swap_first h182))
    (fun h63 => ctx.cL1248 (r1478 m) (Seeds.swap_first h66) h63 h81 h182)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL835 (r3902 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h65))

theorem t12049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL968 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h131)) h26)
    (fun h27 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => t12048 ctx m h0 h7 h16 h28 h31 h66 h81 h100 h131 h182)
    (fun h29 => ctx.cL1058 (r312 m) (Seeds.swap_last h31) h66 h29 (Seeds.swap_first h16) (Seeds.swap_first h182))

theorem t12050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h131 : W131 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => ctx.cL12 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h99))
    (fun h100 => t12049 ctx m h0 h7 h16 h31 h66 h81 h100 h131 h182)
    (fun h101 => ctx.cL448 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_last h139) (Seeds.swap_last h31) (Seeds.swap_first h101))

theorem t12051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1131 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h66)) h0 (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h139 => t12050 ctx m h0 h7 h16 h31 h66 h81 h131 h139 h182)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => ctx.cL1579 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) h0 (Seeds.swap_last (Seeds.swap_first h131)))

theorem t12052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t12047 ctx m h0 h7 h16 h31 h66 h81 h127 h182)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t12051 ctx m h0 h7 h16 h31 h66 h81 h131 h182)

theorem L1539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h182 : W182 m) : False :=
  t12052 ctx m h0 h7 h16 h31 h66 h81 h182

theorem t12053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h69 : W69 m) (h127 : W127 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL834 (r170 m) (Seeds.swap_last h7) h79 h69 h31 h141 h127)
    (fun h80 => ctx.cL643 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h127) h141 h31 (Seeds.swap_last h69) (Seeds.swap_first h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => ctx.cL329 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem L1356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h69 : W69 m) (h127 : W127 m) (h141 : W141 m) : False :=
  t12053 ctx m h0 h7 h16 h31 h69 h127 h141

theorem t12054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h66 : W66 m) (h79 : W79 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => ctx.cL2 (r488 m) h32 (Seeds.swap_last h42) (Seeds.swap_last h96) h7 (Seeds.swap_last h157))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL693 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h99) (Seeds.swap_last h79) (Seeds.swap_last h157) (Seeds.swap_last h141))
    (fun h100 => L1275 ctx (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h66) (Seeds.swap_first h16) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0))
    (fun h101 => ctx.cL1274 (r156 m) h66 h0 (Seeds.swap_first h16) (Seeds.swap_first h101) (Seeds.swap_first h127) h157)

theorem t12055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h66 : W66 m) (h79 : W79 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL186 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last h127) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t12054 ctx m h0 h7 h16 h32 h42 h66 h79 h127 h141 h157)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL1274 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h32) (Seeds.swap_first h143) (Seeds.swap_first h66) h79)

theorem t12056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h66 : W66 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t12055 ctx m h0 h7 h16 h32 h42 h66 h79 h127 h157)
    (fun h80 => ctx.cL1413 (r86 m) (Seeds.swap_last h42) h32 h16 (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h157))
    (fun h81 => ctx.cL1460 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h82 => ctx.cL957 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h82 h0 (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h83 => ctx.cL342 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h83) h7)

theorem t12057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1245 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_last h157))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1193 (r3386 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => L1275 ctx (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h66) (Seeds.swap_first h16) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0))
    (fun h101 => ctx.cL1274 (r156 m) h66 h0 (Seeds.swap_first h16) (Seeds.swap_first h101) (Seeds.swap_first h127) h157)

theorem t12058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h66 : W66 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t12056 ctx m h0 h7 h16 h32 h42 h66 h127 h157)
    (fun h43 => ctx.cL327 (r156 m) h66 h0 (Seeds.swap_first h16) (Seeds.swap_last h43) (Seeds.swap_first h127) h157)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t12057 ctx m h0 h7 h16 h32 h47 h66 h127 h157)

theorem L1494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h66 : W66 m) (h127 : W127 m) (h157 : W157 m) : False :=
  t12058 ctx m h0 h7 h16 h32 h66 h127 h157

theorem t12059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1248 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL1018 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h99) (Seeds.swap_first h7))
    (fun h130 => ctx.cL1530 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h45 (Seeds.swap_first h63))
    (fun h131 => ctx.cL235 m h0 h7 h16 h33 h45 h131)

theorem t12060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h121 : W121 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45) (Seeds.swap_last h7))
    (fun h97 => ctx.cL3 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h33))
    (fun h98 => ctx.cL342 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h45 h98)
    (fun h99 => t12059 ctx m h0 h7 h16 h33 h45 h63 h99 h121)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem L1333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h121 : W121 m) : False :=
  t12060 ctx m h0 h7 h16 h33 h45 h63 h121

theorem t12061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h62 : W62 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => ctx.cL828 m h0 h7 h16 h33 h67 h122 h131)
    (fun h123 => ctx.cL1425 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h62))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L1459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h62 : W62 m) (h67 : W67 m) (h131 : W131 m) : False :=
  t12061 ctx m h0 h7 h16 h33 h62 h67 h131

theorem t12062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h27 => Seeds.five2 (r14 m) h7 (Seeds.swap_last h42) h27 h63)
    (fun h28 => ctx.cL1002 m h0 h7 h16 h28 h35 h42 h63)
    (fun h29 => ctx.cL152 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) h66 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h42)))

theorem t12063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL1201 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) h129 (Seeds.swap_first h0) h63)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six1 (r300 m) (Seeds.swap_last (Seeds.swap_first h141)) h120 (Seeds.swap_last h26) h66 h42 (Seeds.swap_last h7))
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.unit107 (r3577 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_first h26) h143 (Seeds.swap_last (Seeds.swap_first h63)))

theorem t12064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL1201 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) h129 (Seeds.swap_first h0) h63)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.unit60 (r2113 m) (Seeds.swap_last h143) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t12065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => t12063 ctx m h0 h7 h16 h26 h35 h42 h63 h66 h120 h129)
    (fun h27 => Seeds.five2 (r14 m) h7 (Seeds.swap_last h42) h27 h63)
    (fun h28 => ctx.cL1002 m h0 h7 h16 h28 h35 h42 h63)
    (fun h29 => t12064 ctx m h0 h7 h16 h29 h35 h42 h63 h129)

theorem t12066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t12062 ctx m h0 h7 h16 h35 h42 h63 h66 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t12065 ctx m h0 h7 h16 h35 h42 h63 h66 h120 h129)
    (fun h130 => Seeds.six4 (r1860 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) h42 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66) h0)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t12067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => ctx.cL141 (r24 m) (Seeds.swap_last h0) h26 h35 h16 (Seeds.swap_first h63) h70)
    (fun h27 => Seeds.five2 (r14 m) h7 (Seeds.swap_last h42) h27 h63)
    (fun h28 => ctx.cL1002 m h0 h7 h16 h28 h35 h42 h63)
    (fun h29 => ctx.cL1373 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h35))

theorem t12068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => t12066 ctx m h0 h7 h16 h35 h42 h63 h66 h120)
    (fun h67 => ctx.cL1018 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0) (Seeds.swap_last h120) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t12067 ctx m h0 h7 h16 h35 h42 h63 h70 h120)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L1340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) : False :=
  t12068 ctx m h0 h7 h16 h35 h42 h63 h120

theorem t12069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1423 (r1160 m) (Seeds.swap_last h139) h156 (Seeds.swap_first h43) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL217 (r1262 m) h158 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h159 => ctx.cL14 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL809 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h43) (Seeds.swap_last h127) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h66)))

theorem t12070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t12069 ctx m h0 h16 h35 h43 h66 h127 h139)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL1548 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h129) h7 h43)
    (fun h130 => ctx.cL1451 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h66)) h27)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t12071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => ctx.cL525 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 h66 (Seeds.swap_last h43) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => L1514 ctx (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h139)) h16 (Seeds.swap_last h0))
    (fun h99 => ctx.cL591 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h99) (Seeds.swap_last h0) (Seeds.swap_last h66))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL855 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_first h16))

theorem t12072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL1058 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) (Seeds.swap_last h66) h25)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t12070 ctx m h0 h7 h16 h27 h35 h43 h66 h139)
    (fun h28 => t12071 ctx m h0 h7 h16 h28 h35 h43 h66 h139)
    (fun h29 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem L1376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h139 : W139 m) : False :=
  t12072 ctx m h0 h7 h16 h35 h43 h66 h139

theorem t12073 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL30 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => ctx.cL16 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h99 h81 (Seeds.swap_first h16))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL1479 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h182) h7)

theorem t12074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t12073 ctx m h7 h16 h35 h67 h81 h129 h182)
    (fun h183 => ctx.cL16 (r3194 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h183) h67 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h184 => ctx.cL1476 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h7))
    (fun h185 => ctx.cL1481 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h0) h7)

theorem L1534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) : False :=
  t12074 ctx m h0 h7 h16 h35 h67 h81 h129

theorem t12075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h67 : W67 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit6 (r416 m) h97 h67 (Seeds.swap_first h183))
    (fun h98 => ctx.cL1434 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 h98 (Seeds.swap_last h0) (Seeds.swap_last h183) (Seeds.swap_first h16))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL1492 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h183) h7)

theorem L1477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h67 : W67 m) (h129 : W129 m) (h183 : W183 m) : False :=
  t12075 ctx m h0 h7 h16 h35 h67 h129 h183

theorem t12076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1428 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h69) h65 (Seeds.swap_last h79) (Seeds.swap_first h16))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => L1534 ctx (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h126) (Seeds.swap_first h16) (Seeds.swap_last h79) (Seeds.swap_last h0))
    (fun h99 => ctx.cL16 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h99) h69 (Seeds.swap_first h16))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL1155 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h45) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t12077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h69 : W69 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1419 (r170 m) (Seeds.swap_last h7) h79 h61 h16 h69 (Seeds.swap_first h35))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL1548 m h0 h7 h16 h45 h64 h69)
    (fun h65 => t12076 ctx m h0 h16 h35 h45 h65 h69 h79 h126)

theorem t12078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h69 : W69 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL866 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h16) h69 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL1083 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h35) (Seeds.swap_last h79) (Seeds.swap_last h69))
    (fun h45 => t12077 ctx m h0 h7 h16 h35 h45 h69 h79 h126)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1124 m h0 h7 h16 h35 h47 h126)

theorem L1561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h69 : W69 m) (h79 : W79 m) (h126 : W126 m) : False :=
  t12078 ctx m h0 h7 h16 h35 h69 h79 h126

theorem t12079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h125 : W125 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h27 => ctx.cL1407 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 (Seeds.swap_first h42) h126 h139)
    (fun h28 => ctx.cL1238 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) h125 (Seeds.swap_last h28) (Seeds.swap_last h70))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t12080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h70 : W70 m) (h125 : W125 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t12079 ctx m h0 h7 h16 h42 h61 h70 h125 h126 h139)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL1429 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h64 => ctx.cL96 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h70 (Seeds.swap_first h139) (Seeds.swap_first h126))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t12081 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h70 : W70 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t12080 ctx m h0 h7 h16 h42 h70 h125 h126 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL1342 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) h141 (Seeds.swap_first h0) h125 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => ctx.cL1424 m h0 h7 h125 h126 h143)

theorem L1308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h70 : W70 m) (h125 : W125 m) (h126 : W126 m) : False :=
  t12081 ctx m h0 h7 h16 h42 h70 h125 h126

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1368 ctx, L1300 ctx, L1584 ctx, L1514 ctx, L1395 ctx, L1580 ctx, L1244 ctx, L1273 ctx, L1311 ctx, L1275 ctx, L1539 ctx, L1356 ctx, L1494 ctx, L1333 ctx, L1459 ctx, L1340 ctx, L1376 ctx, L1534 ctx, L1477 ctx, L1561 ctx, L1308 ctx⟩

end SevenDirections.Checked.B156
