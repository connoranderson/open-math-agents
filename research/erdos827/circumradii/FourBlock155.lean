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

/-! Conditional deductions for the seven-point chord proof, block 156. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B155

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL54 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W81 m → W130 m → W140 m → False
  cL106 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W130 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL616 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W127 m → False
  cL485 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W160 m → False
  cL349 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W127 m → W143 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL670 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W64 m → W82 m → False
  cL611 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W71 m → W126 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL615 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W126 m → W141 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL583 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W44 m → W63 m → W83 m → False
  cL640 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W120 m → W128 m → W143 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL821 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W142 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL862 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W70 m → W139 m → False
  cL765 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W127 m → W159 m → False
  cL768 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W70 m → W124 m → False
  cL802 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W124 m → W129 m → False
  cL848 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W67 m → W129 m → W138 m → False
  cL784 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W61 m → W120 m → False
  cL807 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W67 m → W130 m → False
  cL783 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W61 m → W82 m → W120 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1188 : ∀ m : Model G, W0 m → W8 m → W34 m → W98 m → W141 m → False
  cL1100 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W65 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1127 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → False
  cL1146 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W125 m → False
  cL1238 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W98 m → W120 m → False
  cL1067 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W98 m → W159 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1207 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W120 m → W158 m → False
  cL1129 : ∀ m : Model G, W0 m → W7 m → W121 m → W138 m → W160 m → W182 m → False
  cL1214 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W67 m → W79 m → False
  cL1201 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W184 m → False
  cL1167 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W79 m → W141 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1335 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1245 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → False
  cL1495 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W143 m → False
  cL1528 : ∀ m : Model G, W0 m → W7 m → W28 m → W96 m → W125 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1571 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → False
  cL1595 : ∀ m : Model G, W0 m → W7 m → W47 m → W124 m → W131 m → False
  cL1521 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W71 m → False
  cL1318 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W66 m → False
  cL1434 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W68 m → W124 m → False
  cL1496 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W46 m → W66 m → False
  cL1413 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W66 m → W121 m → False
  cL1261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W96 m → False
  cL1453 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W65 m → W139 m → False
  cL1548 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W64 m → W69 m → False
  cL1288 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W131 m → W138 m → False
  cL1560 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W98 m → W126 m → False
  cL1358 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W99 m → False
  cL1375 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W66 m → False
  cL1260 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W67 m → W120 m → False
  cL1246 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W83 m → W129 m → False
  cL1264 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W83 m → W160 m → False
  cL1466 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W121 m → W181 m → False
  cL1447 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W143 m → W159 m → False
  cL1444 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W157 m → W181 m → False
  cL1457 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W120 m → W181 m → False
  cL1576 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W184 m → False
  cL1470 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W71 m → W124 m → False
  cL1396 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W66 m → W129 m → False
  cL1345 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W83 m → W131 m → False
  cL1443 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W69 m → W124 m → False
  cL1252 : ∀ m : Model G, W0 m → W7 m → W29 m → W70 m → W97 m → W120 m → False
  cL1500 : ∀ m : Model G, W0 m → W7 m → W34 m → W71 m → W124 m → W159 m → False
  cL1290 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W80 m → W124 m → False
  cL1274 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W124 m → W185 m → False
  cL1317 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W42 m → W66 m → False
  cL1433 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W83 m → False
  ct11946 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W66 m → W83 m → W120 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1442 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W83 m → W120 m → False
  cL1519 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W81 m → W138 m → False
  cL1372 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W45 m → W71 m → W126 m → False
  cL1542 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W122 m → W126 m → False
  cL1269 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W96 m → W126 m → False
  cL1268 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W101 m → W126 m → False
  cL1472 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W69 m → W130 m → False
  cL1476 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W66 m → W129 m → W158 m → False
  cL1437 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W67 m → W126 m → W141 m → False
  cL1265 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W126 m → W139 m → W158 m → False
  cL1578 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W66 m → W96 m → W140 m → False
  cL1341 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W127 m → W138 m → W161 m → False
  cL1250 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W67 m → W131 m → False
  cL1461 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W44 m → W120 m → W131 m → False
  cL1307 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W70 m → W120 m → False
  cL1480 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W83 m → W121 m → False
  cL1251 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W122 m → W131 m → False
  cL1404 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W64 m → W130 m → False
  cL1483 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W71 m → W98 m → W129 m → False
  cL1436 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W63 m → W121 m → False
  cL1253 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W65 m → W70 m → W121 m → False
  cL1342 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W79 m → False
  cL1346 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W101 m → False
  cL1350 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W120 m → W130 m → False
  ct12012 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W65 m → W66 m → W79 m → W142 m → False

theorem t11947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h83 : W83 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => ctx.ct11946 m h0 h7 h14 h33 h42 h66 h83 h120)
    (fun h67 => ctx.cL1433 m h0 h7 h14 h33 h42 h67 h83)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => ctx.cL1245 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h120 h70)
    (fun h71 => ctx.cL1188 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 h7 (Seeds.swap_last h120) (Seeds.swap_first h71))

theorem L1442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h83 : W83 m) (h120 : W120 m) : False :=
  t11947 ctx m h0 h7 h14 h33 h42 h83 h120

theorem t11948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL848 m h0 h7 h14 h33 h67 h129 h138)
    (fun h130 => ctx.cL1252 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h43 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t11949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r1832 m) (Seeds.swap_first h43) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h67 => t11948 ctx m h0 h7 h14 h33 h43 h67 h138)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => ctx.cL1528 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_last h138) h70)
    (fun h71 => ctx.cL973 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h138 h33 (Seeds.swap_first h71))

theorem L1519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h81 : W81 m) (h138 : W138 m) : False :=
  t11949 ctx m h0 h7 h14 h33 h43 h81 h138

theorem t11950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h45 : W45 m) (h71 : W71 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL783 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_first h140) (Seeds.swap_first h71) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL507 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h83) (Seeds.swap_first h71) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h126)) h0)

theorem t11951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h45 : W45 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t11950 ctx m h0 h7 h14 h34 h45 h71 h126 h140)
    (fun h141 => ctx.cL615 m h0 h7 h14 h34 h71 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L1372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h45 : W45 m) (h71 : W71 m) (h126 : W126 m) : False :=
  t11951 ctx m h0 h7 h14 h34 h45 h71 h126

theorem t11952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL765 (r24 m) (Seeds.swap_last h0) h25 h34 (Seeds.swap_first h69) h126 h141)
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL670 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_last h122) h126 h7 h14)
    (fun h28 => ctx.cL639 m h0 h7 h14 h28 h34 h69)
    (fun h29 => ctx.cL1137 m h0 h7 h14 h29 h34 h69)

theorem t11953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1375 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h34))
    (fun h141 => t11952 ctx m h0 h7 h14 h34 h69 h122 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L1542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h122 : W122 m) (h126 : W126 m) : False :=
  t11953 ctx m h0 h7 h14 h34 h69 h122 h126

theorem t11954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h96 : W96 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL862 (r992 m) h121 h126 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_last h71))
    (fun h122 => ctx.cL331 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h14) (Seeds.swap_last h7))
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => ctx.cL671 m h0 h7 h14 h34 h124 h126)
    (fun h125 => ctx.cL881 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) h7 h125)

theorem L1269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h96 : W96 m) (h126 : W126 m) : False :=
  t11954 ctx m h0 h7 h14 h34 h71 h96 h126

theorem t11955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h101 : W101 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL342 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h101) h25)
    (fun h26 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h27 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))
    (fun h28 => ctx.cL611 m h0 h7 h14 h28 h34 h71 h126)
    (fun h29 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem L1268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h101 : W101 m) (h126 : W126 m) : False :=
  t11955 ctx m h0 h7 h14 h34 h71 h101 h126

theorem t11956 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h69 : W69 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL507 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h35) (Seeds.swap_first h47) (Seeds.swap_last h69) (Seeds.swap_last h138) h7)
    (fun h139 => ctx.cL1207 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) h139 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h140 => ctx.cL1248 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_first h140))
    (fun h141 => Seeds.six25 (r198 m) h82 (Seeds.swap_last h141) h7 (Seeds.swap_first h47) (Seeds.swap_last h14) (Seeds.swap_last h130))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t11957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL804 m h0 h7 h14 h29 h35 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1521 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h69 h47)
    (fun h82 => t11956 ctx m h7 h14 h35 h47 h69 h82 h130)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t11958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2168 m) (Seeds.swap_first h25) h35 h47)
    (fun h26 => ctx.cL14 (r24 m) (Seeds.swap_last h0) h26 h35 h47)
    (fun h27 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)
    (fun h28 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))
    (fun h29 => t11957 ctx m h0 h7 h14 h29 h35 h47 h69 h130)

theorem L1472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h69 : W69 m) (h130 : W130 m) : False :=
  t11958 ctx m h0 h7 h14 h35 h47 h69 h130

theorem t11959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1576 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h43) (Seeds.swap_first h14) h7)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL1595 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) h99 (Seeds.swap_last h129) (Seeds.swap_last h139))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL900 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t11960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h66 : W66 m) (h82 : W82 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1444 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h35) (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => ctx.cL1447 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h35) h139 (Seeds.swap_first h121))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => ctx.cL1457 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_last h129) h7 h124)
    (fun h125 => Seeds.unit60 (r2088 m) (Seeds.swap_last h125) h35 h47)

theorem t11961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h66 : W66 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five36 (r1040 m) h158 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h66) (Seeds.swap_last h81))
    (fun h82 => t11960 ctx m h0 h7 h14 h35 h47 h66 h82 h129 h139 h158)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t11962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h66 : W66 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1288 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) h7 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h43 => t11959 ctx m h0 h7 h14 h35 h43 h66 h129 h139 h158)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t11961 ctx m h0 h7 h14 h35 h47 h66 h129 h139 h158)

theorem t11963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h35 : W35 m) (h66 : W66 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1444 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h35) (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => ctx.cL329 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) h158 h141)
    (fun h122 => ctx.cL329 (r3032 m) (Seeds.swap_first h122) (Seeds.swap_first h141) (Seeds.swap_last h158) h129)
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t11964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h66 : W66 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1222 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h35) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t11962 ctx m h0 h7 h14 h35 h66 h129 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t11963 ctx m h0 h14 h35 h66 h129 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L1476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h66 : W66 m) (h129 : W129 m) (h158 : W158 m) : False :=
  t11964 ctx m h0 h7 h14 h35 h66 h129 h158

theorem t11965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h67 : W67 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL309 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h67 (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL478 (r126 m) h7 h0 (Seeds.swap_last h14) h82 h67 h35 (Seeds.swap_first h126))
    (fun h83 => ctx.cL481 (r126 m) h7 h0 (Seeds.swap_last h14) h83 h67 h35 (Seeds.swap_first h126))

theorem L1437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h67 : W67 m) (h126 : W126 m) (h141 : W141 m) : False :=
  t11965 ctx m h0 h7 h14 h35 h67 h126 h141

theorem t11966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h70 : W70 m) (h126 : W126 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL585 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h158) (Seeds.swap_first h14) (Seeds.swap_last h139))
    (fun h97 => ctx.cL1453 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h126) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL1246 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last h126) (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL547 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_first h35) (Seeds.swap_first h101) (Seeds.swap_last h139))

theorem t11967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h126 : W126 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL1264 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last h126) (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL1067 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last h126) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => t11966 ctx m h0 h7 h14 h35 h70 h126 h139 h158)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L1265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h126 : W126 m) (h139 : W139 m) (h158 : W158 m) : False :=
  t11967 ctx m h0 h7 h14 h35 h126 h139 h158

theorem t11968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL640 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h81) (Seeds.swap_last h140) (Seeds.swap_last h156) h129)
    (fun h82 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h83 => ctx.cL784 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h83) (Seeds.swap_last h96) h7 (Seeds.swap_first h140))

theorem t11969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1248 (r26 m) (Seeds.swap_last h0) h31 h14 h66)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h34 => ctx.cL1318 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h14) (Seeds.swap_last h156) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t11968 ctx m h0 h7 h14 h35 h42 h66 h96 h129 h140 h156)

theorem t11970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => t11969 ctx m h0 h7 h14 h42 h66 h96 h129 h140 h156)
    (fun h157 => ctx.cL20 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h158 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h159 => ctx.cL20 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_first h42))
    (fun h160 => ctx.cL11 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) h66 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h161 => ctx.cL342 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h96) (Seeds.swap_first h161))

theorem t11971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t11970 ctx m h0 h7 h14 h42 h66 h96 h129 h140)
    (fun h130 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1578 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h140 : W140 m) : False :=
  t11971 ctx m h0 h7 h14 h42 h66 h96 h140

theorem t11972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL583 (r902 m) h138 h122 h127 (Seeds.swap_first h14) (Seeds.swap_first h0) h161 (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL1261 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 h138 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => ctx.cL1330 (r902 m) h138 h122 h127 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t11973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL141 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_first h161) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t11972 ctx m h0 h14 h45 h62 h122 h127 h138 h161)
    (fun h46 => ctx.cL1446 (r168 m) (Seeds.swap_last h7) h62 (Seeds.swap_last h14) h46 h127)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t11974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t11973 ctx m h0 h7 h14 h62 h122 h127 h138 h161)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L1341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  t11974 ctx m h0 h7 h14 h122 h127 h138 h161

theorem t11975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL807 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_last h26) (Seeds.swap_last h131) (Seeds.swap_first h15))
    (fun h64 => ctx.cL498 m h0 h7 h26 h32 h64 h131)
    (fun h65 => ctx.cL251 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) h65 (Seeds.swap_last h26) (Seeds.swap_last h131))

theorem L1250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h131 : W131 m) : False :=
  t11975 ctx m h0 h7 h15 h26 h32 h67 h131

theorem t11976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1318 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h142 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => ctx.cL14 (r494 m) h44 (Seeds.swap_last h31) h15 (Seeds.swap_first h69))
    (fun h70 => ctx.cL1528 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h44) h0)
    (fun h71 => ctx.cL547 m h0 h7 h26 h44 h71)

theorem t11977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL625 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h44) (Seeds.swap_last h157) (Seeds.swap_last h33) (Seeds.swap_first h26))
    (fun h158 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h159 => ctx.cL1351 m h0 h7 h26 h44 h159)
    (fun h160 => ctx.cL20 (r368 m) h26 (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t11978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t11976 ctx m h0 h7 h15 h26 h31 h44 h120 h131 h142)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t11977 ctx m h0 h7 h15 h26 h33 h44 h120 h142)
    (fun h34 => ctx.cL251 m h0 h7 h26 h34 h44 h120)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t11979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL329 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h44)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => t11978 ctx m h0 h7 h15 h26 h44 h120 h131 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) (h131 : W131 m) : False :=
  t11979 ctx m h0 h7 h15 h26 h44 h120 h131

theorem t11980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1413 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h120 (Seeds.swap_last (Seeds.swap_first h42)) h70)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL1396 (r722 m) (Seeds.swap_first h0) h15 h32 h45 h120 h63)
    (fun h46 => ctx.cL1127 m h0 h7 h15 h26 h46 h63)
    (fun h47 => ctx.cL802 (r722 m) (Seeds.swap_first h0) h15 h26 (Seeds.swap_last (Seeds.swap_first h47)) h70 h63)

theorem t11981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1100 (r26 m) (Seeds.swap_last h0) h31 h26 h15 h7 h70)
    (fun h32 => t11980 ctx m h0 h7 h15 h26 h32 h63 h70 h120)
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL349 (r1718 m) h129 (Seeds.swap_first h120) (Seeds.swap_last h70) (Seeds.swap_first h7) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h26)))

theorem t11982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h96 : W96 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1413 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h120 (Seeds.swap_last (Seeds.swap_first h42)) h70)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL1528 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h44) h0)
    (fun h45 => ctx.cL408 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => ctx.cL1127 m h0 h7 h15 h26 h46 h63)
    (fun h47 => ctx.cL802 (r722 m) (Seeds.swap_first h0) h15 h26 (Seeds.swap_last (Seeds.swap_first h47)) h70 h63)

theorem t11983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL616 m h0 h7 h26 h63 h70 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t11981 ctx m h0 h7 h15 h26 h63 h70 h120 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t11982 ctx m h0 h7 h15 h26 h63 h70 h96 h120 h131)

theorem t11984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h99 : W99 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1100 (r26 m) (Seeds.swap_last h0) h31 h26 h15 h7 h70)
    (fun h32 => ctx.cL294 (r126 m) h7 h0 h63 h70 h32 (Seeds.swap_first h99))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL270 (r722 m) (Seeds.swap_first h0) h15 h7 (Seeds.swap_last h35) h70 h99)

theorem t11985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => t11983 ctx m h0 h7 h15 h26 h63 h70 h96 h120)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1122 (r126 m) h7 h0 h70 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h99 => t11984 ctx m h0 h7 h15 h26 h63 h70 h99)
    (fun h100 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r1688 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem L1307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) : False :=
  t11985 ctx m h0 h7 h15 h26 h63 h70 h120

theorem t11986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL1222 m h0 h7 h26 h63 h121 h139)
    (fun h140 => ctx.cL236 (r1236 m) h140 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) h121 (Seeds.swap_first h26) (Seeds.swap_last h63))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t11987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) : False :=
  branch7 m
    (fun h42 => t11986 ctx m h0 h7 h15 h26 h42 h63 h83 h121)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL1434 (r126 m) h7 h0 (Seeds.swap_first h15) h63 h44 h121)
    (fun h45 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h46 => ctx.cL1127 m h0 h7 h15 h26 h46 h63)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L1480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) : False :=
  t11987 ctx m h0 h7 h15 h26 h63 h83 h121

theorem t11988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h32 : W32 m) (h62 : W62 m) (h122 : W122 m) (h131 : W131 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => ctx.cL1434 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h159) (Seeds.swap_last h27) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h62)) h131)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.five0 (r384 m) h0 h32 (Seeds.swap_first h122) h161)

theorem t11989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h62 : W62 m) (h122 : W122 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => t11988 ctx m h0 h27 h32 h62 h122 h131 h140)
    (fun h141 => ctx.cL1358 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h131 h15 (Seeds.swap_first h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r3032 m) (Seeds.swap_first h122) h143 h131)

theorem t11990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h122 : W122 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t11989 ctx m h0 h7 h15 h27 h32 h62 h122 h131)
    (fun h63 => Seeds.unit60 (r4242 m) (Seeds.swap_last h15) (Seeds.swap_last h27) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L1251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h122 : W122 m) (h131 : W131 m) : False :=
  t11990 ctx m h0 h7 h15 h27 h32 h122 h131

theorem t11991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => ctx.cK69 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => ctx.cL1198 (r852 m) h15 (Seeds.swap_first h0) h130 h125 (Seeds.swap_last (Seeds.swap_first h35)))

theorem L1404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h130 : W130 m) : False :=
  t11991 ctx m h0 h7 h15 h27 h35 h64 h130

theorem t11992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h71 : W71 m) (h98 : W98 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1083 (r3662 m) (Seeds.swap_first h98) (Seeds.swap_first h71) (Seeds.swap_first h34) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL56 (r852 m) h15 (Seeds.swap_first h0) h129 h27 h81 h98)
    (fun h82 => ctx.cL54 (r3662 m) (Seeds.swap_first h98) (Seeds.swap_first h71) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h27) (Seeds.swap_last h0))
    (fun h83 => ctx.cL1335 (r3662 m) (Seeds.swap_first h98) (Seeds.swap_first h71) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t11993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h71 : W71 m) (h98 : W98 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t11992 ctx m h0 h7 h15 h27 h34 h71 h98 h129)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L1483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h71 : W71 m) (h98 : W98 m) (h129 : W129 m) : False :=
  t11993 ctx m h0 h7 h15 h27 h71 h98 h129

theorem t11994 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h82 : W82 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.five7 (r2568 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h82) (Seeds.swap_first h139) h47)
    (fun h140 => Seeds.five0 (r2648 m) (Seeds.swap_first h63) (Seeds.swap_first h121) (Seeds.swap_first h82) (Seeds.swap_first h140))
    (fun h141 => ctx.cL1146 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h141 h129 h121 (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h142 => ctx.cL14 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t11995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1466 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h32 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h79))
    (fun h80 => ctx.cL1470 (r126 m) h7 h0 h63 h80 h47 h121)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t11994 ctx m h7 h15 h28 h47 h63 h82 h121 h129)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t11996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL821 (r126 m) h7 h0 h63 h47 h128)
    (fun h129 => t11995 ctx m h0 h7 h15 h28 h32 h47 h63 h121 h129)
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t11997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1443 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h7 (Seeds.swap_last h47) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h32 => t11996 ctx m h0 h7 h15 h28 h32 h47 h63 h121)
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L1436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h121 : W121 m) : False :=
  t11997 ctx m h0 h7 h15 h28 h47 h63 h121

theorem t11998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1496 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h70 h42)
    (fun h43 => ctx.cL1495 (r852 m) h15 (Seeds.swap_first h0) h129 h43 (Seeds.swap_last h65))
    (fun h44 => ctx.cL485 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h44 (Seeds.swap_last h65) (Seeds.swap_last h70))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL768 (r126 m) h7 h0 h80 h70 h46 h121)
    (fun h47 => ctx.cL1595 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last (Seeds.swap_first h47)) h70 h65)

theorem t11999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h70 : W70 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1548 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) (Seeds.swap_first h15) h70)
    (fun h80 => t11998 ctx m h0 h7 h15 h28 h65 h70 h80 h121 h129)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL16 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65) h0)

theorem t12000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h70 : W70 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t11999 ctx m h0 h7 h15 h28 h65 h70 h121 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL440 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h7) (Seeds.swap_last h70))

theorem L1253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h70 : W70 m) (h121 : W121 m) : False :=
  t12000 ctx m h0 h7 h15 h28 h65 h70 h121

theorem t12001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1345 (r126 m) h7 h0 h63 h45 h35 (Seeds.swap_last h143))
    (fun h64 => ctx.cL1317 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_first h45) (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h143))
    (fun h65 => ctx.cL106 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_first h45) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h16) (Seeds.swap_first h35))

theorem t12002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL138 m h0 h7 h16 h26 h79 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1560 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h45) (Seeds.swap_first h35) h0 (Seeds.swap_last h143))
    (fun h99 => Seeds.five2 (r3774 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t12001 ctx m h0 h7 h16 h26 h35 h45 h79 h101 h143)

theorem t12003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) : False :=
  branch23 m
    (fun h138 => ctx.cL333 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h138) (Seeds.swap_first h35) h0)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL1167 m h0 h7 h16 h26 h35 h79 h141)
    (fun h142 => ctx.cL234 m h0 h7 h16 h35 h45 h142)
    (fun h143 => t12002 ctx m h0 h7 h16 h26 h35 h45 h79 h143)

theorem L1342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) : False :=
  t12003 ctx m h0 h7 h16 h26 h35 h45 h79

theorem t12004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1274 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_first h63) h35 (Seeds.swap_last h120) h130)
    (fun h121 => ctx.cL1222 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL1571 (r1688 m) h63 (Seeds.swap_first h66) (Seeds.swap_last h125) (Seeds.swap_last h130) (Seeds.swap_last h101))

theorem t12005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.six66 (r1574 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_first h7) h26)
    (fun h121 => ctx.cL1222 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t12006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => t12005 ctx m h0 h7 h16 h26 h35 h65 h66 h130 h180)
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL1201 m h0 h7 h16 h26 h35 h66 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t12007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t12004 ctx m h0 h7 h16 h26 h35 h63 h66 h101 h130)
    (fun h64 => Seeds.five18 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h66) (Seeds.swap_first h101) h64)
    (fun h65 => t12006 ctx m h0 h7 h16 h26 h35 h65 h66 h101 h130)

theorem t12008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h66 : W66 m) (h101 : W101 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1290 (r156 m) h66 h0 (Seeds.swap_first h16) (Seeds.swap_first h101) (Seeds.swap_last h26) (Seeds.swap_first h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)
    (fun h130 => t12007 ctx m h0 h7 h16 h26 h35 h66 h101 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h66 : W66 m) (h101 : W101 m) : False :=
  t12008 ctx m h0 h7 h16 h26 h35 h66 h101

theorem t12009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => ctx.cL270 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1238 m h0 h7 h26 h35 h98 h120)
    (fun h99 => ctx.cL1500 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h120) h35 h16)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => L1346 ctx m h0 h7 h16 h26 h35 h66 h101)

theorem t12010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => t12009 ctx m h0 h7 h16 h26 h35 h65 h66 h120 h130)
    (fun h67 => ctx.cL1260 m h0 h7 h26 h35 h67 h120)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL244 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_first h120) (Seeds.swap_last h26))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t12011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1274 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_first h63) h35 (Seeds.swap_last h120) h130)
    (fun h64 => ctx.cL1129 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h0) h120 h26 h64)
    (fun h65 => t12010 ctx m h0 h7 h16 h26 h35 h65 h120 h130)

theorem L1350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h120 : W120 m) (h130 : W130 m) : False :=
  t12011 ctx m h0 h7 h16 h26 h35 h120 h130

theorem t12012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1214 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h16 h44 h7)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL853 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h142 h66 h65)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.five37 (r1560 m) (Seeds.swap_first h7) h142 (Seeds.swap_last h65) h79 (Seeds.swap_last h35))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1442 ctx, L1519 ctx, L1372 ctx, L1542 ctx, L1269 ctx, L1268 ctx, L1472 ctx, L1476 ctx, L1437 ctx, L1265 ctx, L1578 ctx, L1341 ctx, L1250 ctx, L1461 ctx, L1307 ctx, L1480 ctx, L1251 ctx, L1404 ctx, L1483 ctx, L1436 ctx, L1253 ctx, L1342 ctx, L1346 ctx, L1350 ctx, t12012 ctx⟩

end SevenDirections.Checked.B155
