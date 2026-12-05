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
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 161. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B160

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL628 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W63 m → False
  cL326 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W101 m → W120 m → False
  cL390 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W182 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL627 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W71 m → W124 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL603 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W61 m → W101 m → W138 m → False
  cL746 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL952 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W71 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL759 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W129 m → False
  cL995 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W44 m → W65 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL1193 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W180 m → False
  cL1205 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W121 m → False
  cL1068 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W141 m → False
  cL1127 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → False
  cL1093 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → W126 m → False
  cL1228 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W62 m → False
  cL1094 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W83 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1432 : ∀ m : Model G, W0 m → W11 m → W29 m → W182 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1448 : ∀ m : Model G, W0 m → W7 m → W26 m → W138 m → W156 m → False
  cL1445 : ∀ m : Model G, W0 m → W7 m → W26 m → W142 m → W159 m → False
  cL1254 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W68 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1377 : ∀ m : Model G, W0 m → W7 m → W34 m → W44 m → W122 m → False
  cL1435 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W124 m → False
  cL1487 : ∀ m : Model G, W0 m → W7 m → W47 m → W127 m → W159 m → False
  cL1491 : ∀ m : Model G, W0 m → W7 m → W126 m → W160 m → W181 m → False
  cL1482 : ∀ m : Model G, W0 m → W8 m → W46 m → W82 m → W128 m → False
  cL1490 : ∀ m : Model G, W0 m → W8 m → W138 m → W156 m → W185 m → False
  cL1486 : ∀ m : Model G, W0 m → W11 m → W29 m → W68 m → W181 m → False
  cL1279 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W71 m → False
  cL1332 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W100 m → False
  cL1488 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W82 m → W125 m → False
  cL1469 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W127 m → False
  cL1270 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W97 m → W126 m → False
  cL1438 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W160 m → False
  cL1454 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W66 m → False
  cL1455 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W66 m → W124 m → False
  cL1434 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W68 m → W124 m → False
  cL1323 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W181 m → False
  cL1347 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W70 m → False
  cL1479 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W181 m → False
  cL1338 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W183 m → False
  cL1464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W100 m → W129 m → False
  cL1331 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W129 m → W159 m → False
  cL1339 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W129 m → W185 m → False
  cL1439 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W98 m → False
  cL1440 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W101 m → False
  cL1465 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W98 m → False
  cL1328 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W141 m → False
  cL1453 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W65 m → W139 m → False
  cL1485 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W125 m → W157 m → False
  cL1458 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W67 m → W131 m → False
  cL1450 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W123 m → W185 m → False
  cL1322 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W122 m → W141 m → False
  cL1329 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W141 m → W156 m → False
  cL1451 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W63 m → W157 m → False
  cL1260 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W67 m → W120 m → False
  cL1327 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W67 m → W158 m → False
  cL1481 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W181 m → False
  cL1471 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W184 m → False
  cL1467 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W121 m → W181 m → False
  cL1466 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W121 m → W181 m → False
  cL1447 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W143 m → W159 m → False
  cL1444 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W157 m → W181 m → False
  cL1457 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W120 m → W181 m → False
  cL1463 : ∀ m : Model G, W0 m → W7 m → W27 m → W43 m → W65 m → W143 m → False
  cL1478 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W70 m → W127 m → False
  cL1470 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W71 m → W124 m → False
  cL1345 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W83 m → W131 m → False
  cL1473 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W160 m → W181 m → False
  cL1489 : ∀ m : Model G, W0 m → W7 m → W28 m → W97 m → W125 m → W184 m → False
  cL1443 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W69 m → W124 m → False
  cL1484 : ∀ m : Model G, W0 m → W7 m → W33 m → W71 m → W140 m → W183 m → False
  cL1460 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W185 m → False
  cL1290 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W80 m → W124 m → False
  cL1297 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W123 m → W185 m → False
  cL1316 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W42 m → W97 m → False
  cL1315 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W42 m → W98 m → False
  cL1456 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W67 m → W129 m → False
  cL1452 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W47 m → W69 m → W127 m → False
  cL1433 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W83 m → False
  cL1442 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W83 m → W120 m → False
  cL1269 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W96 m → W126 m → False
  cL1472 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W69 m → W130 m → False
  cL1476 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W66 m → W129 m → W158 m → False
  cL1437 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W67 m → W126 m → W141 m → False
  cL1341 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W127 m → W138 m → W161 m → False
  cL1461 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W44 m → W120 m → W131 m → False
  cL1307 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W70 m → W120 m → False
  cL1480 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W83 m → W121 m → False
  cL1483 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W71 m → W98 m → W129 m → False
  cL1436 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W63 m → W121 m → False
  cL1342 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W79 m → False
  cL1346 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W101 m → False
  cL1350 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W120 m → W130 m → False
  cL1333 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W63 m → W121 m → False
  cL1459 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W62 m → W67 m → W131 m → False
  cL1340 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W42 m → W63 m → W120 m → False
  cL1477 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W67 m → W129 m → W183 m → False
  cL1468 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W79 m → W127 m → W143 m → False
  cL1441 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W80 m → W123 m → W161 m → False
  cL1449 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W82 m → W127 m → W139 m → False
  cL1462 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W34 m → W63 m → W120 m → False
  cL1324 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W42 m → W83 m → W98 m → False
  ct12323 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W42 m → W63 m → W70 m → W120 m → W129 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct12386 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W120 m → W129 m → False
  ct12400 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W120 m → W130 m → False
  ct12406 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W66 m → W79 m → W101 m → W120 m → W131 m → W143 m → W205 m → False
  ct12407 : ∀ m : Model G, W63 m → W66 m → W79 m → W101 m → W120 m → W131 m → W143 m → W209 m → False
  ct12409 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W31 m → W42 m → W63 m → W66 m → W79 m → W101 m → W120 m → W131 m → W143 m → False

theorem t12324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1315 (r62 m) h42 h26 h7 h32 h16 (Seeds.swap_last h0) (Seeds.swap_last h66))
    (fun h67 => ctx.cL1316 (r62 m) h42 h26 h7 h32 h16 (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.ct12323 m h0 h7 h16 h26 h32 h42 h63 h70 h120 h129)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => t12324 ctx m h0 h7 h16 h26 h32 h42 h63 h120 h129)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => ctx.cL1322 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h120) h32 h16)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL0 (r2889 m) (Seeds.swap_first h26) h47 h32)

theorem t12326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h37 : W37 m) (h42 : W42 m) (h129 : W129 m) (h134 : W134 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL1377 (r29 m) (Seeds.swap_last h0) h37 h16 h55 (Seeds.swap_last h134))
    (fun h56 => ctx.cL1127 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h37 h16 h56 (Seeds.swap_first h129))
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL1205 (r63 m) h42 h26 h58 h37 (Seeds.swap_last h158))
    (fun h59 => ctx.cL952 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last h134) (Seeds.swap_last h59))

theorem t12327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h37 : W37 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL280 (r874 m) h120 h133 (Seeds.swap_first h7) (Seeds.swap_first h37))
    (fun h134 => t12326 ctx m h0 h16 h26 h33 h37 h42 h129 h134 h158)
    (fun h135 => ctx.cL1 (r1721 m) h129 h135)
    (fun h136 => ctx.cL377 (r367 m) h26 (Seeds.swap_last h7) (Seeds.swap_first h63) h37 (Seeds.swap_last h120) h136)
    (fun h137 => ctx.cL1307 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h37 h16 (Seeds.swap_first h129) h137 h67)

theorem t12328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h38 : W38 m) (h42 : W42 m) (h63 : W63 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1 (r609 m) h38 h50)
    (fun h51 => ctx.cL1434 (r369 m) h26 h42 (Seeds.swap_first h51) h101 h38 (Seeds.swap_last h158))
    (fun h52 => ctx.cL628 (r1 m) h0 h7 h26 h38 h52 h63)
    (fun h53 => ctx.cL0 (r2891 m) (Seeds.swap_first h26) h53 h38)

theorem t12329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h40 : W40 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL51 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h40 h16 h20 (Seeds.swap_first h129) h67)
    (fun h21 => ctx.cL49 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h40) (Seeds.swap_first h129) h21 (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL1290 (r1201 m) h16 (Seeds.swap_last h33) h129 (Seeds.swap_last h23) h40 (Seeds.swap_last h67))

theorem t12330 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h41 : W41 m) (h42 : W42 m) (h63 : W63 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1435 (r1035 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h41) h50 (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h51 => ctx.cL1436 (r63 m) h42 h26 h51 h33 h41 h101 (Seeds.swap_last h158))
    (fun h52 => ctx.cL627 (r367 m) h26 (Seeds.swap_last h7) h52 (Seeds.swap_first h63) h41 (Seeds.swap_last h120))
    (fun h53 => ctx.cL20 (r2891 m) (Seeds.swap_first h26) h53 h41)

theorem t12331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => t12327 ctx m h0 h7 h16 h26 h33 h37 h42 h63 h67 h120 h129 h158)
    (fun h38 => t12328 ctx m h0 h7 h26 h38 h42 h63 h101 h158)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => t12329 ctx m h0 h7 h16 h33 h40 h67 h129)
    (fun h41 => t12330 ctx m h7 h26 h33 h41 h42 h63 h101 h120 h158)

theorem t12332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL20 (r1731 m) (Seeds.swap_last h63) h182 h98)
    (fun h99 => ctx.cL0 (r1815 m) h81 (Seeds.swap_last h63) (Seeds.swap_first h99))
    (fun h100 => ctx.cL20 (r1815 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t12331 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h101 h120 h129 h158)

theorem t12333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL329 (r2409 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h182 h79)
    (fun h80 => ctx.cL1433 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_first h63))
    (fun h81 => t12332 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h81 h120 h129 h158 h182)
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => ctx.cL329 (r805 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))

theorem t12334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1324 (r62 m) h42 h26 h7 h33 h16 (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h66))
    (fun h67 => t12333 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h120 h129 h158 h182)
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1971 m) (Seeds.swap_last h70) h182)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h80 : W80 m) (h93 : W93 m) (h143 : W143 m) (h154 : W154 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL25 (r2016 m) (Seeds.swap_last h93) (Seeds.swap_last h154) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h20)) h0)
    (fun h21 => ctx.cL0 (r863 m) h21 (Seeds.swap_last h16) h93)
    (fun h22 => ctx.cL20 (r3859 m) (Seeds.swap_first h93) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h22)))
    (fun h23 => ctx.cL1437 (r3640 m) (Seeds.swap_first h80) (Seeds.swap_first h93) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h7) h23)

theorem t12336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h80 : W80 m) (h93 : W93 m) (h143 : W143 m) : False :=
  branch25 m
    (fun h150 => ctx.cL478 (r3862 m) (Seeds.swap_first h93) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h150) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h151 => ctx.cL1 (r1229 m) (Seeds.swap_last h16) h151)
    (fun h152 => ctx.cL481 (r3862 m) (Seeds.swap_first h93) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h152)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h153 => ctx.cL1 (r2017 m) (Seeds.swap_last h93) (Seeds.swap_last h153))
    (fun h154 => t12335 ctx m h0 h7 h16 h45 h80 h93 h143 h154)
    (fun h155 => ctx.cL309 (r3937 m) (Seeds.swap_last (Seeds.swap_first h93)) (Seeds.swap_last h155) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h45) (Seeds.swap_first h7))

theorem t12337 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h94 : W94 m) (h99 : W99 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1438 (r2231 m) (Seeds.swap_first h102) h99 (Seeds.swap_first h63) h66 (Seeds.swap_last h80) (Seeds.swap_first h94))
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL1439 (r201 m) (Seeds.swap_last h66) h80 h94 h63 h99 h104)
    (fun h105 => ctx.cL1 (r2537 m) h99 h105)
    (fun h106 => ctx.cL18 (r2411 m) (Seeds.swap_first h63) h106 h94)
    (fun h107 => ctx.cL1440 (r201 m) (Seeds.swap_last h66) h80 h94 h63 h99 h107)

theorem t12338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h95 : W95 m) (h129 : W129 m) (h150 : W150 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL1441 (r930 m) h150 (Seeds.swap_last h16) h129 (Seeds.swap_first h0) (Seeds.swap_last h33) (Seeds.swap_last h95) h73)
    (fun h74 => ctx.cL35 (r723 m) (Seeds.swap_first h0) h16 h74 h95)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL448 (r1480 m) (Seeds.swap_first h66) h76 h0 (Seeds.swap_last h95) (Seeds.swap_first h150))
    (fun h77 => ctx.cL36 (r723 m) (Seeds.swap_first h0) h16 h77 h95)

theorem t12339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h95 : W95 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch25 m
    (fun h150 => t12338 ctx m h0 h16 h33 h63 h66 h95 h129 h150)
    (fun h151 => ctx.cL1 (r1229 m) (Seeds.swap_last h16) h151)
    (fun h152 => ctx.cL0 (r1229 m) (Seeds.swap_last h16) (Seeds.swap_last h152) (Seeds.swap_last h95))
    (fun h153 => ctx.cL687 (r3883 m) (Seeds.swap_first h153) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h95) (Seeds.swap_first h80) (Seeds.swap_first h7))
    (fun h154 => ctx.cL625 (r4968 m) (Seeds.swap_last (Seeds.swap_first h95)) (Seeds.swap_last (Seeds.swap_first h154)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h129) h0)
    (fun h155 => ctx.cL1 (r4249 m) (Seeds.swap_last h95) (Seeds.swap_last h155))

theorem t12340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h99 : W99 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL68 (r3391 m) h143 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h92))
    (fun h93 => t12336 ctx m h0 h7 h16 h45 h80 h93 h143)
    (fun h94 => t12337 ctx m h26 h63 h66 h80 h94 h99)
    (fun h95 => t12339 ctx m h0 h7 h16 h33 h63 h66 h80 h95 h129 h143)

theorem t12341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h141 => ctx.cL1328 m h0 h7 h16 h33 h45 h141)
    (fun h142 => ctx.cL0 (r1617 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h158))
    (fun h143 => t12340 ctx m h0 h7 h16 h26 h33 h45 h63 h66 h80 h99 h129 h143)

theorem t12342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2245 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h97 => ctx.cL20 (r1981 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => t12341 ctx m h0 h7 h16 h26 h33 h45 h63 h66 h80 h99 h120 h129 h158)
    (fun h100 => ctx.cL20 (r3681 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h100) h63)
    (fun h101 => ctx.cL746 (r1689 m) h63 (Seeds.swap_first h66) h182 h80 (Seeds.swap_last h101))

theorem t12343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL1327 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h45 h120 h79)
    (fun h80 => t12342 ctx m h0 h7 h16 h26 h33 h45 h63 h66 h80 h120 h129 h158 h182)
    (fun h81 => ctx.cL1248 (r1479 m) (Seeds.swap_first h66) h63 h81 h182)
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => ctx.cL0 (r1203 m) h16 (Seeds.swap_last h45) (Seeds.swap_first h83))

theorem t12344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t12343 ctx m h0 h7 h16 h26 h33 h45 h63 h66 h120 h129 h158 h182)
    (fun h67 => ctx.cL1329 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h120) h16 (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1971 m) (Seeds.swap_last h70) h182)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t12334 ctx m h0 h7 h16 h26 h33 h42 h63 h120 h129 h158 h182)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL35 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h158) h44)
    (fun h45 => t12344 ctx m h0 h7 h16 h26 h33 h45 h63 h120 h129 h158 h182)
    (fun h46 => ctx.cL1 (r1275 m) (Seeds.swap_last h46) (Seeds.swap_last h158))
    (fun h47 => ctx.cL759 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h63))

theorem t12346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1023 m) h156 h120 (Seeds.swap_first h182))
    (fun h157 => ctx.cL20 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h158 => t12345 ctx m h0 h7 h16 h26 h33 h63 h120 h129 h158 h182)
    (fun h159 => ctx.cL1058 (r24 m) (Seeds.swap_last h0) h26 h16 (Seeds.swap_first h63) h159)
    (fun h160 => ctx.cL20 (r4041 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) h120)
    (fun h161 => ctx.cL20 (r4161 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h120))

theorem t12347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h20 : W20 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL49 (r127 m) h7 h0 (Seeds.swap_last h20) h63 h37 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL51 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h40 h16 h20 (Seeds.swap_first h129) h67)
    (fun h41 => ctx.cL1290 (r367 m) h26 (Seeds.swap_last h7) (Seeds.swap_first h63) h41 h20 (Seeds.swap_last h120))

theorem t12348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h74 : W74 m) (h79 : W79 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1330 (r397 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_last h50) (Seeds.swap_first h21))
    (fun h51 => ctx.cL1377 (r724 m) (Seeds.swap_first h0) h21 h26 h51 h74)
    (fun h52 => ctx.cL1127 (r1 m) h0 h7 h21 h26 h52 h63)
    (fun h53 => ctx.cL952 (r127 m) h7 h0 h63 h74 h53)

theorem t12349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch12 m
    (fun h72 => ctx.cL280 (r166 m) h72 h67 (Seeds.swap_first h21) (Seeds.swap_first h33))
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => t12348 ctx m h0 h7 h21 h26 h42 h63 h74 h79)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1307 (r1 m) h0 h7 h21 h26 h63 h76 h120)
    (fun h77 => ctx.cL377 (r1201 m) h16 (Seeds.swap_last h33) h129 h21 (Seeds.swap_last h67) h77)

theorem t12350 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h22 : W22 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1254 (r171 m) (Seeds.swap_last h7) h79 h16 h22 (Seeds.swap_last h50))
    (fun h51 => ctx.cL1093 (r784 m) (Seeds.swap_first h42) h51 h7 h16 h22 (Seeds.swap_last h79))
    (fun h52 => ctx.cL1 (r1323 m) h22 h52)
    (fun h53 => ctx.cL1094 (r397 m) h79 (Seeds.swap_last h7) h42 h53 (Seeds.swap_first h16) h22)

theorem t12351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h23 : W23 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL0 (r1451 m) (Seeds.swap_first h7) h23 h50)
    (fun h51 => ctx.cL1443 (r171 m) (Seeds.swap_last h7) h79 h16 h23 (Seeds.swap_first h51) (Seeds.swap_last h143))
    (fun h52 => ctx.cL1297 (r1729 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 h23 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h52))
    (fun h53 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t12352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t12347 ctx m h0 h7 h16 h20 h26 h33 h63 h67 h120 h129)
    (fun h21 => t12349 ctx m h0 h7 h16 h21 h26 h33 h42 h63 h67 h79 h120 h129)
    (fun h22 => t12350 ctx m h7 h16 h22 h26 h42 h79)
    (fun h23 => t12351 ctx m h0 h7 h16 h23 h26 h42 h63 h79 h120 h143)

theorem t12353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL20 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 h139)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL0 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r61 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => t12352 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h129 h143)

theorem t12354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => ctx.cL20 (r207 m) (Seeds.swap_last h78) h67 (Seeds.swap_first h183))
    (fun h79 => t12353 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h129 h183)
    (fun h80 => ctx.cL20 (r519 m) h80 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h81 => ctx.cL20 (r3195 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h183) h67)
    (fun h82 => ctx.cL1331 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_first h63) h82)
    (fun h83 => ctx.cL20 (r3411 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))

theorem t12355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1324 (r62 m) h42 h26 h7 h33 h16 (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h66))
    (fun h67 => t12354 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h120 h129 h183)
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1332 (r62 m) h42 h26 h7 h33 (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12356 (ctx : Inputs G) (m : Model G) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) (h175 : W175 m) (h183 : W183 m) (h208 : W208 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1733 m) (Seeds.swap_last h63) h186)
    (fun h187 => ctx.cL603 (r3191 m) (Seeds.swap_first h187) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h142) h208 (Seeds.swap_first h175) (Seeds.swap_last h129))
    (fun h188 => ctx.cL35 (r1143 m) h157 (Seeds.swap_last h120) h208 (Seeds.swap_last h188))
    (fun h189 => ctx.cL1 (r2585 m) h183 h189)
    (fun h190 => ctx.cL1446 (r1169 m) (Seeds.swap_last h157) h175 (Seeds.swap_last h120) (Seeds.swap_first h129) (Seeds.swap_last h190))
    (fun h191 => ctx.cL1 (r3569 m) (Seeds.swap_last h191) h208)

theorem t12357 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) (h175 : W175 m) (h183 : W183 m) : False :=
  branch34 m
    (fun h204 => ctx.cL1 (r2609 m) (Seeds.swap_last h183) h204)
    (fun h205 => ctx.cL1444 (r1593 m) (Seeds.swap_first h120) h129 h142 h183 h175 h205)
    (fun h206 => ctx.cL1445 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) h206 h175)
    (fun h207 => ctx.cL1222 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) (Seeds.swap_first h33) (Seeds.swap_first h157) h207)
    (fun h208 => t12356 ctx m h63 h120 h129 h142 h157 h175 h183 h208)
    (fun h209 => ctx.cL1447 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) (Seeds.swap_first h33) (Seeds.swap_last h209) h175)

theorem t12358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h37 : W37 m) (h44 : W44 m) (h63 : W63 m) (h96 : W96 m) (h120 : W120 m) (h157 : W157 m) (h170 : W170 m) (h177 : W177 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1448 (r69 m) h48 h26 h37 h157 h170)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1449 (r2183 m) (Seeds.swap_first h37) (Seeds.swap_first h33) (Seeds.swap_last h26) h170 h157 h50 h44)
    (fun h51 => ctx.cL1450 (r3406 m) h177 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h51)) (Seeds.swap_last h170) (Seeds.swap_first h37))
    (fun h52 => ctx.cL1451 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) h52 (Seeds.swap_first h33) h177)
    (fun h53 => ctx.cL1452 (r28 m) (Seeds.swap_last h0) h37 h26 h7 (Seeds.swap_first h53) (Seeds.swap_first h63) h120)

theorem t12359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h96 : W96 m) (h120 : W120 m) (h157 : W157 m) (h170 : W170 m) (h177 : W177 m) : False :=
  branch6 m
    (fun h36 => ctx.cL603 (r767 m) (Seeds.swap_first h36) h33 h26 h44 h170 (Seeds.swap_first h177) (Seeds.swap_last h96))
    (fun h37 => t12358 ctx m h0 h7 h26 h33 h37 h44 h63 h96 h120 h157 h170 h177)
    (fun h38 => ctx.cL35 (r3061 m) (Seeds.swap_first h157) (Seeds.swap_first h26) h170 h38)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL1 (r1373 m) (Seeds.swap_last h40) h170)
    (fun h41 => ctx.cL1446 (r3088 m) (Seeds.swap_last (Seeds.swap_first h157)) h177 (Seeds.swap_first h26) (Seeds.swap_first h96) (Seeds.swap_last h41))

theorem t12360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) (h177 : W177 m) (h183 : W183 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1 (r1037 m) (Seeds.swap_last h33) h168)
    (fun h169 => ctx.cL1222 (r1593 m) (Seeds.swap_first h120) h129 h142 h183 h157 h169)
    (fun h170 => t12359 ctx m h0 h7 h26 h33 h44 h63 h96 h120 h157 h170 h177)
    (fun h171 => ctx.cL1444 (r411 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) (Seeds.swap_first h33) h177 h171)
    (fun h172 => ctx.cL1445 (r1593 m) (Seeds.swap_first h120) h129 h142 h172 h177)
    (fun h173 => ctx.cL1447 (r1593 m) (Seeds.swap_first h120) h129 h142 h183 h173 h177)

theorem t12361 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h54 : W54 m) (h83 : W83 m) (h157 : W157 m) (h179 : W179 m) : False :=
  branch19 m
    (fun h114 => ctx.cL18 (r95 m) h54 h114 (Seeds.swap_last h157))
    (fun h115 => ctx.cL1 (r557 m) (Seeds.swap_last h44) h115)
    (fun h116 => ctx.cL0 (r557 m) (Seeds.swap_last h44) (Seeds.swap_last h116) (Seeds.swap_last h179))
    (fun h117 => ctx.cL1 (r3371 m) h83 h117)
    (fun h118 => ctx.cL1453 (r95 m) h54 h44 h33 h26 (Seeds.swap_first h118) (Seeds.swap_last h157))
    (fun h119 => ctx.cL1 (r4297 m) (Seeds.swap_last h119) (Seeds.swap_last h179))

theorem t12362 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h83 : W83 m) (h157 : W157 m) (h179 : W179 m) : False :=
  branch9 m
    (fun h54 => t12361 ctx m h26 h33 h44 h54 h83 h157 h179)
    (fun h55 => ctx.cL1 (r497 m) h44 h55)
    (fun h56 => ctx.cL0 (r497 m) h44 (Seeds.swap_last h56) h179)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL625 (r4963 m) (Seeds.swap_first h179) (Seeds.swap_last (Seeds.swap_first h58)) (Seeds.swap_first h44) (Seeds.swap_last h157) (Seeds.swap_last h33) (Seeds.swap_first h26))
    (fun h59 => ctx.cL1 (r4229 m) (Seeds.swap_last h59) h179)

theorem t12363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch29 m
    (fun h174 => ctx.cL1 (r1169 m) (Seeds.swap_last h157) h174)
    (fun h175 => t12357 ctx m h26 h33 h44 h63 h96 h120 h129 h142 h157 h175 h183)
    (fun h176 => ctx.cL1432 (r129 m) h7 h16 h83 h176)
    (fun h177 => t12360 ctx m h0 h7 h26 h33 h44 h63 h96 h120 h129 h142 h157 h177 h183)
    (fun h178 => ctx.cL1432 (r171 m) (Seeds.swap_last h7) h83 h16 h178)
    (fun h179 => t12362 ctx m h16 h26 h33 h44 h83 h157 h179)

theorem t12364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => t12363 ctx m h0 h7 h16 h26 h33 h44 h63 h83 h96 h120 h129 h142 h157 h183)
    (fun h158 => ctx.cL0 (r1617 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h158))
    (fun h159 => ctx.cL20 (r1959 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => ctx.cL20 (r1617 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 h160)
    (fun h161 => ctx.cL0 (r369 m) h26 (Seeds.swap_last h44) h161)

theorem t12365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL20 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 h139)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL0 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 (Seeds.swap_last h141))
    (fun h142 => t12364 ctx m h0 h7 h16 h26 h33 h44 h63 h83 h96 h120 h129 h142 h183)
    (fun h143 => ctx.cL20 (r4111 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t12366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => t12365 ctx m h0 h7 h16 h26 h33 h44 h63 h83 h96 h120 h129 h183)
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL1 (r555 m) (Seeds.swap_last h44) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2595 m) (Seeds.swap_last h99) (Seeds.swap_last h183))
    (fun h100 => ctx.cL0 (r1689 m) h63 (Seeds.swap_last h70) h100)
    (fun h101 => ctx.cL20 (r1689 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t12367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL329 (r2451 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h70) (Seeds.swap_first h79))
    (fun h80 => ctx.cL1 (r553 m) (Seeds.swap_last h44) (Seeds.swap_last h80))
    (fun h81 => ctx.cL1330 m h0 h7 h26 h44 h81)
    (fun h82 => ctx.cL1 (r1929 m) h70 h82)
    (fun h83 => t12366 ctx m h0 h7 h16 h26 h33 h44 h63 h70 h83 h120 h129 h183)

theorem t12368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1333 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h44 (Seeds.swap_first h129) h66)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => t12367 ctx m h0 h7 h16 h26 h33 h44 h63 h70 h120 h129 h183)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => t12355 ctx m h0 h7 h16 h26 h33 h42 h63 h120 h129 h183)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => t12368 ctx m h0 h7 h16 h26 h33 h44 h63 h120 h129 h183)
    (fun h45 => ctx.cL1338 m h0 h7 h16 h26 h45 h183)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL759 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h63))

theorem t12370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1323 m h0 h7 h16 h26 h33 h181)
    (fun h182 => t12346 ctx m h0 h7 h16 h26 h33 h63 h120 h129 h182)
    (fun h183 => t12369 ctx m h0 h7 h16 h26 h33 h63 h120 h129 h183)
    (fun h184 => ctx.cL1323 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 h7 h184)
    (fun h185 => ctx.cL1339 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t12371 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h73 : W73 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h182 : W182 m) (h187 : W187 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1454 (r1689 m) h63 (Seeds.swap_first h66) (Seeds.swap_first h73) h182 h80 (Seeds.swap_first h84))
    (fun h85 => ctx.cL20 (r3229 m) (Seeds.swap_last (Seeds.swap_first h187)) (Seeds.swap_first h85) (Seeds.swap_first h73))
    (fun h86 => ctx.cL1455 (r2411 m) (Seeds.swap_first h63) (Seeds.swap_first h73) (Seeds.swap_first h66) h187 (Seeds.swap_first h96) h86)
    (fun h87 => ctx.cL1 (r1899 m) (Seeds.swap_last h87) (Seeds.swap_last h187))
    (fun h88 => ctx.cL687 (r1866 m) h187 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h88) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h89 => ctx.cL1193 (r519 m) h80 (Seeds.swap_last h66) (Seeds.swap_last h96) h89 h187)

theorem t12372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h182 : W182 m) (h187 : W187 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => t12371 ctx m h7 h26 h63 h66 h73 h80 h96 h120 h182 h187)
    (fun h74 => ctx.cL1456 (r1732 m) (Seeds.swap_last h63) h187 (Seeds.swap_first h120) h74 h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1457 (r1 m) h0 h7 h26 h76 h120 h187)
    (fun h77 => ctx.cL1279 (r1733 m) (Seeds.swap_last h63) h187 h182 (Seeds.swap_last h77) (Seeds.swap_first h66) h80)

theorem t12373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h182 : W182 m) (h188 : W188 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL288 (r1733 m) (Seeds.swap_last h63) h188 h182 (Seeds.swap_first h85) h80 (Seeds.swap_first h96))
    (fun h86 => ctx.cL35 (r3925 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h80) (Seeds.swap_last h188) h86)
    (fun h87 => ctx.cL1351 (r1899 m) (Seeds.swap_last h87) (Seeds.swap_last h188) (Seeds.swap_last h63) (Seeds.swap_last h182) h96)
    (fun h88 => ctx.cL1 (r2115 m) (Seeds.swap_last h88) (Seeds.swap_last h188))
    (fun h89 => ctx.cL390 (r1 m) h0 h7 h26 h89 h120 h188)

theorem t12374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h73 : W73 m) (h96 : W96 m) (h107 : W107 m) (h120 : W120 m) (h129 : W129 m) (h137 : W137 m) (h141 : W141 m) (h158 : W158 m) (h182 : W182 m) (h189 : W189 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => ctx.cL18 (r873 m) h120 h158 h193)
    (fun h194 => ctx.cL1461 (r1689 m) h63 (Seeds.swap_first h66) (Seeds.swap_first h73) h182 h194 (Seeds.swap_first h96) (Seeds.swap_last h107))
    (fun h195 => ctx.cL1228 (r1719 m) h129 (Seeds.swap_first h120) (Seeds.swap_last h137) h195 h189 h141)
    (fun h196 => ctx.cL1 (r2819 m) (Seeds.swap_last h137) h196)
    (fun h197 => ctx.cL1462 (r1759 m) (Seeds.swap_last h129) (Seeds.swap_first h66) h197 (Seeds.swap_first h0) (Seeds.swap_last h137) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h35))

theorem t12375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h73 : W73 m) (h96 : W96 m) (h107 : W107 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) (h182 : W182 m) (h189 : W189 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL0 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_first h133))
    (fun h134 => ctx.cL20 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h134)))
    (fun h135 => ctx.cL1 (r1721 m) h129 h135)
    (fun h136 => ctx.cL1460 (r2932 m) (Seeds.swap_last (Seeds.swap_first h26)) h107 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h7) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h136)))
    (fun h137 => t12374 ctx m h0 h16 h35 h63 h66 h73 h96 h107 h120 h129 h137 h141 h158 h182 h189)

theorem t12376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h107 : W107 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) (h182 : W182 m) (h189 : W189 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => t12375 ctx m h0 h7 h16 h26 h35 h63 h66 h73 h96 h107 h120 h129 h141 h158 h182 h189)
    (fun h74 => ctx.cL1463 (r2587 m) h189 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h107) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h74)) (Seeds.swap_last h80))
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL20 (r1691 m) h63 (Seeds.swap_last h76) (Seeds.swap_last h107))
    (fun h77 => ctx.cL1068 (r2932 m) (Seeds.swap_last (Seeds.swap_first h26)) h107 (Seeds.swap_last h7) (Seeds.swap_last h120) h77)

theorem t12377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) (h182 : W182 m) (h189 : W189 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r305 m) h96 h102)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL1458 (r2453 m) (Seeds.swap_last (Seeds.swap_first h63)) h189 h182 h104 (Seeds.swap_first h96) h80)
    (fun h105 => ctx.cL1 (r2619 m) (Seeds.swap_last h105) (Seeds.swap_last h189))
    (fun h106 => ctx.cL1459 (r2453 m) (Seeds.swap_last (Seeds.swap_first h63)) h189 h182 (Seeds.swap_first h66) (Seeds.swap_last h106) (Seeds.swap_first h96) h80)
    (fun h107 => t12376 ctx m h0 h7 h16 h26 h35 h63 h66 h80 h96 h107 h120 h129 h141 h158 h182 h189)

theorem t12378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1733 m) (Seeds.swap_last h63) h186)
    (fun h187 => t12372 ctx m h0 h7 h26 h63 h66 h80 h96 h120 h182 h187)
    (fun h188 => t12373 ctx m h0 h7 h26 h63 h80 h96 h120 h182 h188)
    (fun h189 => t12377 ctx m h0 h7 h16 h26 h35 h63 h66 h80 h96 h120 h129 h141 h158 h182 h189)
    (fun h190 => ctx.cL1432 (r1263 m) h158 (Seeds.swap_first h129) (Seeds.swap_first h141) (Seeds.swap_last h190))
    (fun h191 => ctx.cL1432 (r1287 m) (Seeds.swap_last h158) (Seeds.swap_first h141) (Seeds.swap_first h129) (Seeds.swap_last h191))

theorem t12379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1 (r1881 m) (Seeds.swap_last h141) (Seeds.swap_last h181))
    (fun h182 => t12378 ctx m h0 h7 h16 h26 h35 h63 h66 h80 h96 h120 h129 h141 h158 h182)
    (fun h183 => ctx.cL0 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 (Seeds.swap_last h141))
    (fun h184 => ctx.cL20 (r4047 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => ctx.cL20 (r4167 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t12380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2367 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h157 => ctx.cL20 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h141) (Seeds.swap_first h129))
    (fun h158 => t12379 ctx m h0 h7 h16 h26 h35 h63 h66 h80 h96 h120 h129 h141 h158)
    (fun h159 => ctx.cL746 (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_first h159) h96 (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h160 => ctx.cL20 (r2679 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h161 => ctx.cL20 (r3399 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t12381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => t12380 ctx m h0 h7 h16 h26 h35 h45 h63 h66 h80 h96 h120 h129 h141)
    (fun h142 => ctx.cL329 (r3747 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h143 => ctx.cL1345 (r126 m) h7 h0 h63 h45 h35 (Seeds.swap_last h143))

theorem t12382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => t12381 ctx m h0 h7 h16 h26 h35 h45 h63 h66 h80 h96 h120 h129)
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => ctx.cL20 (r2643 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => ctx.cL20 (r3681 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h100) h63)
    (fun h101 => ctx.cL1346 m h0 h7 h16 h26 h35 h66 h101)

theorem t12383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL1342 m h0 h7 h16 h26 h35 h45 h79)
    (fun h80 => t12382 ctx m h0 h7 h16 h26 h35 h45 h63 h66 h80 h120 h129)
    (fun h81 => ctx.cL20 (r1203 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => ctx.cL18 (r1688 m) h63 h82 h35)
    (fun h83 => ctx.cL0 (r1203 m) h16 (Seeds.swap_last h45) (Seeds.swap_first h83))

theorem t12384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => t12383 ctx m h0 h7 h16 h26 h35 h45 h63 h66 h120 h129)
    (fun h67 => ctx.cL1260 m h0 h7 h26 h35 h67 h120)
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1347 m h0 h7 h16 h26 h45 h70)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1340 m h0 h7 h16 h35 h42 h63 h120)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1341 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h35) h7 h26 h0 h63)
    (fun h45 => t12384 ctx m h0 h7 h16 h26 h35 h45 h63 h120 h129)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL20 (r2889 m) (Seeds.swap_first h26) h47 h35)

theorem t12386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL329 (r27 m) (Seeds.swap_last h0) h31 h16 (Seeds.swap_first h129))
    (fun h32 => t12325 ctx m h0 h7 h16 h26 h32 h63 h120 h129)
    (fun h33 => t12370 ctx m h0 h7 h16 h26 h33 h63 h120 h129)
    (fun h34 => ctx.cL1 (r1201 m) h16 h34)
    (fun h35 => t12385 ctx m h0 h7 h16 h26 h35 h63 h120 h129)

theorem t12387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h50 : W50 m) (h79 : W79 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r603 m) h20 h50)
    (fun h21 => ctx.cL1330 (r397 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_last h50) (Seeds.swap_first h21))
    (fun h22 => ctx.cL1254 (r171 m) (Seeds.swap_last h7) h79 h16 h22 (Seeds.swap_last h50))
    (fun h23 => ctx.cL0 (r1451 m) (Seeds.swap_first h7) h23 h50)

theorem t12388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h143 : W143 m) (h150 : W150 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => t12387 ctx m h0 h7 h16 h42 h50 h79)
    (fun h51 => ctx.cL1465 (r784 m) (Seeds.swap_first h42) h51 h7 h16 h143 h150)
    (fun h52 => ctx.cL1466 (r397 m) h79 (Seeds.swap_last h7) h42 h52 (Seeds.swap_last h143) (Seeds.swap_first h150))
    (fun h53 => ctx.cL1467 (r397 m) h79 (Seeds.swap_last h7) h42 h53 (Seeds.swap_last h143) (Seeds.swap_first h150))

theorem t12389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL49 (r127 m) h7 h0 (Seeds.swap_last h20) h63 h37 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL51 (r1 m) h0 h7 h20 h26 h40 h63 h120)
    (fun h41 => ctx.cL1290 (r367 m) h26 (Seeds.swap_last h7) (Seeds.swap_first h63) h41 h20 (Seeds.swap_last h120))

theorem t12390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) (h152 : W152 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1468 (r21 m) h18 h7 h16 h42 h79 h152 h143)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t12389 ctx m h0 h7 h20 h26 h33 h63 h120)
    (fun h21 => ctx.cL1469 (r725 m) (Seeds.swap_first h0) h21 h16 h33 h152 h67)
    (fun h22 => ctx.cL1 (r1349 m) (Seeds.swap_last h22) h152)
    (fun h23 => ctx.cL1470 (r1203 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h143) (Seeds.swap_last h152) (Seeds.swap_last h23) (Seeds.swap_last h79))

theorem t12391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h133 : W133 m) (h155 : W155 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL280 (r805 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h50 h155)
    (fun h51 => ctx.cL1269 (r874 m) h120 h133 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h51) (Seeds.swap_last h63))
    (fun h52 => ctx.cL1270 (r874 m) h120 h133 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h52) (Seeds.swap_last h63))
    (fun h53 => ctx.cL1471 (r397 m) h79 (Seeds.swap_last h7) h42 h53 (Seeds.swap_first h16) (Seeds.swap_last h155))

theorem t12392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h155 : W155 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => t12391 ctx m h0 h7 h16 h26 h42 h63 h79 h120 h133 h155)
    (fun h134 => ctx.cL326 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 (Seeds.swap_last h134) h155 h67)
    (fun h135 => ctx.cL1472 (r1595 m) (Seeds.swap_first h120) h135 h130 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h155)) h183 h160)
    (fun h136 => ctx.cL0 (r3875 m) (Seeds.swap_first h130) (Seeds.swap_last h155) h136)
    (fun h137 => ctx.cL20 (r3875 m) (Seeds.swap_first h130) (Seeds.swap_last h155) (Seeds.swap_last h137))

theorem t12393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch25 m
    (fun h150 => t12388 ctx m h0 h7 h16 h26 h42 h79 h143 h150)
    (fun h151 => ctx.cL1 (r1229 m) (Seeds.swap_last h16) h151)
    (fun h152 => t12390 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h143 h152)
    (fun h153 => ctx.cL1 (r1955 m) h130 h153)
    (fun h154 => ctx.cL68 (r2721 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h130)) h120 (Seeds.swap_first h143) (Seeds.swap_last h154))
    (fun h155 => t12392 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h130 h143 h155 h160 h183)

theorem t12394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1731 m) (Seeds.swap_last h63) h180)
    (fun h181 => ctx.cL20 (r3205 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h79) (Seeds.swap_first h67))
    (fun h182 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h183 => t12393 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h130 h143 h160 h183)
    (fun h184 => ctx.cL1 (r2721 m) (Seeds.swap_last h160) (Seeds.swap_last h184))
    (fun h185 => ctx.cL1 (r3417 m) (Seeds.swap_last h143) h185)

theorem t12395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1442 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h157))
    (fun h158 => ctx.cL0 (r1593 m) (Seeds.swap_first h120) h130 h158)
    (fun h159 => ctx.cL1058 (r24 m) (Seeds.swap_last h0) h26 h16 (Seeds.swap_first h63) h159)
    (fun h160 => t12394 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h130 h143 h160)
    (fun h161 => ctx.cL20 (r1593 m) (Seeds.swap_first h120) h130 h161)

theorem t12396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL20 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h139) (Seeds.swap_last h79))
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1464 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 h141 (Seeds.swap_first h63))
    (fun h142 => ctx.cL1 (r1953 m) h130 h142)
    (fun h143 => t12395 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h130 h143)

theorem t12397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t12396 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h79 h120 h130)
    (fun h80 => ctx.cL1433 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_first h63))
    (fun h81 => ctx.cL1473 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h33) (Seeds.swap_last h81) h26 h63)
    (fun h82 => ctx.cL1331 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_first h63) h82)
    (fun h83 => ctx.cL329 (r805 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))

theorem t12398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1324 (r62 m) h42 h26 h7 h33 h16 (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h66))
    (fun h67 => t12397 ctx m h0 h7 h16 h26 h33 h42 h63 h67 h120 h130)
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1 (r1969 m) (Seeds.swap_last h70) (Seeds.swap_last h130))
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t12399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t12398 ctx m h0 h7 h16 h26 h33 h42 h63 h120 h130)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL18 (r128 m) h7 h44 h130)
    (fun h45 => ctx.cL995 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h45 h130)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL759 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h63))

theorem t12400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL377 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_first h63) h31 (Seeds.swap_last h120) h130)
    (fun h32 => ctx.cL20 (r27 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => t12399 ctx m h0 h7 h16 h26 h33 h63 h120 h130)
    (fun h34 => ctx.cL1 (r1201 m) h16 h34)
    (fun h35 => ctx.cL1350 m h0 h7 h16 h26 h35 h120 h130)

theorem t12401 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h22 : W22 m) (h26 : W26 m) (h31 : W31 m) (h39 : W39 m) (h42 : W42 m) (h79 : W79 m) (h204 : W204 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1254 (r171 m) (Seeds.swap_last h7) h79 h16 h22 (Seeds.swap_last h50))
    (fun h51 => ctx.cL18 (r1059 m) (Seeds.swap_last h39) (Seeds.swap_last h51) (Seeds.swap_last h204))
    (fun h52 => ctx.cL1479 (r63 m) h42 h26 h52 h31 h39 (Seeds.swap_first h204))
    (fun h53 => ctx.cL1094 (r397 m) h79 (Seeds.swap_last h7) h42 h53 (Seeds.swap_first h16) h22)

theorem t12402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h39 : W39 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h131 : W131 m) (h204 : W204 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1478 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h20 h16 h131 h66)
    (fun h21 => ctx.cL18 (r858 m) h21 h39 h63)
    (fun h22 => t12401 ctx m h7 h16 h22 h26 h31 h39 h42 h79 h204)
    (fun h23 => ctx.cL1480 (r253 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h39) h66 h16 h23 h131)

theorem t12403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h131 : W131 m) (h158 : W158 m) (h204 : W204 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1476 (r257 m) h31 h36 (Seeds.swap_last h26) (Seeds.swap_first h101) (Seeds.swap_last h42) h158 h204)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL1477 (r3436 m) (Seeds.swap_last h101) (Seeds.swap_first h204) (Seeds.swap_last (Seeds.swap_first h158)) h42 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h38))
    (fun h39 => t12402 ctx m h0 h7 h16 h26 h31 h39 h42 h63 h66 h79 h131 h204)
    (fun h40 => ctx.cL1481 (r63 m) h42 h26 h31 h40 h101 (Seeds.swap_first h204))
    (fun h41 => ctx.cL1466 (r63 m) h42 h26 h31 h41 (Seeds.swap_last h158) (Seeds.swap_first h204))

theorem t12404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h187 : W187 m) (h205 : W205 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL1483 (r2411 m) (Seeds.swap_first h63) (Seeds.swap_first h73) (Seeds.swap_first h66) h187 (Seeds.swap_last h101) h205 h79)
    (fun h74 => ctx.cL1484 (r4157 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h205) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h66) (Seeds.swap_first h187) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1457 (r1 m) h0 h7 h26 h76 h120 h187)
    (fun h77 => ctx.cL1485 (r1689 m) h63 (Seeds.swap_first h66) (Seeds.swap_last h77) h79 (Seeds.swap_last h101) h205)

theorem t12405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h190 : W190 m) (h205 : W205 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL947 (r2204 m) (Seeds.swap_first h73) (Seeds.swap_first h63) (Seeds.swap_last h0) h190 (Seeds.swap_first h120) (Seeds.swap_last h7))
    (fun h74 => ctx.cL1487 (r4051 m) (Seeds.swap_first h205) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h66) (Seeds.swap_last h190) (Seeds.swap_last (Seeds.swap_first h74)))
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1488 (r1479 m) (Seeds.swap_first h66) h63 h76 h79 h190 (Seeds.swap_first h101))
    (fun h77 => ctx.cL1 (r2811 m) (Seeds.swap_last h77) h190)

theorem t12406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h205 : W205 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1482 (r1749 m) h186 (Seeds.swap_first h120) (Seeds.swap_last h131) (Seeds.swap_last h143) h205)
    (fun h187 => t12404 ctx m h0 h7 h26 h63 h66 h79 h101 h120 h187 h205)
    (fun h188 => ctx.cL1486 (r1593 m) (Seeds.swap_first h120) (Seeds.swap_last h131) (Seeds.swap_last h143) h188 h205)
    (fun h189 => ctx.cL18 (r4017 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h143)) h189)
    (fun h190 => t12405 ctx m h0 h7 h63 h66 h79 h101 h120 h190 h205)
    (fun h191 => ctx.cL52 (r1479 m) (Seeds.swap_first h66) h63 h79 h191 (Seeds.swap_first h101) h205)

theorem t12407 (ctx : Inputs G) (m : Model G) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h209 : W209 m) : False :=
  branch33 m
    (fun h198 => ctx.cL1489 (r1479 m) (Seeds.swap_first h66) h63 h79 h198 (Seeds.swap_first h101) h209)
    (fun h199 => ctx.cL342 (r3933 m) (Seeds.swap_first h199) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h200 => ctx.cL1490 (r5039 m) (Seeds.swap_last (Seeds.swap_first h209)) (Seeds.swap_last (Seeds.swap_first h200)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h201 => ctx.cL1 (r3419 m) (Seeds.swap_last h143) h201)
    (fun h202 => ctx.cL1491 (r4913 m) (Seeds.swap_last (Seeds.swap_first h202)) (Seeds.swap_last (Seeds.swap_first h209)) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h203 => ctx.cL1 (r4313 m) (Seeds.swap_last h203) (Seeds.swap_last h209))

theorem t12408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch34 m
    (fun h204 => t12403 ctx m h0 h7 h16 h26 h31 h42 h63 h66 h79 h101 h131 h158 h204)
    (fun h205 => t12406 ctx m h0 h7 h26 h63 h66 h79 h101 h120 h131 h143 h205)
    (fun h206 => ctx.cL1432 (r873 m) h120 h131 h143 h206)
    (fun h207 => ctx.cL1 (r3437 m) (Seeds.swap_last h101) h207)
    (fun h208 => ctx.cL1432 (r897 m) (Seeds.swap_last h120) h143 h131 h208)
    (fun h209 => t12407 ctx m h63 h66 h79 h101 h120 h131 h143 h209)

theorem t12409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2367 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 h120 (Seeds.swap_first h143))
    (fun h157 => ctx.cL329 (r3087 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h131))
    (fun h158 => t12408 ctx m h0 h7 h16 h26 h31 h42 h63 h66 h79 h101 h120 h131 h143 h158)
    (fun h159 => ctx.cL0 (r2673 m) h131 (Seeds.swap_last h159) (Seeds.swap_first h143))
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL1 (r3393 m) h143 h161)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t12386 ctx, t12400 ctx, t12406 ctx, t12407 ctx, t12409 ctx⟩

end SevenDirections.Checked.B160
