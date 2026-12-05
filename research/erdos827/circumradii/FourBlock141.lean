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

/-! Conditional deductions for the seven-point chord proof, block 142. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B141

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL169 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → W130 m → W140 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL371 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W124 m → W180 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL376 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W121 m → W142 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL610 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W143 m → False
  cL600 : ∀ m : Model G, W0 m → W7 m → W32 m → W123 m → W140 m → W185 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL621 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W101 m → W182 m → False
  cL695 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W120 m → W131 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL491 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W66 m → W124 m → False
  cL541 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W124 m → W140 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL742 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W158 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL1019 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W69 m → W160 m → False
  cL869 : ∀ m : Model G, W0 m → W7 m → W43 m → W120 m → W140 m → W156 m → False
  cL1043 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W98 m → W120 m → False
  cL751 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W130 m → W140 m → False
  cL931 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W43 m → W139 m → False
  cL785 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W143 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1205 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W121 m → False
  cL1095 : ∀ m : Model G, W0 m → W8 m → W32 m → W82 m → W99 m → False
  cL1068 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W141 m → False
  cL1188 : ∀ m : Model G, W0 m → W8 m → W34 m → W98 m → W141 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1208 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W79 m → W124 m → False
  cL1156 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W129 m → W141 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1071 : ∀ m : Model G, W0 m → W7 m → W29 m → W97 m → W120 m → W131 m → False
  cL1144 : ∀ m : Model G, W0 m → W7 m → W43 m → W126 m → W139 m → W180 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1432 : ∀ m : Model G, W0 m → W11 m → W29 m → W182 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1445 : ∀ m : Model G, W0 m → W7 m → W26 m → W142 m → W159 m → False
  cL1402 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → False
  cL1245 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → False
  cL1495 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W143 m → False
  cL1305 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W139 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1524 : ∀ m : Model G, W0 m → W7 m → W33 m → W68 m → W124 m → False
  cL1377 : ∀ m : Model G, W0 m → W7 m → W34 m → W44 m → W122 m → False
  cL1390 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W120 m → False
  cL1435 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W124 m → False
  ct10939 : ∀ m : Model G, W0 m → W7 m → W15 m → W45 m → W120 m → W142 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1425 : ∀ m : Model G, W0 m → W7 m → W45 m → W120 m → W142 m → False
  cL1562 : ∀ m : Model G, W0 m → W7 m → W45 m → W121 m → W142 m → False
  cL1599 : ∀ m : Model G, W0 m → W7 m → W46 m → W99 m → W121 m → False
  cL1595 : ∀ m : Model G, W0 m → W7 m → W47 m → W124 m → W131 m → False
  cL1487 : ∀ m : Model G, W0 m → W7 m → W47 m → W127 m → W159 m → False
  cL1401 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W180 m → False
  cL1532 : ∀ m : Model G, W0 m → W7 m → W100 m → W123 m → W128 m → False
  cL1424 : ∀ m : Model G, W0 m → W7 m → W125 m → W126 m → W143 m → False
  cL1491 : ∀ m : Model G, W0 m → W7 m → W126 m → W160 m → W181 m → False
  cL1498 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W180 m → False
  cL1497 : ∀ m : Model G, W0 m → W8 m → W46 m → W82 m → W99 m → False
  cL1482 : ∀ m : Model G, W0 m → W8 m → W46 m → W82 m → W128 m → False
  cL1371 : ∀ m : Model G, W0 m → W8 m → W47 m → W71 m → W138 m → False
  cL1292 : ∀ m : Model G, W0 m → W8 m → W83 m → W130 m → W159 m → False
  cL1373 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W160 m → False
  ct11012 : ∀ m : Model G, W0 m → W8 m → W61 m → W98 m → W131 m → W181 m → False
  ct11014 : ∀ m : Model G, W0 m → W8 m → W65 m → W78 m → W98 m → W131 m → W181 m → False

theorem t10940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => ctx.ct10939 m h0 h7 h15 h45 h120 h142)
    (fun h16 => ctx.cL329 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L1425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h120 : W120 m) (h142 : W142 m) : False :=
  t10940 ctx m h0 h7 h45 h120 h142

theorem t10941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => ctx.cL21 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h142 h121 h45)
    (fun h16 => ctx.cL329 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L1562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h121 : W121 m) (h142 : W142 m) : False :=
  t10941 ctx m h0 h7 h45 h121 h142

theorem t10942 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL970 (r26 m) (Seeds.swap_last h0) h31 h17 h99 h121)
    (fun h32 => ctx.cL542 m h0 h7 h26 h32 h46 h99)
    (fun h33 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t10943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h15 => ctx.cL1019 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)) h15)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t10942 ctx m h0 h7 h17 h26 h46 h63 h99 h121)

theorem t10944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t10943 ctx m h0 h7 h26 h46 h63 h99 h121)
    (fun h64 => ctx.cL1137 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_first h64) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t10945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t10944 ctx m h0 h7 h26 h46 h99 h121)
    (fun h27 => ctx.cL20 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h28 => ctx.cL927 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h99)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem L1599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h99 : W99 m) (h121 : W121 m) : False :=
  t10945 ctx m h0 h7 h46 h99 h121

theorem t10946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h79 : W79 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL98 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0) (Seeds.swap_last h47) (Seeds.swap_last h28))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL931 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h140 (Seeds.swap_last (Seeds.swap_first h131)) h124 h28)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t10947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t10946 ctx m h0 h7 h15 h28 h47 h79 h124 h131)
    (fun h80 => ctx.cL1245 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 h124 h47)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL414 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h82 h124 (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t10948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six62 (r1856 m) (Seeds.swap_last h47) (Seeds.swap_first h31) h180 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h32 => ctx.cL1390 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h139) (Seeds.swap_last h180) (Seeds.swap_first h0))
    (fun h33 => ctx.cL1083 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h131 h124)
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t10949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => t10948 ctx m h0 h7 h16 h28 h47 h124 h131 h139 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit52 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.five2 (r3768 m) (Seeds.swap_first h131) (Seeds.swap_first h16) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cK69 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) h185 (Seeds.swap_last h158) (Seeds.swap_last h131))

theorem t10950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL98 (r2366 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h16))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t10949 ctx m h0 h7 h16 h28 h47 h124 h131 h139 h158)
    (fun h159 => ctx.cL429 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h159) (Seeds.swap_first h0) h124)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t10951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL98 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0) (Seeds.swap_last h47) (Seeds.swap_last h28))
    (fun h139 => t10950 ctx m h0 h7 h16 h28 h47 h124 h131 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t10952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => t10947 ctx m h0 h7 h15 h28 h47 h124 h131)
    (fun h16 => t10951 ctx m h0 h7 h16 h28 h47 h124 h131)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t10953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => ctx.cL1198 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 (Seeds.swap_last h47) h124)
    (fun h28 => t10952 ctx m h0 h7 h28 h47 h124 h131)
    (fun h29 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem L1595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h124 : W124 m) (h131 : W131 m) : False :=
  t10953 ctx m h0 h7 h47 h124 h131

theorem t10954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1068 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL623 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_first h32) (Seeds.swap_last h69) (Seeds.swap_first h0))
    (fun h70 => ctx.cL650 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h71 => ctx.cL1446 m h0 h7 h32 h71 h159)

theorem t10955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL297 (r3386 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h159)) h138 (Seeds.swap_last h7) (Seeds.swap_first h32) (Seeds.swap_last h127))
    (fun h139 => Seeds.unit6 (r2552 m) h159 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h140 => t10954 ctx m h0 h7 h32 h47 h127 h140 h159)
    (fun h141 => ctx.cL20 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 h141)
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t10956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h47 : W47 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL300 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) h120)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => ctx.cL742 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122))
    (fun h123 => ctx.cL1445 (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) h159 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t10957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t10956 ctx m h0 h7 h14 h25 h34 h47 h127 h159)
    (fun h26 => ctx.cL637 m h0 h7 h26 h47 h127)
    (fun h27 => ctx.cL1083 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47))
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t10958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t10957 ctx m h0 h7 h14 h34 h47 h127 h159)
    (fun h15 => ctx.cL1248 (r722 m) (Seeds.swap_first h0) h15 h34 h127)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t10959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3386 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h32 => t10955 ctx m h0 h7 h32 h47 h127 h159)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t10958 ctx m h0 h7 h34 h47 h127 h159)
    (fun h35 => Seeds.unit6 (r2592 m) (Seeds.swap_last h159) h35 h47)

theorem L1487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h127 : W127 m) (h159 : W159 m) : False :=
  t10959 ctx m h0 h7 h47 h127 h159

theorem t10960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h99 : W99 m) (h121 : W121 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL927 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h99)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem L1401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h99 : W99 m) (h121 : W121 m) (h180 : W180 m) : False :=
  t10960 ctx m h0 h7 h99 h121 h180

theorem t10961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h25 : W25 m) (h33 : W33 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => ctx.cL1377 (r246 m) h25 (Seeds.swap_last h0) h100 (Seeds.swap_last h68) (Seeds.swap_first h123))
    (fun h69 => ctx.cL1330 (r2168 m) (Seeds.swap_first h25) (Seeds.swap_first h33) h100 (Seeds.swap_first h69) (Seeds.swap_last h128))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t10962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t10961 ctx m h0 h25 h33 h100 h123 h128)
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h28 => ctx.cL329 m h0 h7 h28 h123)
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem t10963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t10962 ctx m h0 h7 h33 h100 h123 h128)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L1532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) : False :=
  t10963 ctx m h0 h7 h100 h123 h128

theorem t10964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h125 : W125 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2342 m) (Seeds.swap_first h156) h125 h126 h143)
    (fun h157 => ctx.cL806 (r3062 m) (Seeds.swap_first h157) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h7)) h126 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => ctx.cL329 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last h126) (Seeds.swap_first h125))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem L1424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h125 : W125 m) (h126 : W126 m) (h143 : W143 m) : False :=
  t10964 ctx m h0 h7 h125 h126 h143

theorem t10965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h126 : W126 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL329 (r992 m) h121 h126 h160 h181)
    (fun h122 => Seeds.unit6 (r1118 m) h122 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => ctx.cL329 (r3296 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h181) (Seeds.swap_last h160) (Seeds.swap_first h126))

theorem L1491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h126 : W126 m) (h160 : W160 m) (h181 : W181 m) : False :=
  t10965 ctx m h0 h7 h126 h160 h181

theorem t10966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1043 (r158 m) h66 h61 h0 h81 (Seeds.swap_last h8) (Seeds.swap_last h42) (Seeds.swap_last h180))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit52 (r1998 m) (Seeds.swap_last h142) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL1435 (r2882 m) (Seeds.swap_first h8) (Seeds.swap_first h45) (Seeds.swap_last h61) h180 h16)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1068 (r384 m) (Seeds.swap_last h8) (Seeds.swap_last h61) h47 h16 h180)

theorem t10967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1305 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h8) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h139 => ctx.cL947 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h81) (Seeds.swap_last h61) (Seeds.swap_first h139) h180 (Seeds.swap_last h66))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => t10966 ctx m h0 h8 h16 h61 h66 h81 h142 h180)
    (fun h143 => Seeds.five2 (r798 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) h8 (Seeds.swap_first h143))

theorem t10968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t10967 ctx m h0 h8 h16 h61 h66 h81 h124 h180)
    (fun h82 => ctx.cL321 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h180) h61 (Seeds.swap_last h8))
    (fun h83 => Seeds.five2 (r54 m) h8 (Seeds.swap_last h0) h16 h83)

theorem t10969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1095 (r1742 m) h180 (Seeds.swap_first h120) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => t10968 ctx m h0 h8 h16 h61 h66 h124 h180)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t10970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1095 (r1742 m) h180 (Seeds.swap_first h120) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h121 => ctx.cL973 (r386 m) (Seeds.swap_last h8) (Seeds.swap_last h80) h16 (Seeds.swap_last h121) h180)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t10971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h64 : W64 m) (h66 : W66 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t10970 ctx m h0 h8 h16 h64 h66 h80 h180)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL1248 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h82 h64 (Seeds.swap_last h180))
    (fun h83 => Seeds.five2 (r54 m) h8 (Seeds.swap_last h0) h16 h83)

theorem t10972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => t10969 ctx m h0 h8 h16 h61 h66 h180)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => t10971 ctx m h0 h8 h16 h64 h66 h180)
    (fun h65 => ctx.cL240 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h66) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem L1498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h180 : W180 m) : False :=
  t10972 ctx m h0 h8 h16 h66 h180

theorem t10973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h46 : W46 m) (h82 : W82 m) (h99 : W99 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r914 m) (Seeds.swap_last h138) h46 h82)
    (fun h139 => ctx.cL329 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL329 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => ctx.cL195 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h8) (Seeds.swap_first h0))

theorem L1497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h46 : W46 m) (h82 : W82 m) (h99 : W99 m) : False :=
  t10973 ctx m h0 h8 h46 h82 h99

theorem t10974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h46 : W46 m) (h82 : W82 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL329 (r1514 m) (Seeds.swap_last (Seeds.swap_first h13)) h82 (Seeds.swap_last h8) (Seeds.swap_first h46))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => Seeds.unit6 (r924 m) (Seeds.swap_last h15) (Seeds.swap_last h46) (Seeds.swap_last h82))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem L1482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h46 : W46 m) (h82 : W82 m) (h128 : W128 m) : False :=
  t10974 ctx m h0 h8 h46 h82 h128

theorem t10975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h47 : W47 m) (h71 : W71 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL376 (r1932 m) h82 (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h71)) h0 (Seeds.swap_first h47) (Seeds.swap_last h31))
    (fun h32 => ctx.cL927 (r2 m) h0 h13 h32 h71 (Seeds.swap_last h138))
    (fun h33 => ctx.cL1402 (r2 m) h0 h13 h33 h71 (Seeds.swap_last h138))
    (fun h34 => ctx.cL1222 (r1932 m) h82 (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h8) (Seeds.swap_first h47) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t10976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h47 : W47 m) (h71 : W71 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => ctx.cL145 (r386 m) (Seeds.swap_last h8) h78 h47 (Seeds.swap_first h71) (Seeds.swap_first h138))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL1208 (r516 m) h80 (Seeds.swap_last h13) (Seeds.swap_first h71) (Seeds.swap_first h47) h0 (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h81 => ctx.cL610 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h81) h47 (Seeds.swap_first h138) h0 (Seeds.swap_first h71))
    (fun h82 => t10975 ctx m h0 h8 h13 h47 h71 h82 h138)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t10977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h47 : W47 m) (h71 : W71 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t10976 ctx m h0 h8 h13 h47 h71 h138)
    (fun h14 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem L1371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h47 : W47 m) (h71 : W71 m) (h138 : W138 m) : False :=
  t10977 ctx m h0 h8 h47 h71 h138

theorem t10978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.six6 (r3974 m) (Seeds.swap_last h42) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h121 => ctx.cL169 (r60 m) h42 h8 h13 h83 (Seeds.swap_last h139) (Seeds.swap_first h159) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL297 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) h159 (Seeds.swap_last h34))
    (fun h124 => ctx.cL20 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t10979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1222 (r60 m) h42 h8 h13 h83 (Seeds.swap_last h140) (Seeds.swap_last h120))
    (fun h121 => ctx.cL751 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_first h25) (Seeds.swap_last h130) (Seeds.swap_last h140) (Seeds.swap_first h8) (Seeds.swap_first h42))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL297 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) h159 (Seeds.swap_last h34))
    (fun h124 => ctx.cL20 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t10980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r128 m) h13 h42 (Seeds.swap_first h138))
    (fun h139 => t10978 ctx m h0 h8 h13 h25 h34 h42 h83 h130 h139 h159)
    (fun h140 => t10979 ctx m h0 h8 h13 h25 h34 h42 h83 h130 h140 h159)
    (fun h141 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t10981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h25 : W25 m) (h34 : W34 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t10980 ctx m h0 h8 h13 h25 h34 h42 h83 h130 h159)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL20 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL525 (r2882 m) (Seeds.swap_first h8) (Seeds.swap_first h45) (Seeds.swap_last h25) h13 h34 h130)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t10982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h34 : W34 m) (h83 : W83 m) (h120 : W120 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => Seeds.unit80 (r1582 m) h67 (Seeds.swap_last (Seeds.swap_first h83)) h34 (Seeds.swap_last h180) (Seeds.swap_last h8) (Seeds.swap_first h120))
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit66 (r181 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h120)) h180 (Seeds.swap_first h71))

theorem t10983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h27 : W27 m) (h34 : W34 m) (h83 : W83 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => t10982 ctx m h0 h8 h13 h34 h83 h120 h130 h180)
    (fun h181 => Seeds.unit100 (r468 m) (Seeds.swap_first h27) (Seeds.swap_first h181) (Seeds.swap_last h0) h13 (Seeds.swap_first h159))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL1205 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h120))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t10984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h27 : W27 m) (h34 : W34 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t10983 ctx m h0 h8 h13 h27 h34 h83 h120 h130 h159)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL297 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) h159 (Seeds.swap_last h34))
    (fun h124 => ctx.cL20 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t10985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h34 : W34 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t10981 ctx m h0 h8 h13 h25 h34 h83 h130 h159)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t10984 ctx m h0 h8 h13 h27 h34 h83 h130 h159)
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t10986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => ctx.cL371 (r152 m) h60 h67 h0 h83 h184 (Seeds.swap_last h159))
    (fun h61 => ctx.cL621 (r384 m) (Seeds.swap_last h8) (Seeds.swap_last h61) h83 h0 h35 h130)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit98 (r1805 m) (Seeds.swap_last h63) (Seeds.swap_first h184) h130 (Seeds.swap_last h83) (Seeds.swap_first h35) (Seeds.swap_first h159))
    (fun h64 => ctx.cL859 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last h64) (Seeds.swap_last h159) (Seeds.swap_first h83))
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t10987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h83 : W83 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => t10986 ctx m h0 h8 h35 h67 h83 h130 h159 h184)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => ctx.cL1021 (r132 m) h13 h0 h69 (Seeds.swap_first h83) h140 (Seeds.swap_first h184))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t10988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.six8 (r204 m) (Seeds.swap_last (Seeds.swap_first h159)) h0 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) h130 (Seeds.swap_last h8))
    (fun h139 => ctx.cL1047 (r4022 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h140 => t10987 ctx m h0 h8 h13 h35 h83 h130 h140 h159 h184)
    (fun h141 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t10989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL371 (r2 m) h0 h13 h8 h35 h130 (Seeds.swap_last h180))
    (fun h181 => ctx.cL1144 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_first h35))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t10988 ctx m h0 h8 h13 h35 h83 h130 h159 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t10990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => t10985 ctx m h0 h8 h13 h34 h83 h130 h159)
    (fun h35 => t10989 ctx m h0 h8 h13 h35 h83 h130 h159)

theorem t10991 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h42 : W42 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL695 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_first h42) (Seeds.swap_first h159) (Seeds.swap_last h15) (Seeds.swap_last h83) h180)
    (fun h181 => ctx.cL869 (r362 m) h8 h42 (Seeds.swap_last h98) (Seeds.swap_first h139) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL947 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h8))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t10992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_first h42))
    (fun h97 => ctx.cL491 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h15) (Seeds.swap_first h130) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h97))
    (fun h98 => t10991 ctx m h8 h15 h42 h83 h98 h130 h139 h159)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => ctx.cL1188 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h8 h139 h100)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t10993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h34 : W34 m) (h83 : W83 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t10992 ctx m h0 h8 h15 h34 h42 h83 h130 h139 h159)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL617 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last h159) (Seeds.swap_first h83) h8)
    (fun h45 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t10994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h35 : W35 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL448 (r3984 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) (Seeds.swap_last h66) (Seeds.swap_first h83))
    (fun h67 => ctx.cL785 (r722 m) (Seeds.swap_first h0) h15 h8 (Seeds.swap_last h35) h130 h67 (Seeds.swap_first h83))
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => Seeds.five37 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL302 (r722 m) (Seeds.swap_first h0) h15 h8 h130 h159 h71)

theorem t10995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h83 : W83 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => t10993 ctx m h0 h8 h15 h34 h83 h130 h139 h159)
    (fun h35 => t10994 ctx m h0 h8 h15 h35 h83 h130 h159)

theorem t10996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => ctx.cL1071 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h67) (Seeds.swap_first h60) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h159))
    (fun h61 => ctx.cL270 (r914 m) (Seeds.swap_last h15) h140 h130 h8 (Seeds.swap_last (Seeds.swap_first h83)) h61)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => ctx.cL541 (r362 m) h8 h42 h83 h63 h67 (Seeds.swap_last h140) (Seeds.swap_first h159))
    (fun h64 => ctx.cL121 (r722 m) (Seeds.swap_first h0) h15 h8 h34 h130 h64)
    (fun h65 => ctx.cL6 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83) (Seeds.swap_last h42))

theorem t10997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h42 : W42 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => t10996 ctx m h0 h8 h15 h34 h42 h67 h83 h130 h140 h159)
    (fun h35 => ctx.cK74 (r852 m) h15 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h35)) h67)

theorem t10998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h42 : W42 m) (h83 : W83 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h67 => t10997 ctx m h0 h8 h15 h42 h67 h83 h130 h140 h159)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => Seeds.five37 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL302 (r722 m) (Seeds.swap_first h0) h15 h8 h130 h159 h71)

theorem t10999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => ctx.cL617 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last h159) (Seeds.swap_first h83) h8)
    (fun h35 => ctx.cL126 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h44) (Seeds.swap_last h35) (Seeds.swap_first h130) h15)

theorem t11000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h44 : W44 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL1071 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_last h15) (Seeds.swap_first h130) h8 h27)
    (fun h28 => t10999 ctx m h0 h8 h15 h28 h44 h83 h130 h159)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t11001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h83 : W83 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t10998 ctx m h0 h8 h15 h42 h83 h130 h140 h159)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t11000 ctx m h0 h8 h15 h44 h83 h130 h159)
    (fun h45 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t11002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t10995 ctx m h0 h8 h15 h83 h130 h139 h159)
    (fun h140 => t11001 ctx m h0 h8 h15 h83 h130 h140 h159)
    (fun h141 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t11003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t10990 ctx m h0 h8 h13 h83 h130 h159)
    (fun h14 => Seeds.unit6 (r3360 m) h83 (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => t11002 ctx m h0 h8 h15 h83 h130 h159)
    (fun h16 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L1292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  t11003 ctx m h0 h8 h83 h130 h159

theorem t11004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h98 : W98 m) (h123 : W123 m) (h142 : W142 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five0 (r1742 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL333 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h34 => ctx.cL548 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h183 (Seeds.swap_last h34) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t11005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h31 : W31 m) (h61 : W61 m) (h98 : W98 m) (h123 : W123 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r360 m) h8 (Seeds.swap_last h25) (Seeds.swap_last h123))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.six35 (r3012 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h27) h16 h31 (Seeds.swap_first h8) (Seeds.swap_last h61) (Seeds.swap_last h98))
    (fun h28 => ctx.cL1156 (r26 m) (Seeds.swap_last h0) h31 h28 h98 (Seeds.swap_first h123) h160)
    (fun h29 => ctx.cL507 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h123)) h98 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))

theorem t11006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h31 : W31 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h142 : W142 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.five0 (r1952 m) h123 (Seeds.swap_first h60) (Seeds.swap_first h160) (Seeds.swap_first h98))
    (fun h61 => t11005 ctx m h0 h8 h16 h31 h61 h98 h123 h160 h183)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => ctx.cL1446 (r26 m) (Seeds.swap_last h0) h31 h8 h64 h142)
    (fun h65 => ctx.cL1524 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_first h126) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h8)))

theorem t11007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h142 : W142 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t11006 ctx m h0 h8 h16 h31 h98 h123 h126 h142 h160 h183)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL1248 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h126)
    (fun h34 => ctx.cL548 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h183 (Seeds.swap_last h34) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t11008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h142 : W142 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t11004 ctx m h0 h8 h13 h98 h123 h142 h160 h183)
    (fun h14 => ctx.cL573 (r386 m) (Seeds.swap_last h8) (Seeds.swap_last h14) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t11007 ctx m h0 h8 h16 h98 h123 h126 h142 h160 h183)
    (fun h17 => Seeds.unit60 (r637 m) h17 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h160)))

theorem t11009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h142 : W142 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => ctx.cL1432 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_first h181) h126 (Seeds.swap_first h8))
    (fun h182 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h183 => t11008 ctx m h0 h8 h98 h123 h126 h142 h160 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL600 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0))

theorem t11010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => ctx.cL3 (r1622 m) (Seeds.swap_first h138) h123 (Seeds.swap_first h0) (Seeds.swap_first h160))
    (fun h139 => ctx.cL329 (r1598 m) (Seeds.swap_first h126) h123 h139 h160)
    (fun h140 => ctx.cL6 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h160) h123 (Seeds.swap_first h0))
    (fun h141 => ctx.cL20 (r1838 m) h141 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h142 => t11009 ctx m h0 h8 h98 h123 h126 h142 h160)
    (fun h143 => ctx.cL20 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))

theorem t11011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h98 : W98 m) (h123 : W123 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t11010 ctx m h0 h8 h98 h123 h126 h160)
    (fun h127 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit6 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem L1373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h98 : W98 m) (h123 : W123 m) (h160 : W160 m) : False :=
  t11011 ctx m h0 h8 h98 h123 h160

theorem t11012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h61 : W61 m) (h98 : W98 m) (h131 : W131 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => ctx.cL643 (r870 m) h120 (Seeds.swap_first h0) h131 (Seeds.swap_first h8) (Seeds.swap_first h61) h181)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL1495 (r1736 m) (Seeds.swap_last h123) h181 (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h98))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t11013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h78 : W78 m) (h98 : W98 m) (h131 : W131 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h78)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL93 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL1245 (r386 m) (Seeds.swap_last h8) h78 h47 h0 (Seeds.swap_last h140))

theorem t11014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h65 : W65 m) (h78 : W78 m) (h98 : W98 m) (h131 : W131 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.cL140 (r386 m) (Seeds.swap_last h8) h78 (Seeds.swap_last h98) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h139 => Seeds.five21 (r536 m) h98 h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => t11013 ctx m h0 h8 h78 h98 h131 h140 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => ctx.cL973 m h0 h8 h65 h131 h142)
    (fun h143 => ctx.cL36 m h0 h8 h131 h143)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1425 ctx, L1562 ctx, L1599 ctx, L1595 ctx, L1487 ctx, L1401 ctx, L1532 ctx, L1424 ctx, L1491 ctx, L1498 ctx, L1497 ctx, L1482 ctx, L1371 ctx, L1292 ctx, L1373 ctx, t11012 ctx, t11014 ctx⟩

end SevenDirections.Checked.B141
