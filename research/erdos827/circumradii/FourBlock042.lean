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

/-! Conditional deductions for the seven-point chord proof, block 43. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B42

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL223 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W100 m → W123 m → False
  cL137 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W158 m → W181 m → False
  cL101 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W81 m → W127 m → False
  cL293 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W99 m → W126 m → False
  cL146 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W122 m → W126 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  ct3347 : ∀ m : Model G, W0 m → W7 m → W15 m → W35 m → W44 m → W68 m → W129 m → W139 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL112 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W129 m → W139 m → False
  cL116 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W125 m → W128 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  ct3418 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → W120 m → False
  ct3424 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → W121 m → W126 m → W139 m → False
  ct3425 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → W80 m → W141 m → False

theorem t3348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.ct3347 m h0 h7 h15 h35 h44 h68 h129 h139)

theorem t3349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t3348 ctx m h0 h7 h15 h44 h68 h129 h139)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L112 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  t3349 ctx m h0 h7 h44 h68 h129 h139

theorem t3350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h81 : W81 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t3350 ctx m h0 h7 h15 h81 h97 h125)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))

theorem t3352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h97 : W97 m) (h125 : W125 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t3351 ctx m h0 h7 h15 h44 h97 h125)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h97 : W97 m) (h125 : W125 m) (h128 : W128 m) : False :=
  t3352 ctx m h0 h7 h44 h97 h125 h128

theorem t3353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h47 : W47 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => Seeds.unit61 (r2094 m) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h138) (Seeds.swap_last h47) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))
    (fun h29 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t3354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t3353 ctx m h0 h7 h16 h47 h121 h131 h138)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L69 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) : False :=
  t3354 ctx m h0 h7 h47 h121 h131 h138

theorem t3355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h78 : W78 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => Seeds.five36 (r1088 m) (Seeds.swap_first h42) (Seeds.swap_last h120) h14 (Seeds.swap_last (Seeds.swap_first h63)) h71)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL29 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_last h78) (Seeds.swap_last (Seeds.swap_first h0)) h8)
    (fun h46 => ctx.cL146 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h71) (Seeds.swap_last h127) h8 h0)
    (fun h47 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t3356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => t3355 ctx m h0 h8 h14 h34 h63 h71 h78 h120 h127)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit6 (r3360 m) h83 (Seeds.swap_first h8) (Seeds.swap_first h14))

theorem t3357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t3356 ctx m h0 h8 h14 h34 h63 h71 h120 h127 h181)
    (fun h182 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))

theorem t3358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six39 (r3012 m) (Seeds.swap_last h127) (Seeds.swap_last h63) h31 (Seeds.swap_first h71) h14 (Seeds.swap_last h120))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t3357 ctx m h0 h8 h14 h34 h63 h71 h120 h127)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t3358 ctx m h0 h8 h14 h63 h71 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.five7 (r3840 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h8) h63 h124)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) (h71 : W71 m) (h127 : W127 m) : False :=
  t3359 ctx m h0 h8 h14 h63 h71 h127

theorem t3360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h25 : W25 m) (h65 : W65 m) (h80 : W80 m) (h121 : W121 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.six24 (r2526 m) h65 (Seeds.swap_last h80) (Seeds.swap_first h97) h16 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h101 => ctx.cL121 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h0) (Seeds.swap_last h80))

theorem t3361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h25 : W25 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => ctx.cL147 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h0) h78 h16)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t3360 ctx m h0 h16 h25 h65 h80 h121)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r3564 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h0))
    (fun h83 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)

theorem t3362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL103 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h121 h141)
    (fun h32 => Seeds.six64 (r362 m) h42 (Seeds.swap_first h28) h32 h16 h0 h8)
    (fun h33 => Seeds.unit66 (r1647 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t3363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit66 (r1519 m) (Seeds.swap_first h121) (Seeds.swap_last h42) (Seeds.swap_last h97) (Seeds.swap_last h65))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t3362 ctx m h0 h8 h16 h28 h42 h65 h100 h121 h141)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t3364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => ctx.cL3 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_first h78) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h42))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t3363 ctx m h0 h8 h16 h28 h42 h65 h80 h121 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r3564 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h0))
    (fun h83 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)

theorem t3365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h78 : W78 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r152 m) h66 h78)
    (fun h67 => Seeds.five32 (r1160 m) (Seeds.swap_last h158) (Seeds.swap_last h47) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.six28 (r3744 m) h8 (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h78)) h121 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h69))
    (fun h70 => ctx.cL291 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_last h65) (Seeds.swap_last h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h78 : W78 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t3365 ctx m h0 h8 h16 h28 h47 h65 h78 h121 h158 h185)
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => Seeds.six37 (r2880 m) (Seeds.swap_last h121) h47 (Seeds.swap_first h141) h78 (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t3367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h78 : W78 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.six39 (r3984 m) h65 (Seeds.swap_last h141) (Seeds.swap_last h28) h8 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t3366 ctx m h0 h8 h16 h28 h47 h65 h78 h121 h130 h141 h185)

theorem t3368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h78 : W78 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL300 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_last h47) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.five35 (r1928 m) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last h129) (Seeds.swap_last h8) (Seeds.swap_first h121) (Seeds.swap_first h28))
    (fun h130 => t3367 ctx m h0 h8 h16 h28 h47 h65 h78 h121 h130 h141)
    (fun h131 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t3369 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h80 : W80 m) (h121 : W121 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit72 (r1432 m) h159 (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h96)) h16 (Seeds.swap_last h28))
    (fun h97 => Seeds.five40 (r386 m) (Seeds.swap_last h80) (Seeds.swap_first h65) (Seeds.swap_last h97) h16 (Seeds.swap_last h121))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five32 (r3446 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t3370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL300 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_last h47) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL6 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h130 => ctx.cL293 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h0) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h131 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t3371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t3370 ctx m h0 h8 h16 h28 h47 h65 h80 h96 h121 h141 h160)
    (fun h97 => Seeds.five40 (r386 m) (Seeds.swap_last h80) (Seeds.swap_first h65) (Seeds.swap_last h97) h16 (Seeds.swap_last h121))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t3372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h159 => t3369 ctx m h0 h8 h16 h28 h65 h80 h121 h159)
    (fun h160 => t3371 ctx m h0 h8 h16 h28 h47 h65 h80 h121 h141 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t3373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => t3368 ctx m h0 h8 h16 h28 h47 h65 h78 h121 h141)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t3372 ctx m h0 h8 h16 h28 h47 h65 h80 h121 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r3564 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h0))
    (fun h83 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)

theorem t3374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t3364 ctx m h0 h8 h16 h28 h42 h65 h121 h141)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL121 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_last h44) (Seeds.swap_first h65) (Seeds.swap_last h121) h16)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t3373 ctx m h0 h8 h16 h28 h47 h65 h121 h141)

theorem t3375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3361 ctx m h0 h8 h16 h25 h65 h121 h141)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t3374 ctx m h0 h8 h16 h28 h65 h121 h141)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) : False :=
  t3375 ctx m h0 h8 h16 h65 h121 h141

theorem t3376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h100 : W100 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL16 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h157 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h81 : W81 m) (h100 : W100 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t3376 ctx m h0 h8 h17 h29 h42 h67 h81 h100 h124 h185)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL93 (r1496 m) (Seeds.swap_last (Seeds.swap_first h60)) h81 h0 h100 (Seeds.swap_first h29) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1922 m) h17 (Seeds.swap_last h81) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL49 (r384 m) (Seeds.swap_last h8) (Seeds.swap_last h60) (Seeds.swap_last h80) (Seeds.swap_first h29) h67 (Seeds.swap_first h124))
    (fun h81 => t3377 ctx m h0 h8 h17 h29 h60 h67 h81 h100 h124 h185)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1045 m) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h124))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r4034 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h182) h60)
    (fun h183 => Seeds.unit60 (r1339 m) h8 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => t3378 ctx m h0 h8 h17 h29 h60 h67 h100 h124 h185)

theorem t3380 (ctx : Inputs G) (m : Model G) (h29 : W29 m) (h33 : W33 m) (h60 : W60 m) (h68 : W68 m) (h100 : W100 m) (h124 : W124 m) (h128 : W128 m) : False :=
  branch30 m
    (fun h180 => ctx.cL286 (r1742 m) h180 (Seeds.swap_last h124) (Seeds.swap_first h60) (Seeds.swap_first h128) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r4034 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h182) h60)
    (fun h183 => ctx.cL34 (r3176 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h100) h128 (Seeds.swap_first h68))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.five2 (r1800 m) (Seeds.swap_last (Seeds.swap_first h60)) h124 h185 h68)

theorem t3381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r1233 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h68) (Seeds.swap_first h31))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t3380 ctx m h29 h33 h60 h68 h100 h124 h128)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.cL36 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) h17 h35)

theorem t3382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h68 : W68 m) (h100 : W100 m) (h124 : W124 m) (h128 : W128 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL62 (r1814 m) h81 (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h124) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h29))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3381 ctx m h0 h8 h17 h29 h60 h68 h83 h100 h124 h128)

theorem t3383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h68 : W68 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t3382 ctx m h0 h8 h17 h29 h60 h68 h100 h124 h128)
    (fun h129 => ctx.cL160 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t3384 (ctx : Inputs G) (m : Model G) (h29 : W29 m) (h60 : W60 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r4034 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h182) h60)
    (fun h183 => Seeds.six5 (r2694 m) (Seeds.swap_last (Seeds.swap_first h83)) h100 (Seeds.swap_last h124) (Seeds.swap_last h29) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h69 : W69 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL197 (r1472 m) (Seeds.swap_first h60) h69 h0 h80 (Seeds.swap_last h124) h100)
    (fun h81 => ctx.cL20 (r2654 m) h100 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3384 ctx m h29 h60 h69 h83 h100 h124)

theorem t3386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h60 : W60 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => t3379 ctx m h0 h8 h17 h29 h60 h67 h100 h124)
    (fun h68 => t3383 ctx m h0 h8 h17 h29 h60 h68 h100 h124)
    (fun h69 => t3385 ctx m h0 h8 h17 h29 h60 h69 h100 h124)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t3387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h139 : W139 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six52 (r3192 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h61) (Seeds.swap_first h29) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h32 => ctx.cL186 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last h124))
    (fun h33 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL36 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) h17 h35)

theorem t3388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h124 : W124 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.six78 (r1116 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h124) (Seeds.swap_first h0) h139 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h61) (Seeds.swap_first h42) h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h183 => t3387 ctx m h0 h8 h17 h29 h61 h66 h81 h124 h139 h158 h183)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL73 (r158 m) h66 h61 h17 (Seeds.swap_last h8) (Seeds.swap_first h185) (Seeds.swap_first h139))

theorem t3389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h124 : W124 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t3388 ctx m h0 h8 h17 h29 h42 h61 h66 h81 h100 h124 h139 h158)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.six50 (r1520 m) h0 (Seeds.swap_last h44) (Seeds.swap_first h139) (Seeds.swap_first h100) (Seeds.swap_last h124) h29 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h8))
    (fun h45 => ctx.cL20 (r1922 m) h17 (Seeds.swap_last h81) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL265 (r1946 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h81) (Seeds.swap_last h8) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h139 => t3389 ctx m h0 h8 h17 h29 h61 h66 h81 h100 h124 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3391 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => ctx.cL223 (r1946 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h83)) h124 h61 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.six19 (r2190 m) (Seeds.swap_first h138) (Seeds.swap_last h44) h29 h183 h66 h158)
    (fun h45 => Seeds.unit59 (r353 m) (Seeds.swap_first h138) (Seeds.swap_last h31) (Seeds.swap_first h45) h66 h29)
    (fun h46 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3391 ctx m h8 h17 h29 h31 h61 h66 h83 h100 h124 h138 h158 h183)
    (fun h32 => ctx.cL186 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last h124))
    (fun h33 => ctx.cL233 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h66 (Seeds.swap_first h33) (Seeds.swap_last h8) (Seeds.swap_first h138))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL36 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) h17 h35)

theorem t3393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL68 (r272 m) h61 h66 h100 h83 (Seeds.swap_first h180) (Seeds.swap_first h158))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h183 => t3392 ctx m h0 h8 h17 h29 h61 h66 h83 h100 h124 h138 h158 h183)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t3393 ctx m h0 h8 h17 h29 h61 h66 h83 h100 h124 h138 h158)
    (fun h139 => ctx.cL186 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h124) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h83) (Seeds.swap_last h17))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t3390 ctx m h0 h8 h17 h29 h61 h66 h81 h100 h124 h158)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3394 ctx m h0 h8 h17 h29 h61 h66 h83 h100 h124 h158)

theorem t3396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h100 : W100 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t3395 ctx m h0 h8 h17 h29 h61 h66 h100 h124 h158)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL49 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h69) (Seeds.swap_first h8))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t3397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => ctx.cL49 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h100 (Seeds.swap_last h0) (Seeds.swap_first h156) (Seeds.swap_last h8))
    (fun h157 => Seeds.unit80 (r2684 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h61) h157 h100)
    (fun h158 => t3396 ctx m h0 h8 h17 h29 h61 h100 h124 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => t3386 ctx m h0 h8 h17 h29 h60 h100 h124)
    (fun h61 => t3397 ctx m h0 h8 h17 h29 h61 h100 h124)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L154 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h100 : W100 m) (h124 : W124 m) : False :=
  t3398 ctx m h0 h8 h17 h29 h100 h124

theorem t3399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL137 (r2648 m) h71 (Seeds.swap_last (Seeds.swap_first h96)) h181 (Seeds.swap_first h17) (Seeds.swap_first h140) (Seeds.swap_last h8))
    (fun h97 => ctx.cL248 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h120) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h97))
    (fun h98 => Seeds.six74 (r1166 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h34) (Seeds.swap_last h140) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h99 => ctx.cL62 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h8) (Seeds.swap_first h0))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit6 (r1164 m) (Seeds.swap_last h45) (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t3400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h78 : W78 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h140) (Seeds.swap_last h78))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.six5 (r966 m) h71 h127 h44 (Seeds.swap_last h140) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h45 => t3399 ctx m h0 h8 h17 h34 h45 h63 h71 h120 h140 h181)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => t3400 ctx m h0 h8 h17 h34 h63 h71 h78 h120 h127 h140 h181)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.six26 (r3996 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h139) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h140 => t3401 ctx m h0 h8 h17 h34 h63 h71 h120 h127 h140 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => L69 ctx (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) h42 (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h17))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.six5 (r966 m) h71 h127 h44 (Seeds.swap_last h140) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h45 => Seeds.five18 (r2352 m) (Seeds.swap_last (Seeds.swap_first h127)) h71 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.six26 (r3996 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h139) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h140 => t3403 ctx m h0 h8 h17 h34 h71 h81 h127 h140 h185)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit107 (r1425 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h78)) h120 (Seeds.swap_last h34) (Seeds.swap_first h8))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL186 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_first h34) h0)
    (fun h81 => t3404 ctx m h0 h8 h17 h34 h71 h81 h120 h127 h185)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t3402 ctx m h0 h8 h17 h34 h63 h71 h120 h127 h181)
    (fun h182 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => t3405 ctx m h0 h8 h17 h34 h63 h71 h120 h127 h185)

theorem t3407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h78 : W78 m) (h120 : W120 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1361 m) h129 (Seeds.swap_first h78) (Seeds.swap_first h96))
    (fun h97 => ctx.cL248 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h120) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL165 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL282 (r3674 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h101) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h181)) h8 (Seeds.swap_first h63))

theorem t3408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h78 : W78 m) (h120 : W120 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2807 m) h120 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h78)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t3407 ctx m h0 h8 h17 h34 h44 h63 h71 h78 h120 h129 h181)
    (fun h45 => ctx.cL68 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h80 : W80 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit59 (r592 m) h120 (Seeds.swap_last h80) (Seeds.swap_first h63) (Seeds.swap_last h42) (Seeds.swap_first h71))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL68 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => t3408 ctx m h0 h8 h17 h34 h63 h71 h78 h120 h129 h181)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t3409 ctx m h0 h8 h17 h34 h63 h71 h80 h120 h129)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h97 : W97 m) (h129 : W129 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r1387 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h81)) h97)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.six21 (r38 m) h44 h71 (Seeds.swap_first h17) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h185)) h25 (Seeds.swap_first h129) (Seeds.swap_first h81))
    (fun h45 => ctx.cL68 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit72 (r1404 m) (Seeds.swap_first h25) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h63)) h139 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h140 => t3411 ctx m h0 h8 h17 h25 h34 h63 h71 h81 h97 h129 h140 h185)
    (fun h141 => ctx.cL29 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h120) (Seeds.swap_first h17) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => t3412 ctx m h0 h8 h17 h25 h34 h63 h71 h81 h97 h120 h129 h185)
    (fun h98 => Seeds.unit61 (r2078 m) h185 (Seeds.swap_last h63) h81 (Seeds.swap_last h98) (Seeds.swap_first h25))
    (fun h99 => Seeds.unit60 (r1348 m) h129 h81 h99)
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.six67 (r1118 m) (Seeds.swap_last h17) h139 (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h8) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h140 => Seeds.six56 (r2882 m) h185 h0 (Seeds.swap_first h8) (Seeds.swap_first h71) h34 (Seeds.swap_last h120) (Seeds.swap_last h140) (Seeds.swap_first h81) (Seeds.swap_first h29))
    (fun h141 => ctx.cL29 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h120) (Seeds.swap_first h17) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3413 ctx m h0 h8 h17 h25 h34 h63 h71 h81 h120 h129 h185)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL71 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h8 (Seeds.swap_first h63) h71)
    (fun h28 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h29 => t3414 ctx m h0 h8 h17 h29 h34 h71 h81 h120 h129 h185)

theorem t3416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit107 (r1425 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h78)) h120 (Seeds.swap_last h34) (Seeds.swap_first h8))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL186 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_first h34) h0)
    (fun h81 => t3415 ctx m h0 h8 h17 h34 h63 h71 h81 h120 h129 h185)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t3410 ctx m h0 h8 h17 h34 h63 h71 h120 h129 h181)
    (fun h182 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => t3416 ctx m h0 h8 h17 h34 h63 h71 h120 h129 h185)

theorem t3418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t3406 ctx m h0 h8 h17 h34 h63 h71 h120 h127)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t3417 ctx m h0 h8 h17 h34 h63 h71 h120 h129)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t3419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit6 (r1112 m) h139 h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.five35 (r3990 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h81) h8)
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL158 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h139) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t3420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit60 (r2801 m) h126 (Seeds.swap_first h42) (Seeds.swap_first h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six66 (r1088 m) (Seeds.swap_last h139) h126 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_first h42) (Seeds.swap_last h80))
    (fun h81 => t3419 ctx m h0 h8 h17 h34 h42 h63 h71 h81 h121 h126 h139)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL312 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_first h63) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h81))
    (fun h97 => ctx.cL289 (r554 m) (Seeds.swap_last h44) (Seeds.swap_last h97) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h121))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL117 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h8) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six25 (r2478 m) h182 (Seeds.swap_last h81) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h71) (Seeds.swap_last h17))

theorem t3422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit6 (r1112 m) h139 h126 (Seeds.swap_first h181))
    (fun h182 => t3421 ctx m h0 h8 h17 h34 h44 h63 h71 h81 h121 h126 h182)
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL101 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h81) (Seeds.swap_first h185) h121 (Seeds.swap_first h44))

theorem t3423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit66 (r2209 m) h126 h78 (Seeds.swap_last h44) (Seeds.swap_last h34))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t3422 ctx m h0 h8 h17 h34 h44 h63 h71 h81 h121 h126 h139)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => t3420 ctx m h0 h8 h17 h34 h42 h63 h71 h121 h126 h139)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t3423 ctx m h0 h8 h17 h34 h44 h63 h71 h121 h126 h139)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h80 : W80 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.five36 (r4010 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h141) (Seeds.swap_last h0) (Seeds.swap_last h8))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL186 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_first h34) h0)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L112 ctx, L116 ctx, L69 ctx, L288 ctx, L290 ctx, L154 ctx, t3418 ctx, t3424 ctx, t3425 ctx⟩

end SevenDirections.Checked.B42
