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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 77. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B76

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL301 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W82 m → W121 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL170 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W71 m → W126 m → False
  cL83 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W130 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL279 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W98 m → W125 m → False
  cL67 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W120 m → W130 m → W159 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL149 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W47 m → W64 m → W130 m → False
  cL106 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W130 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL598 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W127 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL710 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W101 m → W157 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL325 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W159 m → False
  cL538 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W79 m → W185 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL681 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W158 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL503 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W127 m → W185 m → False
  cL348 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W80 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL416 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → W183 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL492 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W64 m → W160 m → False
  cL370 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W121 m → False
  cL513 : ∀ m : Model G, W0 m → W7 m → W16 m → W124 m → W126 m → W180 m → False
  cL527 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W67 m → W125 m → False
  cL636 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W127 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL683 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W80 m → W125 m → False
  cL616 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W127 m → False
  cL610 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W143 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL359 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → W160 m → False
  cL462 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → W130 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL594 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W71 m → W127 m → False
  cL411 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W71 m → W182 m → False
  cL483 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W83 m → W159 m → False
  cL688 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W83 m → W180 m → False
  cL689 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W83 m → W182 m → False
  cL401 : ∀ m : Model G, W0 m → W7 m → W26 m → W67 m → W125 m → W184 m → False
  cL326 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W101 m → W120 m → False
  ct6092 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W65 m → W70 m → W100 m → W121 m → W161 m → False

theorem t6018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.six11 (r2930 m) (Seeds.swap_last h0) h66 h138 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h7))
    (fun h67 => Seeds.six62 (r2964 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) h47 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h64) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL448 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit60 (r1405 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => Seeds.five2 (r3648 m) (Seeds.swap_first h71) (Seeds.swap_first h14) (Seeds.swap_last h79) (Seeds.swap_last h183))

theorem t6019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL598 (r1850 m) (Seeds.swap_last h64) h180 (Seeds.swap_first h138) h0 (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL681 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h47 (Seeds.swap_last h182))
    (fun h183 => t6018 ctx m h0 h7 h14 h26 h47 h64 h79 h121 h130 h138 h183)
    (fun h184 => ctx.cL16 (r902 m) h138 h121 (Seeds.swap_first h184) (Seeds.swap_first h79))
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t6020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL637 m h0 h7 h26 h47 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL67 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h64) h138 (Seeds.swap_first h7) (Seeds.swap_last h47))
    (fun h130 => t6019 ctx m h0 h7 h14 h26 h47 h64 h79 h121 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t6020 ctx m h0 h7 h14 h26 h47 h64 h79 h121 h138)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL173 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h138) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t6022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6021 ctx m h0 h7 h14 h26 h47 h64 h79 h138)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL83 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 (Seeds.swap_last h14) (Seeds.swap_first h138) h47)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t6023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6022 ctx m h0 h7 h14 h26 h47 h64 h138)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit61 (r2094 m) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h138) (Seeds.swap_last h47) (Seeds.swap_last h26))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h138 : W138 m) : False :=
  t6023 ctx m h0 h7 h26 h47 h64 h138

theorem t6024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h80 : W80 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL251 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) h47 (Seeds.swap_last h80) (Seeds.swap_first h125))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL225 m h0 h7 h26 h47 h63 h80)
    (fun h64 => ctx.cL312 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h80) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h80 : W80 m) (h125 : W125 m) : False :=
  t6024 ctx m h0 h7 h26 h47 h80 h125

theorem t6025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL301 (r852 m) h15 (Seeds.swap_first h0) h127 h139 h26 h70)
    (fun h140 => ctx.cL170 (r872 m) h120 h127 (Seeds.swap_first h0) h140 (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h63))
    (fun h141 => ctx.cL348 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h141 h127 h63)
    (fun h142 => ctx.cL89 (r872 m) h120 h127 h142 (Seeds.swap_first h26) h183)
    (fun h143 => ctx.cL20 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127))

theorem t6026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL645 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_last h70) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t6025 ctx m h0 h7 h15 h26 h63 h70 h120 h127 h183)
    (fun h184 => ctx.cL671 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) h184 (Seeds.swap_last h63))
    (fun h185 => ctx.cL82 m h0 h7 h26 h63 h127 h185)

theorem t6027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h99 : W99 m) (h125 : W125 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit72 (r1398 m) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h63) h157 (Seeds.swap_first h0))
    (fun h158 => ctx.cL714 (r2724 m) (Seeds.swap_last h184) (Seeds.swap_last h99) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL637 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 h125 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h15))
    (fun h161 => ctx.cL416 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h70 (Seeds.swap_last (Seeds.swap_first h125)) h161)

theorem t6028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five36 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h15) (Seeds.swap_last h184) (Seeds.swap_first h127))
    (fun h99 => t6027 ctx m h0 h7 h15 h26 h63 h70 h99 h125 h127 h184)
    (fun h100 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r1688 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t6029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6028 ctx m h0 h7 h15 h26 h31 h63 h70 h125 h127 h184)
    (fun h32 => Seeds.five7 (r3960 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h26) (Seeds.swap_first h63) h125)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.six6 (r1490 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h35) h70 h63 h0 h26 h127)

theorem t6030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL645 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_last h70) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t6029 ctx m h0 h7 h15 h26 h63 h70 h125 h127 h184)
    (fun h185 => ctx.cL82 m h0 h7 h26 h63 h127 h185)

theorem t6031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t6026 ctx m h0 h7 h15 h26 h63 h70 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t6030 ctx m h0 h7 h15 h26 h63 h70 h125 h127)

theorem t6032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h127 : W127 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL165 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h7) (Seeds.swap_last h26))
    (fun h15 => t6031 ctx m h0 h7 h15 h26 h63 h70 h127)
    (fun h16 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h127 : W127 m) : False :=
  t6032 ctx m h0 h7 h26 h63 h70 h127

theorem t6033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.five21 (r3398 m) h143 (Seeds.swap_last h120) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => L616 ctx m h0 h7 h26 h63 h70 h127)
    (fun h71 => ctx.cL47 (r368 m) h26 h42 (Seeds.swap_last h7) h71 (Seeds.swap_first h159))

theorem t6034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => ctx.cL439 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h34) (Seeds.swap_first h143))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t6033 ctx m h0 h7 h26 h34 h42 h63 h120 h127 h143 h159)
    (fun h160 => ctx.cL298 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_first h26) (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t6034 ctx m h0 h7 h26 h34 h42 h63 h120 h127 h143)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => ctx.cL513 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h34 (Seeds.swap_last h0) (Seeds.swap_last h127))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL637 m h0 h7 h26 h47 h127)

theorem t6036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit107 (r3577 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_first h26) h143 (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => L616 ctx m h0 h7 h26 h63 h70 h127)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t6037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t6035 ctx m h0 h7 h26 h34 h63 h120 h127 h143)
    (fun h35 => t6036 ctx m h0 h7 h26 h35 h63 h127 h143)

theorem t6038 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => t6037 ctx m h0 h7 h26 h63 h120 h127 h143)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL11 (r2318 m) (Seeds.swap_first h127) h125 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h143))

theorem L610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h127 : W127 m) (h143 : W143 m) : False :=
  t6038 ctx m h0 h7 h26 h63 h127 h143

theorem t6039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) : False :=
  branch26 m
    (fun h156 => ctx.cL396 (r126 m) h7 h0 (Seeds.swap_first h15) h64 h31 h156)
    (fun h157 => ctx.cL149 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h68) h100 h64 h15 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t6040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL235 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h44 h64)
    (fun h45 => Seeds.unit60 (r2827 m) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => ctx.cL342 (r3656 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h100) (Seeds.swap_first h46) (Seeds.swap_last h26))
    (fun h47 => ctx.cL527 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h64)))

theorem t6041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t6040 ctx m h0 h7 h15 h26 h33 h64 h68 h100 h128 h182)
    (fun h183 => Seeds.five13 (r134 m) h7 h68 h64 (Seeds.swap_first h100) (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL20 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) h185 h68)

theorem t6042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6039 ctx m h0 h7 h15 h26 h31 h64 h68 h100)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t6041 ctx m h0 h7 h15 h26 h33 h64 h68 h100 h128)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t6043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) : False :=
  branch20 m
    (fun h120 => ctx.cL416 (r534 m) (Seeds.swap_last h68) (Seeds.swap_last h31) (Seeds.swap_first h100) (Seeds.swap_last h42) h64 (Seeds.swap_first h120))
    (fun h121 => Seeds.unit111 (r1422 m) (Seeds.swap_last (Seeds.swap_first h42)) h26 (Seeds.swap_first h100) h121 (Seeds.swap_last (Seeds.swap_first h17)) h64)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six49 (r3782 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h100)) h125 (Seeds.swap_last (Seeds.swap_first h42)))

theorem t6044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6043 ctx m h0 h7 h17 h26 h31 h42 h64 h68 h100)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => ctx.cL123 (r1254 m) (Seeds.swap_last h128) (Seeds.swap_last h33) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h42)) h26 (Seeds.swap_first h100))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t6045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) : False :=
  branch26 m
    (fun h156 => ctx.cL365 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h128) (Seeds.swap_first h68) (Seeds.swap_last h156) h64)
    (fun h157 => t6044 ctx m h0 h7 h17 h26 h42 h64 h68 h100 h128 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.six49 (r1616 m) (Seeds.swap_last h100) (Seeds.swap_first h42) (Seeds.swap_last h17) (Seeds.swap_last h64) (Seeds.swap_first h159) (Seeds.swap_first h0))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t6046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) : False :=
  branch7 m
    (fun h42 => t6045 ctx m h0 h7 h17 h26 h42 h64 h68 h100 h128)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL143 (r722 m) (Seeds.swap_first h0) (Seeds.swap_last h17) h45 h64 h100)
    (fun h46 => ctx.cL342 (r3656 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h100) (Seeds.swap_first h46) (Seeds.swap_last h26))
    (fun h47 => Seeds.five2 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h26) h47 h17)

theorem t6047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t6042 ctx m h0 h7 h15 h26 h64 h68 h100 h128)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => t6046 ctx m h0 h7 h17 h26 h64 h68 h100 h128)

theorem t6048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t6047 ctx m h0 h7 h26 h64 h68 h100 h128)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) : False :=
  t6048 ctx m h0 h7 h26 h64 h68 h100

theorem t6049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.six72 (r170 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h7) h79 h42 h141 h64 h26)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL232 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_last h64) (Seeds.swap_first h7))
    (fun h130 => ctx.cL106 m h0 h7 h14 h26 h33 h42 h130 h141)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t6050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL538 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h31 h160)
    (fun h32 => ctx.cL14 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => t6049 ctx m h0 h7 h14 h26 h33 h42 h64 h79 h121 h141 h160)
    (fun h34 => Seeds.unit82 (r4716 m) h7 h14 (Seeds.swap_first h42) (Seeds.swap_first h141) (Seeds.swap_first h79) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t6051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6050 ctx m h0 h7 h14 h26 h42 h64 h79 h121 h141 h160)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL503 (r126 m) h7 h0 (Seeds.swap_last h14) h82 h141 h160)
    (fun h83 => ctx.cL492 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) h141 h0 (Seeds.swap_last h160))

theorem t6052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h128 : W128 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL134 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h160))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.five13 (r1224 m) h128 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h160) h26 (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL231 (r368 m) h26 h42 (Seeds.swap_last h7) h101 (Seeds.swap_first h64) (Seeds.swap_last h160))

theorem t6053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.six72 (r170 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h7) h79 h42 h141 h64 h26)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => t6052 ctx m h0 h7 h26 h42 h64 h128 h160)
    (fun h129 => ctx.cL232 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_last h64) (Seeds.swap_first h7))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t6054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL650 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h160 h141 (Seeds.swap_first h66))
    (fun h67 => ctx.cL175 (r276 m) h67 (Seeds.swap_last h0) h64 (Seeds.swap_last h26) h80 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL404 (r368 m) h26 h42 (Seeds.swap_first h64) (Seeds.swap_first h69) (Seeds.swap_last h160))
    (fun h70 => ctx.cL62 (r62 m) h42 h26 (Seeds.swap_last h0) (Seeds.swap_first h70) (Seeds.swap_first h160) (Seeds.swap_last h121))
    (fun h71 => ctx.cL154 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h42))

theorem t6055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6053 ctx m h0 h7 h17 h26 h42 h64 h79 h121 h141 h160)
    (fun h80 => t6054 ctx m h0 h7 h26 h42 h64 h80 h121 h141 h160)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL492 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) h141 h0 (Seeds.swap_last h160))

theorem t6056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6051 ctx m h0 h7 h14 h26 h42 h64 h121 h141 h160)
    (fun h15 => ctx.cL347 (r722 m) (Seeds.swap_first h0) h15 h26 h160 h64)
    (fun h16 => ctx.cL492 m h0 h7 h16 h42 h64 h160)
    (fun h17 => t6055 ctx m h0 h7 h17 h26 h42 h64 h121 h141 h160)

theorem t6057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL650 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h160 h141 (Seeds.swap_first h66))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => ctx.cL103 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h70 => ctx.cL548 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_first h79) (Seeds.swap_last h160) h70 h0)
    (fun h71 => ctx.cL243 (r252 m) h31 (Seeds.swap_last h0) h71 h45 h141)

theorem t6058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6057 ctx m h0 h7 h26 h31 h45 h64 h79 h98 h121 h141 h160)
    (fun h32 => ctx.cL14 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => ctx.cL329 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h98) h33)
    (fun h34 => Seeds.six24 (r1806 m) h64 (Seeds.swap_last h98) (Seeds.swap_first h79) h34 h0 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t6059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL134 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h160))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t6058 ctx m h0 h7 h26 h45 h64 h79 h98 h121 h141 h160)
    (fun h99 => ctx.cL452 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h99) (Seeds.swap_last h160) (Seeds.swap_first h141))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL365 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h160)) h0)

theorem t6060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h101 : W101 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL154 (r1880 m) (Seeds.swap_last h141) h180 (Seeds.swap_first h80) h121 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL182 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h121 (Seeds.swap_last h182) (Seeds.swap_last h160))
    (fun h183 => ctx.cL29 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h80 (Seeds.swap_first h183) h26 h101)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL184 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h121 h185 (Seeds.swap_last h160))

theorem t6061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL134 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h160))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL452 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h99) (Seeds.swap_last h160) (Seeds.swap_first h141))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t6060 ctx m h0 h7 h26 h64 h80 h101 h121 h141 h160)

theorem t6062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6059 ctx m h0 h7 h26 h45 h64 h79 h121 h141 h160)
    (fun h80 => t6061 ctx m h0 h7 h26 h45 h64 h80 h121 h141 h160)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL704 (r126 m) h7 h0 h82 h45 h160)
    (fun h83 => ctx.cL492 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) h141 h0 (Seeds.swap_last h160))

theorem t6063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t6056 ctx m h0 h7 h26 h42 h64 h121 h141 h160)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL36 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t6062 ctx m h0 h7 h26 h45 h64 h121 h141 h160)
    (fun h46 => ctx.cL243 (r126 m) h7 h0 h64 h46 h160)
    (fun h47 => ctx.cL650 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h47))

theorem t6064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => ctx.cL244 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h121 (Seeds.swap_first h138) (Seeds.swap_last h160))
    (fun h139 => ctx.cL107 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h121 (Seeds.swap_first h139) (Seeds.swap_last h160))
    (fun h140 => Seeds.unit6 (r2672 m) h160 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h141 => t6063 ctx m h0 h7 h26 h64 h121 h141 h160)
    (fun h142 => ctx.cL20 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 h142)
    (fun h143 => ctx.cL243 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h143) (Seeds.swap_last h160))

theorem L359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h121 : W121 m) (h160 : W160 m) : False :=
  t6064 ctx m h0 h7 h26 h64 h121 h160

theorem t6065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r1950 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h180) (Seeds.swap_first h0) (Seeds.swap_last h125) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL121 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h130))
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t6066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h15 => t6065 ctx m h0 h7 h15 h26 h64 h125 h130)
    (fun h16 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h130 : W130 m) : False :=
  t6066 ctx m h0 h7 h26 h64 h125 h130

theorem t6067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h100 => L511 ctx m h0 h7 h26 h64 h68 h100)
    (fun h101 => ctx.cL573 (r722 m) (Seeds.swap_first h0) h128 h64 (Seeds.swap_first h101))

theorem t6068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t6067 ctx m h0 h7 h26 h64 h68 h128 h180)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem L350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h128 : W128 m) (h180 : W180 m) : False :=
  t6068 ctx m h0 h7 h26 h64 h128 h180

theorem t6069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL547 m h0 h7 h26 h44 h71)
    (fun h45 => ctx.cL585 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h96 (Seeds.swap_last h0) h71)
    (fun h46 => ctx.cL636 m h0 h7 h26 h46 h65 h127)
    (fun h47 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t6070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => t6069 ctx m h0 h7 h26 h65 h71 h96 h127)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL370 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h98) h83 (Seeds.swap_last h120) (Seeds.swap_last h0))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r3444 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t6071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL12 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_first h79) h71)
    (fun h80 => ctx.cL14 (r170 m) (Seeds.swap_last h7) h80 (Seeds.swap_first h65) (Seeds.swap_first h71))
    (fun h81 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h82 => ctx.cL20 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h83 => t6070 ctx m h0 h7 h26 h65 h71 h83 h120 h127)

theorem t6072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t6071 ctx m h0 h7 h26 h65 h71 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h127 : W127 m) : False :=
  t6072 ctx m h0 h7 h26 h65 h71 h127

theorem t6073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h96 : W96 m) (h120 : W120 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL325 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h71 h65 (Seeds.swap_first h182))
    (fun h32 => ctx.cL210 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_last h32) h71)
    (fun h33 => ctx.cL710 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_first h33) h65 (Seeds.swap_first h120) (Seeds.swap_last h7))
    (fun h34 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t6074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL247 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h158 => ctx.cL20 (r1016 m) (Seeds.swap_last h121) h158 h182)
    (fun h159 => Seeds.six17 (r3686 m) (Seeds.swap_first h71) (Seeds.swap_last h0) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h160 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h161 => ctx.cL465 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h161) (Seeds.swap_first h139) h71)

theorem t6075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL325 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h71 h65 (Seeds.swap_first h182))
    (fun h32 => ctx.cL210 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_last h32) h71)
    (fun h33 => t6074 ctx m h0 h7 h26 h33 h46 h65 h71 h83 h121 h139 h182)
    (fun h34 => Seeds.five21 (r3780 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h182) (Seeds.swap_last h121) h7)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t6076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL547 m h0 h7 h26 h44 h71)
    (fun h45 => ctx.cL585 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h96 (Seeds.swap_last h0) h71)
    (fun h46 => t6075 ctx m h0 h7 h26 h46 h65 h71 h83 h96 h121 h139 h182)
    (fun h47 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t6077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t6076 ctx m h0 h7 h26 h65 h71 h83 h96 h121 h139 h182)
    (fun h140 => ctx.cL20 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h140) (Seeds.swap_first h121))
    (fun h141 => Seeds.five35 (r3000 m) (Seeds.swap_first h26) (Seeds.swap_first h141) h96 (Seeds.swap_last h182) h71)
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => Seeds.unit60 (r1393 m) h143 (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t6078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => t6073 ctx m h0 h7 h26 h65 h71 h96 h120 h182)
    (fun h121 => t6077 ctx m h0 h7 h26 h65 h71 h83 h96 h121 h182)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL12 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_first h79) h71)
    (fun h80 => ctx.cL14 (r170 m) (Seeds.swap_last h7) h80 (Seeds.swap_first h65) (Seeds.swap_first h71))
    (fun h81 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h82 => ctx.cL20 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h83 => t6078 ctx m h0 h7 h26 h65 h71 h83 h96 h182)

theorem t6080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t6079 ctx m h0 h7 h26 h65 h71 h96 h182)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r3444 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem L411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h182 : W182 m) : False :=
  t6080 ctx m h0 h7 h26 h65 h71 h182

theorem t6081 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL237 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h7) h83 h14 (Seeds.swap_last h130))
    (fun h15 => ctx.cL404 (r722 m) (Seeds.swap_first h0) h15 h26 h159 h71)
    (fun h16 => ctx.cL36 (r722 m) (Seeds.swap_first h0) h16 h65 (Seeds.swap_first h83))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t6082 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL12 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h126))
    (fun h127 => L594 ctx m h0 h7 h26 h65 h71 h127)
    (fun h128 => ctx.cL573 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) h65 (Seeds.swap_first h83))
    (fun h129 => ctx.cL484 (r2478 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h65) (Seeds.swap_last h159))
    (fun h130 => t6081 ctx m h0 h7 h26 h65 h71 h83 h130 h159)
    (fun h131 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t6083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL592 (r2690 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h159) (Seeds.swap_last h0) (Seeds.swap_last h26))
    (fun h181 => t6082 ctx m h0 h7 h26 h65 h71 h83 h159 h181)
    (fun h182 => L411 ctx m h0 h7 h26 h65 h71 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6084 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h83 : W83 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL74 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) h83 (Seeds.swap_last h0) h66)
    (fun h67 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))
    (fun h68 => ctx.cL15 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65 h0)
    (fun h69 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h70 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))
    (fun h71 => t6083 ctx m h0 h7 h26 h65 h71 h83 h159)

theorem L483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h83 : W83 m) (h159 : W159 m) : False :=
  t6084 ctx m h0 h7 h26 h65 h83 h159

theorem t6085 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h83 : W83 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL165 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h26)) h0)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h83 : W83 m) (h180 : W180 m) : False :=
  t6085 ctx m h0 h7 h26 h65 h83 h180

theorem t6086 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h83 : W83 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL74 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) h83 (Seeds.swap_last h0) h66)
    (fun h67 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))
    (fun h68 => ctx.cL15 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65 h0)
    (fun h69 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h70 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))
    (fun h71 => L411 ctx m h0 h7 h26 h65 h71 h182)

theorem L689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h83 : W83 m) (h182 : W182 m) : False :=
  t6086 ctx m h0 h7 h26 h65 h83 h182

theorem t6087 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit6 (r326 m) (Seeds.swap_last h67) (Seeds.swap_last h80) (Seeds.swap_last h184))
    (fun h81 => ctx.cL73 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h125)) h184)
    (fun h82 => Seeds.unit6 (r2690 m) h184 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => ctx.cL568 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h67) (Seeds.swap_last h83))

theorem t6088 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL494 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h64) (Seeds.swap_last h67) (Seeds.swap_first h125))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL527 m h0 h7 h26 h44 h67 h125)
    (fun h45 => ctx.cL278 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => ctx.cL302 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h47 => ctx.cL279 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t6089 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t6087 ctx m h0 h7 h26 h63 h67 h125 h184)
    (fun h64 => t6088 ctx m h0 h7 h26 h64 h67 h125 h184)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  t6089 ctx m h0 h7 h26 h67 h125 h184

theorem L326 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h101 : W101 m) (h120 : W120 m) : False :=
  Seeds.six26 (r1574 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h68 (Seeds.swap_first h101) h26

theorem t6090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h100 : W100 m) (h121 : W121 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit60 (r2813 m) h181 (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit60 (r2066 m) h121 h46 h100)
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t6091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h100 : W100 m) (h121 : W121 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t6090 ctx m h0 h7 h15 h26 h32 h65 h70 h100 h121 h181)
    (fun h16 => Seeds.six26 (r804 m) h32 (Seeds.swap_first h0) h16 (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h70))
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t6092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h100 : W100 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL238 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_first h121) h0 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h181 => t6091 ctx m h0 h7 h26 h32 h65 h70 h100 h121 h161 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L460 ctx, L683 ctx, L616 ctx, L610 ctx, L511 ctx, L359 ctx, L462 ctx, L350 ctx, L594 ctx, L411 ctx, L483 ctx, L688 ctx, L689 ctx, L401 ctx, L326 ctx, t6092 ctx⟩

end SevenDirections.Checked.B76
