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
import FourLabels41
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 87. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B86

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL293 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W99 m → W126 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL196 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W141 m → W156 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL169 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → W130 m → W140 m → False
  cL106 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W130 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL686 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W120 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL503 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W127 m → W185 m → False
  cL380 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W122 m → W129 m → False
  cL348 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W80 m → False
  cL334 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W181 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL354 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W98 m → W120 m → False
  cL426 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W47 m → W141 m → False
  cL449 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W96 m → W141 m → False
  cL700 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W83 m → W125 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL616 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W127 m → False
  cL359 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → W160 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL411 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W71 m → W182 m → False
  cL708 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W100 m → W121 m → False
  cL390 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W182 m → False
  cL524 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W130 m → False
  cL679 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W158 m → W182 m → False
  cL711 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W82 m → W161 m → False
  cL653 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W158 m → W185 m → False
  cL314 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W99 m → W120 m → False
  cL647 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W71 m → W126 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL693 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W70 m → W83 m → False
  cL339 : ∀ m : Model G, W0 m → W7 m → W100 m → W124 m → W157 m → W182 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL403 : ∀ m : Model G, W0 m → W8 m → W32 m → W65 m → W101 m → W126 m → False
  ct6784 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W123 m → W130 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL515 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W156 m → False
  cL374 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W121 m → W160 m → False
  cL436 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W157 m → False
  cL476 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W71 m → W126 m → False
  cL692 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W121 m → W141 m → False
  cL474 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W64 m → W120 m → False
  cL384 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W64 m → W130 m → False
  cL649 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W70 m → W120 m → False
  cL397 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W120 m → W140 m → False
  cL385 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W66 m → W120 m → False
  cL392 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W83 m → W184 m → False
  cL372 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W121 m → W158 m → False
  cL433 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W42 m → W181 m → False
  cL662 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W42 m → W97 m → False
  ct6859 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W43 m → W66 m → W130 m → False
  ct6860 : ∀ m : Model G, W0 m → W7 m → W27 m → W35 m → W43 m → W82 m → W101 m → False

theorem t6785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => ctx.cL399 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) (Seeds.swap_first h126) h156)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.ct6784 m h0 h7 h14 h25 h45 h65 h123 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => t6785 ctx m h0 h7 h14 h25 h45 h65 h123 h156)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h156 : W156 m) : False :=
  t6786 ctx m h0 h7 h14 h25 h45 h65 h156

theorem t6787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL568 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h31 h130)
    (fun h64 => ctx.cL359 m h0 h7 h26 h64 h121 h160)
    (fun h65 => ctx.cL439 m h0 h7 h14 h26 h31 h65)

theorem t6788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL693 (r878 m) h126 h121 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_first h31) (Seeds.swap_first h26))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t6787 ctx m h0 h7 h14 h26 h31 h121 h130 h160)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h121 : W121 m) (h160 : W160 m) : False :=
  t6788 ctx m h0 h7 h14 h26 h31 h121 h160

theorem t6789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL8 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_first h42) (Seeds.swap_first h141) (Seeds.swap_first h129))
    (fun h130 => ctx.cL106 m h0 h7 h14 h26 h33 h42 h130 h141)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h141 => t6789 ctx m h0 h7 h14 h26 h33 h42 h141 h157)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h157 : W157 m) : False :=
  t6790 ctx m h0 h7 h14 h26 h33 h42 h157

theorem t6791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h71 : W71 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five24 (r1008 m) (Seeds.swap_last h121) h139 h14 h71 (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL686 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 (Seeds.swap_last h71) h26)
    (fun h83 => ctx.cL20 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h83) (Seeds.swap_last h71))

theorem t6792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => ctx.cL286 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) (Seeds.swap_first h126) h180)
    (fun h181 => ctx.cL380 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_first h7) h181 (Seeds.swap_last h71))
    (fun h182 => ctx.cL411 m h0 h7 h26 h65 h71 h182)
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL700 (r878 m) h126 h121 h139 (Seeds.swap_first h14) (Seeds.swap_first h26) (Seeds.swap_first h185))

theorem t6793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL624 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h126)) h63 h26)
    (fun h64 => t6791 ctx m h0 h7 h14 h26 h64 h71 h121 h139)
    (fun h65 => t6792 ctx m h0 h7 h14 h26 h33 h65 h71 h121 h126 h139)

theorem t6794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL524 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h65) (Seeds.swap_first h141) (Seeds.swap_first h160))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL203 m h0 h7 h14 h33 h45 h126)
    (fun h46 => Seeds.six62 (r2484 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h47 => ctx.cL650 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t6795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL624 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h126)) h63 h26)
    (fun h64 => ctx.cL359 m h0 h7 h26 h64 h121 h160)
    (fun h65 => t6794 ctx m h0 h7 h14 h26 h33 h65 h71 h121 h126 h141 h160)

theorem t6796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h158 => ctx.cL333 (r2 m) h0 h14 h71 h141 h158)
    (fun h159 => Seeds.unit52 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) h126 (Seeds.swap_first h141))
    (fun h160 => t6795 ctx m h0 h7 h14 h26 h33 h71 h121 h126 h141 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t6793 ctx m h0 h7 h14 h26 h33 h71 h121 h126 h139)
    (fun h140 => Seeds.unit60 (r663 m) h71 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => t6796 ctx m h0 h7 h14 h26 h33 h71 h121 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL105 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h126 h125 h71 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL624 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h126)) h63 h26)
    (fun h64 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => ctx.cL197 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 h120 h71)
    (fun h121 => t6797 ctx m h0 h7 h14 h26 h33 h71 h121 h126)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t6798 ctx m h0 h7 h14 h26 h33 h71 h125 h126)

theorem L476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h126 : W126 m) : False :=
  t6799 ctx m h0 h7 h14 h26 h33 h71 h126

theorem t6800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.six21 (r2480 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h98) (Seeds.swap_last h45) h184 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h185 => ctx.cL84 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_first h79) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t6801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL449 m h0 h7 h26 h34 h96 h141)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t6800 ctx m h0 h7 h14 h26 h34 h45 h79 h98 h121 h141 h159)
    (fun h99 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h100 => ctx.cL390 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) (Seeds.swap_first h100) h141 (Seeds.swap_first h159))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t6802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t6801 ctx m h0 h7 h14 h26 h34 h45 h79 h121 h141 h159)
    (fun h160 => ctx.cL196 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_first h160) h26 h7 h121)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit82 (r4716 m) h7 h14 (Seeds.swap_first h42) (Seeds.swap_first h141) (Seeds.swap_first h79) (Seeds.swap_last h34))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t6802 ctx m h0 h7 h14 h26 h34 h45 h79 h121 h141)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL426 m h0 h7 h26 h34 h47 h141)

theorem t6804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL455 (r3924 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h121) h0)
    (fun h183 => ctx.cL289 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h26 (Seeds.swap_first h129) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL679 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h141) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6804 ctx m h0 h7 h14 h26 h34 h42 h66 h83 h121 h129 h141)
    (fun h130 => ctx.cL177 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 h130 (Seeds.swap_first h26) h34)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => t6805 ctx m h0 h7 h14 h26 h34 h42 h66 h83 h121 h141)
    (fun h67 => Seeds.six35 (r2654 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h83) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h0) (Seeds.swap_last h26))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t6807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h69 : W69 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL46 (r878 m) h126 h121 (Seeds.swap_first h0) h141 (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h69))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cL177 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 h130 (Seeds.swap_first h26) h34)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.six14 (r36 m) h141 h66 (Seeds.swap_first h83) h26 h64 h7 h14)
    (fun h67 => Seeds.six35 (r2654 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h83) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h0) (Seeds.swap_last h26))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t6807 ctx m h0 h7 h14 h26 h34 h42 h69 h121 h141)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL20 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h83) (Seeds.swap_last h71))

theorem t6809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t6806 ctx m h0 h7 h14 h26 h34 h42 h63 h83 h121 h141)
    (fun h64 => t6808 ctx m h0 h7 h14 h26 h34 h42 h64 h83 h121 h141)
    (fun h65 => ctx.cL246 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h42))

theorem t6810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h83 : W83 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL625 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h98) (Seeds.swap_last h45))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.six21 (r2480 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h98) (Seeds.swap_last h45) h184 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL449 m h0 h7 h26 h34 h96 h141)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t6810 ctx m h0 h7 h14 h26 h34 h45 h83 h98 h121 h129 h141 h159)
    (fun h99 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h100 => Seeds.unit61 (r3540 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h159) (Seeds.swap_last h34) h0)
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t6812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL14 (r1248 m) (Seeds.swap_last h34) (Seeds.swap_last h126) h159 h141)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6811 ctx m h0 h7 h14 h26 h34 h45 h83 h121 h129 h141 h159)
    (fun h130 => ctx.cL177 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 h130 (Seeds.swap_first h26) h34)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t6812 ctx m h0 h7 h14 h26 h34 h45 h83 h121 h141 h159)
    (fun h160 => ctx.cL196 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_first h160) h26 h7 h121)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h83 : W83 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t6809 ctx m h0 h7 h14 h26 h34 h42 h83 h121 h141)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t6813 ctx m h0 h7 h14 h26 h34 h45 h83 h121 h141)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL426 m h0 h7 h26 h34 h47 h141)

theorem t6815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6803 ctx m h0 h7 h14 h26 h34 h79 h121 h141)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6814 ctx m h0 h7 h14 h26 h34 h83 h121 h141)

theorem L692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h121 : W121 m) (h141 : W141 m) : False :=
  t6815 ctx m h0 h7 h14 h26 h34 h121 h141

theorem t6816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL296 m h0 h7 h26 h46 h64 h156)
    (fun h157 => Seeds.six28 (r3060 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h157) (Seeds.swap_first h96))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL165 (r2600 m) (Seeds.swap_last h159) (Seeds.swap_last h184) h120 (Seeds.swap_last h83) (Seeds.swap_first h14))
    (fun h160 => ctx.cL243 (r126 m) h7 h0 h64 h46 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h120 : W120 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => t6817 ctx m h0 h7 h14 h26 h46 h64 h83 h96 h120 h130 h184)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL121 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit100 (r3719 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h26))
    (fun h100 => ctx.cL74 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h100) h7 h26)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL403 (r24 m) (Seeds.swap_last h0) h26 h14 h64 h83 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL592 (r1718 m) h129 (Seeds.swap_first h120) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h130 => t6818 ctx m h0 h7 h14 h26 h46 h64 h83 h120 h130 h184)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6816 ctx m h0 h7 h14 h46 h79 h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t6819 ctx m h0 h7 h14 h26 h46 h64 h83 h120 h184)

theorem t6821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h120 : W120 m) : False :=
  branch30 m
    (fun h180 => ctx.cL300 (r126 m) h7 h0 (Seeds.swap_last h14) h64 (Seeds.swap_last (Seeds.swap_first h120)) h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h183 => ctx.cL331 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h0) (Seeds.swap_last h120))
    (fun h184 => t6820 ctx m h0 h7 h14 h26 h46 h64 h120 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem L474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h120 : W120 m) : False :=
  t6821 ctx m h0 h7 h14 h26 h46 h64 h120

theorem t6822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => ctx.cL460 m h0 h7 h26 h47 h64 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL350 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h121) (Seeds.swap_first h64))
    (fun h141 => Seeds.six25 (r1806 m) (Seeds.swap_first h79) h47 h141 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => Seeds.five32 (r566 m) (Seeds.swap_last h79) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => t6822 ctx m h0 h7 h14 h26 h47 h64 h79 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 m h0 h7 h14 h26 h64 h125)

theorem t6824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six1 (r1560 m) h98 (Seeds.swap_last h47) (Seeds.swap_first h7) h130 h64 h82)
    (fun h99 => ctx.cL503 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h100 => ctx.cL20 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t6825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r879 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h64) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h67 => t6824 ctx m h0 h7 h26 h47 h64 h67 h82 h130)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit60 (r1405 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL429 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) h47 (Seeds.swap_last h82) (Seeds.swap_last h0) h71)

theorem t6826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL682 m h0 h7 h14 h26 h31 h47)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t6825 ctx m h0 h7 h14 h26 h33 h47 h64 h82 h130)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => ctx.cL14 (r24 m) (Seeds.swap_last h0) h26 h35 h47)

theorem t6827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6823 ctx m h0 h7 h14 h26 h47 h64 h79 h130)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t6826 ctx m h0 h7 h14 h26 h47 h64 h82 h130)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) : False :=
  t6827 ctx m h0 h7 h14 h26 h47 h64 h130

theorem t6828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL166 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) h160 (Seeds.swap_first h26) (Seeds.swap_last h63))
    (fun h140 => ctx.cL98 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h26) h120 (Seeds.swap_first h14) (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL427 (r1022 m) h156 h120 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h157 => ctx.cL111 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h157 (Seeds.swap_first h26))
    (fun h158 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL339 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h159) h0 (Seeds.swap_first h120) (Seeds.swap_last h26))
    (fun h160 => t6828 ctx m h0 h7 h14 h26 h33 h63 h120 h129 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL439 (r26 m) (Seeds.swap_last h0) h31 h26 h14 h7 h70)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t6829 ctx m h0 h7 h14 h26 h33 h63 h70 h120 h129)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL50 m h0 h7 h14 h26 h35 h63 h120)

theorem t6831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL616 m h0 h7 h26 h63 h70 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6830 ctx m h0 h7 h14 h26 h63 h70 h120 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) : False :=
  t6831 ctx m h0 h7 h14 h26 h63 h70 h120

theorem t6832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL49 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h31 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL98 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h26) h120 (Seeds.swap_first h14) (Seeds.swap_last h140))
    (fun h34 => ctx.cL51 m h0 h7 h14 h26 h34 h63 h120)
    (fun h35 => ctx.cL50 m h0 h7 h14 h26 h35 h63 h120)

theorem t6833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL427 (r1022 m) h156 h120 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h157 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => ctx.cL329 (r1592 m) (Seeds.swap_first h120) h129 h140 h159)
    (fun h160 => t6832 ctx m h0 h7 h14 h26 h63 h120 h140 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL647 (r872 m) h120 h127 (Seeds.swap_first h7) (Seeds.swap_first h14) (Seeds.swap_first h26) (Seeds.swap_last h63))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6833 ctx m h0 h7 h14 h26 h63 h120 h129 h140)
    (fun h130 => ctx.cL169 m h0 h7 h26 h63 h120 h130 h140)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h140 : W140 m) : False :=
  t6834 ctx m h0 h7 h14 h26 h63 h120 h140

theorem L385 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h120 : W120 m) : False :=
  Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66))

theorem t6835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r1363 m) (Seeds.swap_first h14) h64 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL293 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_first h64) (Seeds.swap_last h120) (Seeds.swap_last h184) (Seeds.swap_last h0))
    (fun h46 => L474 ctx m h0 h7 h14 h26 h46 h64 h120)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t6836 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h98 : W98 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r902 m) h138 h121 (Seeds.swap_first h184))
    (fun h139 => ctx.cL20 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h140 => L692 ctx (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_first h159) (Seeds.swap_last h140))
    (fun h141 => ctx.cL679 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h141) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL236 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h96) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t6836 ctx m h7 h14 h26 h42 h64 h98 h121 h159 h184)
    (fun h99 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL403 (r24 m) (Seeds.swap_last h0) h26 h14 h64 h83 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six21 (r2312 m) h159 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_first h129) (Seeds.swap_first h7) (Seeds.swap_first h98))
    (fun h130 => ctx.cL140 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h98 : W98 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t6838 ctx m h0 h7 h14 h26 h64 h66 h83 h98 h121 h159 h184)
    (fun h67 => Seeds.six11 (r2702 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h98))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL103 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h70 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL20 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h83) (Seeds.swap_last h71))

theorem t6840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL282 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t6839 ctx m h0 h7 h14 h26 h45 h64 h83 h98 h121 h159 h184)
    (fun h99 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t6837 ctx m h0 h7 h14 h26 h42 h64 h83 h121 h159 h184)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t6840 ctx m h0 h7 h14 h26 h45 h64 h83 h121 h159 h184)
    (fun h46 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t6842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.five37 (r2424 m) (Seeds.swap_first h121) h184 (Seeds.swap_last h26) h157 (Seeds.swap_last h14))
    (fun h158 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h159 => t6841 ctx m h0 h7 h14 h26 h64 h83 h121 h159 h184)
    (fun h160 => ctx.cL659 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last h14) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t6843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t6835 ctx m h0 h7 h14 h26 h64 h83 h120 h184)
    (fun h121 => t6842 ctx m h0 h7 h14 h26 h64 h83 h121 h184)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 m h0 h7 h14 h26 h64 h125)

theorem L392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h184 : W184 m) : False :=
  t6843 ctx m h0 h7 h14 h26 h64 h83 h184

theorem t6844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h129 : W129 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h67 => ctx.cL69 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h67) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL708 m h0 h7 h26 h70 h100 h121)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t6845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h129 : W129 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL334 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h181) (Seeds.swap_first h158) (Seeds.swap_last h14))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t6844 ctx m h0 h7 h14 h26 h65 h100 h121 h129 h158 h181)
    (fun h101 => Seeds.unit61 (r1331 m) (Seeds.swap_first h129) h158 (Seeds.swap_last h121) (Seeds.swap_first h181) (Seeds.swap_first h101))

theorem t6846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => t6845 ctx m h0 h7 h14 h26 h65 h121 h129 h158 h181)
    (fun h182 => ctx.cL14 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h121)) h182 h158)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h185 => ctx.cL265 m h0 h7 h26 h65 h158 h185)

theorem t6847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6846 ctx m h0 h7 h14 h26 h65 h121 h129 h158)
    (fun h130 => ctx.cL653 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last h158) h14 (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h158 : W158 m) : False :=
  t6847 ctx m h0 h7 h14 h26 h65 h121 h158

theorem t6848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h83 : W83 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six25 (r1574 m) (Seeds.swap_first h0) h27 (Seeds.swap_last (Seeds.swap_first h120)) h61 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.five7 (r2214 m) h65 (Seeds.swap_first h27) h83 h42 (Seeds.swap_last h14))

theorem t6849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h62 : W62 m) (h122 : W122 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.five0 (r440 m) (Seeds.swap_last h66) h0 (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h122))
    (fun h67 => ctx.cL348 (r84 m) (Seeds.swap_last h42) h14 h34 h7 h27 (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six40 (r126 m) h27 h62 (Seeds.swap_last h14) h69 h122 h34 h7 h42)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit66 (r1623 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t6850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h122 : W122 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t6849 ctx m h0 h7 h14 h27 h34 h42 h62 h122 h181)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.five7 (r2214 m) h65 (Seeds.swap_first h27) h83 h42 (Seeds.swap_last h14))

theorem t6851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h83 : W83 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t6848 ctx m h0 h7 h14 h27 h42 h83 h120 h181)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => t6850 ctx m h0 h7 h14 h27 h34 h42 h83 h122 h181)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))

theorem t6852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL539 m h0 h7 h14 h27 h34 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6851 ctx m h0 h7 h14 h27 h34 h42 h83 h181)

theorem L433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h181 : W181 m) : False :=
  t6852 ctx m h0 h7 h14 h27 h34 h42 h181

theorem t6853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) (h125 : W125 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL354 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h125 (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.six39 (r2480 m) (Seeds.swap_first h7) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h140) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => ctx.cL497 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_first h27) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h120))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL624 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_first h27) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => t6853 ctx m h0 h7 h14 h27 h35 h42 h97 h125 h140)

theorem t6855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.six17 (r3440 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h42))
    (fun h140 => t6854 ctx m h0 h7 h14 h27 h35 h42 h97 h140)
    (fun h141 => ctx.cL333 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  t6855 ctx m h0 h7 h14 h27 h35 h42 h97

theorem t6856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit61 (r2818 m) h157 (Seeds.swap_last h35) (Seeds.swap_first h27) h43 (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h158 => Seeds.six72 (r504 m) (Seeds.swap_first h158) (Seeds.swap_last h14) (Seeds.swap_last h66) h0 (Seeds.swap_first h130) (Seeds.swap_first h82) h7)
    (fun h159 => Seeds.five2 (r3654 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL711 m h0 h7 h27 h66 h82 h161)

theorem t6857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL314 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h61 (Seeds.swap_last h43) (Seeds.swap_first h27) (Seeds.swap_last h130))
    (fun h62 => ctx.cL507 (r158 m) h66 h62 h0 (Seeds.swap_first h83) h35 (Seeds.swap_last h130))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.six14 (r1710 m) h98 (Seeds.swap_first h7) (Seeds.swap_last h83) (Seeds.swap_last h130) (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_last h64))
    (fun h65 => ctx.cL342 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_first h65) (Seeds.swap_last h66))

theorem t6858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => ctx.cL591 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 h66 (Seeds.swap_first h27) h14 (Seeds.swap_last h7))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t6857 ctx m h0 h7 h14 h27 h35 h43 h66 h83 h98 h130)
    (fun h99 => Seeds.unit59 (r468 m) (Seeds.swap_last h130) h43 h35 (Seeds.swap_last h7) (Seeds.swap_first h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h82 => t6856 ctx m h0 h7 h14 h27 h35 h43 h66 h82 h130)
    (fun h83 => t6858 ctx m h0 h7 h14 h27 h35 h43 h66 h83 h130)

theorem t6860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h82 : W82 m) (h101 : W101 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL704 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) (Seeds.swap_last h35) (Seeds.swap_first h43) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL510 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_first h35) (Seeds.swap_last h0))
    (fun h125 => ctx.cL404 (r126 m) h7 h0 h82 h101 (Seeds.swap_last (Seeds.swap_first h125)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L515 ctx, L374 ctx, L436 ctx, L476 ctx, L692 ctx, L474 ctx, L384 ctx, L649 ctx, L397 ctx, L385 ctx, L392 ctx, L372 ctx, L433 ctx, L662 ctx, t6859 ctx, t6860 ctx⟩

end SevenDirections.Checked.B86
