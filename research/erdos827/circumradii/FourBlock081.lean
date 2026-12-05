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
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 82. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B81

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL196 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W141 m → W156 m → False
  cL284 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W96 m → W125 m → W182 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL501 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W181 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL466 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W64 m → W131 m → False
  cL486 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W160 m → False
  cL375 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W70 m → W126 m → False
  cL713 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W125 m → W161 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL449 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W96 m → W141 m → False
  cL359 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → W160 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL401 : ∀ m : Model G, W0 m → W7 m → W26 m → W67 m → W125 m → W184 m → False
  cL361 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W97 m → W127 m → False
  cL608 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W180 m → False
  cL620 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W100 m → W120 m → False
  ct6400 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W122 m → W127 m → W143 m → False
  ct6404 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W124 m → W127 m → W143 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL349 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W127 m → W143 m → False
  cL373 : ∀ m : Model G, W0 m → W7 m → W31 m → W138 m → W160 m → W181 m → False
  cL575 : ∀ m : Model G, W0 m → W7 m → W32 m → W80 m → W131 m → W183 m → False
  cL600 : ∀ m : Model G, W0 m → W7 m → W32 m → W123 m → W140 m → W185 m → False
  cL599 : ∀ m : Model G, W0 m → W7 m → W32 m → W124 m → W127 m → W183 m → False
  cL587 : ∀ m : Model G, W0 m → W7 m → W32 m → W126 m → W143 m → W180 m → False
  cL618 : ∀ m : Model G, W0 m → W7 m → W33 m → W67 m → W125 m → W141 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL647 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W71 m → W126 m → False
  cL556 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W96 m → W141 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False

theorem t6405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => ctx.cL498 (r126 m) h7 h0 h61 h80 h27 (Seeds.swap_last h143))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => ctx.cL47 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h80) (Seeds.swap_first h31))

theorem t6406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => t6405 ctx m h0 h7 h31 h61 h80 h124 h143 h157)
    (fun h158 => ctx.cL498 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h159 => Seeds.unit59 (r1070 m) (Seeds.swap_last h80) h127 h143 (Seeds.swap_last (Seeds.swap_first h0)) h159)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6406 ctx m h0 h7 h31 h61 h80 h124 h127 h143 h184)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))

theorem t6408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL114 (r1856 m) (Seeds.swap_last h124) h180 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h80) (Seeds.swap_first h0))
    (fun h181 => ctx.cL713 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h182 => ctx.ct6404 m h0 h7 h31 h80 h124 h127 h143 h182)
    (fun h183 => Seeds.five24 (r750 m) (Seeds.swap_last (Seeds.swap_first h0)) h127 h143 (Seeds.swap_last h80) h183)
    (fun h184 => t6407 ctx m h0 h7 h31 h80 h124 h127 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => ctx.ct6400 m h0 h7 h31 h80 h122 h127 h143)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t6408 ctx m h0 h7 h31 h80 h124 h127 h143)
    (fun h125 => Seeds.five24 (r3686 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h125)))

theorem L349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h127 : W127 m) (h143 : W143 m) : False :=
  t6409 ctx m h0 h7 h31 h80 h127 h143

theorem t6410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL499 (r26 m) (Seeds.swap_last h0) h31 h26 (Seeds.swap_last h128) h160 (Seeds.swap_last h138))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h29 => ctx.cL66 m h0 h7 h29 h128 h138)

theorem t6411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h63 : W63 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL573 (r1230 m) h128 (Seeds.swap_first h0) (Seeds.swap_last h181) (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => t6410 ctx m h0 h7 h31 h63 h99 h121 h128 h138 h160)
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL555 (r926 m) (Seeds.swap_last h138) h128 h121 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t6412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t6411 ctx m h0 h7 h31 h63 h121 h128 h138 h160 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => ctx.cL119 (r1232 m) h128 (Seeds.swap_last h138) (Seeds.swap_first h160) (Seeds.swap_first h0) (Seeds.swap_last h65))

theorem t6413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL225 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h181) (Seeds.swap_first h79) h121 (Seeds.swap_first h7))
    (fun h80 => ctx.cL448 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => ctx.cL659 m h0 h7 h16 h82 h160)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t6414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit59 (r837 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h28 h14)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t6413 ctx m h0 h7 h16 h28 h31 h121 h130 h138 h160 h181)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t6415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h65 : W65 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t6414 ctx m h0 h7 h28 h31 h121 h130 h138 h160 h181)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL561 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t6415 ctx m h0 h7 h31 h65 h121 h130 h138 h160 h181)

theorem t6417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h121 : W121 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => t6412 ctx m h0 h7 h31 h121 h128 h138 h160 h181)
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t6416 ctx m h0 h7 h31 h121 h130 h138 h160 h181)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t6418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h125 : W125 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL440 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 h125 (Seeds.swap_last (Seeds.swap_first h0)) h181 (Seeds.swap_first h7))
    (fun h128 => ctx.cL499 (r26 m) (Seeds.swap_last h0) h31 h26 (Seeds.swap_last h128) h160 (Seeds.swap_last h138))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL190 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_first h31))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t6419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h125 : W125 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => t6418 ctx m h0 h7 h26 h31 h125 h138 h160 h181)
    (fun h27 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h28 => ctx.cL196 (r26 m) (Seeds.swap_last h0) h31 h28 h7 h125 h160 (Seeds.swap_last h138))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t6417 ctx m h0 h7 h31 h121 h138 h160 h181)
    (fun h122 => ctx.cL620 (r1112 m) h122 h138 h160 (Seeds.swap_first h0) (Seeds.swap_first h31) (Seeds.swap_first h181))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => t6419 ctx m h0 h7 h31 h125 h138 h160 h181)

theorem L373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h138 : W138 m) (h160 : W160 m) (h181 : W181 m) : False :=
  t6420 ctx m h0 h7 h31 h138 h160 h181

theorem t6421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h45 : W45 m) (h131 : W131 m) (h138 : W138 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL68 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h138) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h122 => Seeds.five0 (r384 m) h0 h32 (Seeds.swap_first h122) h161)
    (fun h123 => ctx.cL350 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h183 (Seeds.swap_last h131) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h124 => ctx.cL243 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_first h183) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t6422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2606 m) (Seeds.swap_last h183) (Seeds.swap_first h156) (Seeds.swap_first h138))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.six52 (r168 m) (Seeds.swap_first h138) h16 h32 (Seeds.swap_last h158) (Seeds.swap_last h7) h80 h0)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => t6421 ctx m h0 h7 h32 h45 h131 h138 h161 h183)

theorem t6423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL284 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) h32 h0 h138 (Seeds.swap_first h131))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => t6422 ctx m h0 h7 h16 h32 h45 h80 h131 h138 h183)
    (fun h46 => ctx.cL347 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h183)) h7)
    (fun h47 => ctx.cL242 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h138) (Seeds.swap_first h80) (Seeds.swap_last h183))

theorem t6424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h45 : W45 m) (h63 : W63 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.six1 (r126 m) (Seeds.swap_last h158) (Seeds.swap_last h131) h0 h80 h25 h32)
    (fun h26 => Seeds.unit52 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h158) h32)
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => ctx.cL359 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h80) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t6425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h45 : W45 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1383 m) h131 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h62 => ctx.cL501 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last h45) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t6424 ctx m h0 h7 h17 h32 h45 h63 h80 h131 h138 h158)
    (fun h64 => ctx.cL585 (r126 m) h7 h0 h17 h64 (Seeds.swap_first h138) (Seeds.swap_first h183))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t6426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h45 : W45 m) (h131 : W131 m) (h138 : W138 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL608 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h122 => Seeds.five0 (r384 m) h0 h32 (Seeds.swap_first h122) h161)
    (fun h123 => ctx.cL350 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h183 (Seeds.swap_last h131) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h124 => ctx.cL243 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_first h183) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t6427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h45 : W45 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2606 m) (Seeds.swap_last h183) (Seeds.swap_first h156) (Seeds.swap_first h138))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t6425 ctx m h0 h7 h17 h32 h45 h80 h131 h138 h158 h183)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => t6426 ctx m h0 h7 h17 h32 h45 h131 h138 h161 h183)

theorem t6428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL284 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) h32 h0 h138 (Seeds.swap_first h131))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => t6427 ctx m h0 h7 h17 h32 h45 h80 h131 h138 h183)
    (fun h46 => ctx.cL347 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h183)) h7)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t6429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t6423 ctx m h0 h7 h16 h32 h80 h131 h138 h183)
    (fun h17 => t6428 ctx m h0 h7 h17 h32 h80 h131 h138 h183)

theorem t6430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h80 : W80 m) (h131 : W131 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => t6429 ctx m h0 h7 h32 h80 h131 h138 h183)
    (fun h139 => Seeds.five17 (r480 m) h32 h0 (Seeds.swap_first h131) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h140 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => Seeds.unit59 (r1910 m) (Seeds.swap_last h32) h141 (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h183))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit6 (r2600 m) (Seeds.swap_last h183) h131 h143)

theorem L575 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h80 : W80 m) (h131 : W131 m) (h183 : W183 m) : False :=
  t6430 ctx m h0 h7 h32 h80 h131 h183

theorem t6431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h64 : W64 m) (h79 : W79 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL540 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h42 (Seeds.swap_last h185))
    (fun h43 => ctx.cL140 m h0 h7 h43 h123 h185)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit60 (r2827 m) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL331 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_last h123) h32 h0)

theorem t6432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h64 : W64 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6431 ctx m h0 h7 h15 h25 h32 h64 h79 h123 h140 h185)
    (fun h80 => ctx.cL15 (r170 m) (Seeds.swap_last h7) h80 h140 (Seeds.swap_last h123))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL494 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h185) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h64 : W64 m) (h100 : W100 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL540 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h42 (Seeds.swap_last h185))
    (fun h43 => ctx.cL140 m h0 h7 h43 h123 h185)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit73 (r1984 m) h17 h0 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit60 (r2814 m) (Seeds.swap_last h64) (Seeds.swap_last h17) (Seeds.swap_last h47))

theorem t6434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h64 : W64 m) (h79 : W79 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL548 (r126 m) h7 h0 (Seeds.swap_first h99) h123 h140)
    (fun h100 => t6433 ctx m h0 h7 h17 h25 h32 h64 h100 h123 h140 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t6435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h64 : W64 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6434 ctx m h0 h7 h17 h25 h32 h64 h79 h123 h140 h185)
    (fun h80 => ctx.cL15 (r170 m) (Seeds.swap_last h7) h80 h140 (Seeds.swap_last h123))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h32 : W32 m) (h64 : W64 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t6432 ctx m h0 h7 h15 h25 h32 h64 h123 h140 h185)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t6435 ctx m h0 h7 h17 h25 h32 h64 h123 h140 h185)

theorem t6437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h32 : W32 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit60 (r1321 m) h32 h62 (Seeds.swap_first h185))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t6436 ctx m h0 h7 h25 h32 h64 h123 h140 h185)
    (fun h65 => Seeds.five37 (r1598 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_first h32))

theorem t6438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6437 ctx m h0 h7 h25 h32 h123 h140 h185)
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h28 => ctx.cL329 m h0 h7 h28 h123)
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem L600 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  t6438 ctx m h0 h7 h32 h123 h140 h185

theorem t6439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit6 (r1136 m) h157 h127 (Seeds.swap_first h183))
    (fun h158 => Seeds.six47 (r1286 m) (Seeds.swap_first h32) (Seeds.swap_last h127) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h158) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.five40 (r2546 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h183) (Seeds.swap_last h32) (Seeds.swap_last h7))
    (fun h161 => ctx.cL36 (r26 m) (Seeds.swap_last h0) h32 h124 (Seeds.swap_first h161))

theorem t6440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h183))
    (fun h139 => t6439 ctx m h0 h7 h32 h63 h124 h127 h139 h183)
    (fun h140 => ctx.cL3 (r1238 m) h140 (Seeds.swap_last h127) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL6 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127) (Seeds.swap_first h32))

theorem t6441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h124 : W124 m) (h127 : W127 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL659 (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t6440 ctx m h0 h7 h32 h63 h124 h127 h183)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem L599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h124 : W124 m) (h127 : W127 m) (h183 : W183 m) : False :=
  t6441 ctx m h0 h7 h32 h124 h127 h183

theorem t6442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit111 (r2778 m) (Seeds.swap_first h27) (Seeds.swap_last h122) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h32) (Seeds.swap_first h143))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => ctx.cL225 (r1742 m) h180 (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => ctx.cL329 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h126) (Seeds.swap_last h143))

theorem t6443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL637 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h32 (Seeds.swap_first h180))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => ctx.cL225 (r1742 m) h180 (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => ctx.cL329 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h126) (Seeds.swap_last h143))

theorem t6444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h27 => t6442 ctx m h0 h7 h27 h32 h126 h143 h180)
    (fun h28 => t6443 ctx m h0 h7 h28 h32 h126 h143 h180)
    (fun h29 => ctx.cL143 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h7) (Seeds.swap_first h32) (Seeds.swap_last h29))

theorem L587 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  t6444 ctx m h0 h7 h32 h126 h143 h180

theorem t6445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.six26 (r246 m) (Seeds.swap_first h33) h67 (Seeds.swap_last h0) h45 (Seeds.swap_first h141) h126)
    (fun h46 => ctx.cL486 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h125) (Seeds.swap_first h46))
    (fun h47 => ctx.cL165 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) h141 h47)

theorem t6446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL401 m h0 h7 h26 h67 h125 h184)
    (fun h185 => ctx.cL375 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) (Seeds.swap_first h141))

theorem t6447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => t6445 ctx m h0 h7 h26 h33 h63 h67 h125 h126 h141)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => t6446 ctx m h0 h7 h26 h63 h67 h125 h130 h141)
    (fun h131 => ctx.cL20 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t6448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit100 (r1900 m) h80 (Seeds.swap_first h28) h17 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL451 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h100) h141)
    (fun h101 => ctx.cL14 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t6449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => t6448 ctx m h0 h7 h17 h28 h33 h63 h67 h80 h125 h126 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL66 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h82) h141)
    (fun h83 => ctx.cL391 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h7) (Seeds.swap_last h33))

theorem t6450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL244 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h141) h14)
    (fun h15 => ctx.cL20 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_first h15))
    (fun h16 => ctx.cL173 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_last h33) (Seeds.swap_first h7) h28 (Seeds.swap_last h67))
    (fun h17 => t6449 ctx m h0 h7 h17 h28 h33 h63 h67 h125 h126 h141)

theorem t6451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => t6450 ctx m h0 h7 h28 h33 h63 h67 h125 h126 h141)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => ctx.cL65 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) (Seeds.swap_first h141))
    (fun h131 => ctx.cL20 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t6452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t6447 ctx m h0 h7 h26 h33 h63 h67 h125 h141)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => t6451 ctx m h0 h7 h28 h33 h63 h67 h125 h141)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h67 : W67 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t6452 ctx m h0 h7 h33 h63 h67 h125 h141)
    (fun h64 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h67 : W67 m) (h125 : W125 m) (h141 : W141 m) : False :=
  t6453 ctx m h0 h7 h33 h67 h125 h141

theorem t6454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h64 : W64 m) (h100 : W100 m) (h123 : W123 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => ctx.cL622 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h157 (Seeds.swap_first h123) (Seeds.swap_first h25) h43)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.six28 (r3170 m) h0 (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h100))
    (fun h131 => ctx.cL331 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h131) (Seeds.swap_first h43) (Seeds.swap_first h157))

theorem t6455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL331 m h0 h7 h100 h138 h157)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.six39 (r2526 m) (Seeds.swap_last h143) (Seeds.swap_last h34) (Seeds.swap_last h80) h17 (Seeds.swap_last h7) (Seeds.swap_first h157))

theorem t6456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL565 m h0 h7 h15 h25 h43 h65)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t6455 ctx m h0 h7 h17 h34 h43 h80 h100 h157)

theorem t6457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t6456 ctx m h0 h7 h25 h34 h43 h65 h80 h100 h157)
    (fun h81 => ctx.cL29 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h25))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t6458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h123 : W123 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h64 => t6454 ctx m h0 h7 h25 h34 h43 h64 h100 h123 h157)
    (fun h65 => t6457 ctx m h0 h7 h25 h34 h43 h65 h100 h157)

theorem t6459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => t6458 ctx m h0 h7 h25 h34 h43 h100 h123 h157)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL404 m h0 h7 h34 h100 h125)

theorem t6460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit107 (r1364 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h34) h120 h43)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL297 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) h124 h66 h100)
    (fun h125 => ctx.cL404 m h0 h7 h34 h100 h125)

theorem t6461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => ctx.cL297 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h81)) h29 (Seeds.swap_last h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6460 ctx m h0 h7 h29 h34 h43 h61 h66 h83 h100 h157)

theorem t6462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => t6461 ctx m h0 h7 h29 h34 h43 h61 h66 h100 h157)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL86 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h100 (Seeds.swap_first h157) (Seeds.swap_last h7) (Seeds.swap_last h43))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t6463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6462 ctx m h0 h7 h29 h34 h43 h61 h100 h157)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h64 => ctx.cL225 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h43) (Seeds.swap_last h7) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6459 ctx m h0 h7 h25 h34 h43 h100 h157)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h29 => t6463 ctx m h0 h7 h29 h34 h43 h100 h157)

theorem L623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h157 : W157 m) : False :=
  t6464 ctx m h0 h7 h34 h43 h100 h157

theorem t6465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL51 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h47) (Seeds.swap_first h71) (Seeds.swap_last h79) (Seeds.swap_last h126) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL50 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h47) (Seeds.swap_first h71) (Seeds.swap_last h81) (Seeds.swap_last h126) h0)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t6466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6465 ctx m h0 h7 h14 h34 h47 h71 h126)
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h71 : W71 m) (h126 : W126 m) : False :=
  t6466 ctx m h0 h7 h34 h47 h71 h126

theorem t6467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h96 : W96 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => ctx.cL449 m h0 h7 h26 h34 h96 h141)
    (fun h27 => ctx.cL277 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 (Seeds.swap_last h47) h141 h96)
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => ctx.cL14 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem L556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h96 : W96 m) (h141 : W141 m) : False :=
  t6467 ctx m h0 h7 h34 h47 h96 h141

theorem t6468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL466 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h180) (Seeds.swap_last h34) (Seeds.swap_last h7))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL597 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h183) h156)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t6469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6468 ctx m h0 h7 h14 h29 h34 h61 h81 h98 h124 h156)
    (fun h15 => Seeds.five22 (r278 m) h61 h81 (Seeds.swap_first h15) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.five36 (r2552 m) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h17))

theorem t6470 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h83 : W83 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL466 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h180) (Seeds.swap_last h34) (Seeds.swap_last h7))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL218 (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h156) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t6469 ctx m h0 h7 h29 h34 h43 h61 h81 h98 h124 h156)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6470 ctx m h7 h29 h34 h43 h61 h83 h98 h124 h156)

theorem t6472 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h98 : W98 m) (h124 : W124 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL499 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h156 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h34))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL329 (r3758 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_last h156) h124)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t6473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cL361 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h34) (Seeds.swap_first h129) (Seeds.swap_first h45))
    (fun h130 => t6472 ctx m h7 h29 h34 h45 h98 h124 h130 h156)
    (fun h131 => ctx.cL414 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_first h131) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124))

theorem t6474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => t6471 ctx m h0 h7 h29 h34 h43 h61 h98 h124 h156)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => t6473 ctx m h0 h7 h29 h34 h45 h61 h98 h124 h156)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem t6475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit111 (r4262 m) (Seeds.swap_first h140) (Seeds.swap_last h45) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last h129) (Seeds.swap_last h29))
    (fun h130 => ctx.cL342 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) (Seeds.swap_last h130) (Seeds.swap_first h156))
    (fun h131 => ctx.cL414 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_first h131) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124))

theorem t6476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL597 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h63))
    (fun h15 => t6475 ctx m h0 h7 h15 h29 h34 h45 h63 h98 h124 h140 h156)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.six35 (r126 m) (Seeds.swap_last h98) h17 h124 h140 h0 h34 h45)

theorem t6477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h45 : W45 m) (h98 : W98 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit61 (r2092 m) h79 h17 (Seeds.swap_first h7) h45 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cK54 (r3414 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t6478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h98 : W98 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => ctx.cL415 (r722 m) (Seeds.swap_first h0) h15 h7 h34 (Seeds.swap_last h29) (Seeds.swap_first h143))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t6477 ctx m h0 h7 h17 h34 h45 h98 h143)

theorem t6479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL499 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h156 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h34))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t6476 ctx m h0 h7 h29 h34 h45 h63 h98 h124 h140 h156)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => t6478 ctx m h0 h7 h29 h34 h45 h98 h143)

theorem t6480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.six6 (r992 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => t6479 ctx m h0 h7 h29 h34 h45 h63 h98 h124 h156)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem t6481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6474 ctx m h0 h7 h29 h34 h61 h98 h124 h156)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t6480 ctx m h0 h7 h29 h34 h63 h98 h124 h156)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => ctx.cL6 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28) (Seeds.swap_last h7))
    (fun h29 => t6481 ctx m h0 h7 h29 h34 h98 h124 h156)

theorem L510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  t6482 ctx m h0 h7 h34 h98 h124 h156

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L349 ctx, L373 ctx, L575 ctx, L600 ctx, L599 ctx, L587 ctx, L618 ctx, L623 ctx, L647 ctx, L556 ctx, L510 ctx⟩

end SevenDirections.Checked.B81
