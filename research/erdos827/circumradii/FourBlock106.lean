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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 107. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B106

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL125 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W142 m → W157 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL386 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W120 m → False
  cL551 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W101 m → W138 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL526 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W130 m → W185 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL357 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W122 m → W160 m → False
  cL370 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W121 m → False
  cL475 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W124 m → W126 m → False
  cL328 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → W138 m → False
  cL315 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W156 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL471 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W79 m → W101 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL361 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W97 m → W127 m → False
  cL653 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W158 m → W185 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL647 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W71 m → W126 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL392 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W83 m → W184 m → False
  cL635 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W96 m → W129 m → False
  cL582 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W42 m → W61 m → W69 m → False
  cL509 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W120 m → W143 m → False
  cL322 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W69 m → W82 m → W127 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL967 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W122 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL1011 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W121 m → False
  cL742 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W158 m → False
  cL921 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W82 m → W141 m → False
  cL731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W130 m → False
  cL721 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W126 m → False
  cL737 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W126 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL995 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W44 m → W65 m → False
  cL839 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W65 m → W124 m → False
  cL730 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W70 m → W131 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL908 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W97 m → False
  cL918 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W158 m → False
  cL925 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W67 m → W79 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL779 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W80 m → W123 m → False
  cL928 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W121 m → W142 m → False
  cL789 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W126 m → False
  cL740 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W130 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL762 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W142 m → W159 m → False
  cL756 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W83 m → W131 m → False
  cL1050 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W97 m → W124 m → False
  cL765 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W127 m → W159 m → False
  ct8390 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W70 m → W131 m → W159 m → False

theorem t8315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => ctx.cL540 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h65))
    (fun h159 => ctx.cL165 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h97) (Seeds.swap_first h159))
    (fun h160 => ctx.cL263 (r444 m) (Seeds.swap_last h97) (Seeds.swap_last h44) (Seeds.swap_first h81) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL140 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_first h161) h7 (Seeds.swap_first h65))

theorem t8316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL357 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h81)) h7 (Seeds.swap_first h65))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL995 m h0 h7 h16 h33 h44 h65)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t8315 ctx m h0 h7 h16 h27 h35 h44 h65 h81 h97 h142)

theorem t8317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL28 (r24 m) (Seeds.swap_last h0) h25 h7 h44 h65)
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => t8316 ctx m h0 h7 h16 h27 h44 h65 h81 h97 h142)
    (fun h28 => ctx.cL526 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h142) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t8318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t8317 ctx m h0 h7 h16 h44 h65 h81 h97 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t8319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h97 : W97 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t8318 ctx m h0 h7 h16 h44 h65 h81 h97)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL36 (r722 m) (Seeds.swap_first h0) h16 h65 (Seeds.swap_first h83))

theorem L908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h97 : W97 m) : False :=
  t8319 ctx m h0 h7 h16 h44 h65 h97

theorem t8320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL451 (r126 m) h7 h0 (Seeds.swap_first h65) h44 (Seeds.swap_first h126))
    (fun h127 => ctx.cL957 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h127) (Seeds.swap_first h0) (Seeds.swap_first h65))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL32 (r126 m) h7 h0 (Seeds.swap_first h65) h44 h129 (Seeds.swap_last h158))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => ctx.cL540 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h131) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t8321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t8320 ctx m h0 h7 h16 h44 h65 h142 h158)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h158 : W158 m) : False :=
  t8321 ctx m h0 h7 h16 h44 h65 h158

theorem t8322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h47 : W47 m) (h67 : W67 m) (h79 : W79 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL386 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h47) (Seeds.swap_last h67) (Seeds.swap_last h79) (Seeds.swap_last h0))
    (fun h33 => ctx.cL471 (r396 m) h79 (Seeds.swap_last h7) h47 h67 h0 h33)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL210 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h16) (Seeds.swap_first h47) (Seeds.swap_last h79))

theorem L925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h47 : W47 m) (h67 : W67 m) (h79 : W79 m) : False :=
  t8322 ctx m h0 h7 h16 h47 h67 h79

theorem t8323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL742 (r158 m) h66 h61 h0 h82 (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.six37 (r1622 m) (Seeds.swap_first h183) (Seeds.swap_first h7) (Seeds.swap_last h82) (Seeds.swap_last h16) h124 (Seeds.swap_first h138) (Seeds.swap_first h61))
    (fun h184 => ctx.cL20 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) h61)
    (fun h185 => ctx.cK69 (r272 m) h61 h66 h98 h82 (Seeds.swap_last h185))

theorem t8324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => t8323 ctx m h0 h7 h16 h61 h66 h82 h98 h124 h138)
    (fun h99 => ctx.cL500 (r126 m) h7 h0 h82 (Seeds.swap_first h99) h124)
    (fun h100 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h101 => ctx.cL281 (r158 m) h66 h61 h0 h82 (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h138)))

theorem t8325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL742 (r158 m) h66 h61 h0 h82 (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h181 => Seeds.five36 (r3296 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h16))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) h61)
    (fun h185 => Seeds.unit107 (r681 m) h185 (Seeds.swap_first h138) h66 (Seeds.swap_last h26) (Seeds.swap_first h16))

theorem t8326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL742 (r158 m) h66 h61 h0 h82 (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h181 => ctx.cL551 (r1884 m) (Seeds.swap_last h181) (Seeds.swap_last h82) (Seeds.swap_first h138) (Seeds.swap_first h61) h0 h47)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) h61)
    (fun h185 => Seeds.six52 (r3294 m) (Seeds.swap_first h127) (Seeds.swap_last h158) (Seeds.swap_last h47) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h28)))

theorem t8327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t8326 ctx m h0 h16 h28 h47 h61 h66 h82 h125 h127 h138 h158)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL448 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h61 (Seeds.swap_last h16) h129)
    (fun h130 => Seeds.six7 (r1884 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h138) (Seeds.swap_last h130) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h131 => Seeds.unit60 (r679 m) h47 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t8328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL247 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h0)) h138 (Seeds.swap_first h7))
    (fun h157 => ctx.cL555 (r126 m) h7 h0 h61 h82 h157)
    (fun h158 => t8327 ctx m h0 h7 h16 h28 h47 h61 h66 h82 h125 h138 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL659 m h0 h7 h16 h82 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r1992 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h42))
    (fun h43 => ctx.cL68 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h43) (Seeds.swap_last h82) h61)
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t8328 ctx m h0 h7 h16 h28 h47 h61 h66 h82 h125 h138)

theorem t8330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => t8325 ctx m h0 h16 h26 h61 h66 h82 h125 h138)
    (fun h27 => ctx.cL753 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h82))
    (fun h28 => t8329 ctx m h0 h7 h16 h28 h61 h66 h82 h125 h138)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t8331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h124 => t8324 ctx m h0 h7 h16 h61 h66 h82 h124 h138)
    (fun h125 => t8330 ctx m h0 h7 h16 h61 h66 h82 h125 h138)

theorem t8332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL721 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h97 h82 (Seeds.swap_last h7))
    (fun h98 => ctx.cL737 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h99 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t8333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.six37 (r1622 m) (Seeds.swap_first h183) (Seeds.swap_first h7) (Seeds.swap_last h82) (Seeds.swap_last h16) h124 (Seeds.swap_first h138) (Seeds.swap_first h61))
    (fun h184 => ctx.cL20 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) h61)
    (fun h185 => t8332 ctx m h0 h7 h61 h69 h82 h185)

theorem t8334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h124 => t8333 ctx m h0 h7 h16 h61 h69 h82 h124 h138)
    (fun h125 => ctx.cL475 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h125) h82 (Seeds.swap_last h7))

theorem t8335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t8331 ctx m h0 h7 h16 h61 h66 h82 h138)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t8334 ctx m h0 h7 h16 h61 h69 h82 h138)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h82 : W82 m) (h138 : W138 m) : False :=
  t8335 ctx m h0 h7 h16 h61 h82 h138

theorem t8336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h126 : W126 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => ctx.cL391 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_last h42) (Seeds.swap_first h16) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.six67 m h69 h0 h183 h16 h80 h126 h45)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL119 (r1712 m) h123 (Seeds.swap_first h126) h183 (Seeds.swap_first h7) (Seeds.swap_last h47))

theorem t8337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => t8336 ctx m h0 h7 h16 h69 h80 h97 h123 h126 h183)
    (fun h127 => ctx.cL141 (r1694 m) h69 (Seeds.swap_last h64) h0 (Seeds.swap_first h127) h80 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cL510 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_first h16) h0 (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL635 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) h183 (Seeds.swap_last h0) (Seeds.swap_last h64) (Seeds.swap_first h25) (Seeds.swap_first h80))

theorem t8338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cK54 m h0 h7 h25 h64 h120)
    (fun h121 => ctx.cK55 m h0 h7 h25 h64 h121)
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => t8337 ctx m h0 h7 h16 h25 h64 h69 h80 h97 h123 h183)
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t8339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => t8338 ctx m h0 h7 h16 h25 h64 h69 h80 h97 h183)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t8340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL141 (r1694 m) h69 (Seeds.swap_last h64) h0 (Seeds.swap_first h127) h80 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cL948 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_last h130) h183 h0 (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h131 => ctx.cL510 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) (Seeds.swap_last h64) h29 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h7))

theorem t8341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h121 : W121 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL327 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h96) h69 h0 (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h97 => ctx.cL249 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_first h69) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL509 (r3300 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h0))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t8342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => t8340 ctx m h0 h7 h16 h29 h64 h69 h80 h120 h183)
    (fun h121 => t8341 ctx m h0 h7 h29 h64 h69 h80 h121 h183)
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t8343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h183 : W183 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8339 ctx m h0 h7 h16 h25 h64 h69 h80 h183)
    (fun h26 => ctx.cL321 m h0 h7 h16 h26 h64 h69)
    (fun h27 => Seeds.five13 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => t8342 ctx m h0 h7 h16 h29 h64 h69 h80 h183)

theorem t8344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h83 : W83 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => ctx.cL329 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))
    (fun h43 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h44 => ctx.cL315 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h16) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h183)) h0)
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h64 : W64 m) (h69 : W69 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL16 (r2474 m) (Seeds.swap_last (Seeds.swap_first h69)) h183 h79 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h80 => t8343 ctx m h0 h7 h16 h64 h69 h80 h183)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.six37 (r1806 m) h0 (Seeds.swap_last h82) h69 (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h7)) h64 (Seeds.swap_last h16))
    (fun h83 => t8344 ctx m h0 h7 h16 h69 h83 h183)

theorem L899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h64 : W64 m) (h69 : W69 m) (h183 : W183 m) : False :=
  t8345 ctx m h0 h7 h16 h64 h69 h183

theorem t8346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL452 m h0 h7 h16 h25 h65 h80)
    (fun h26 => ctx.cL243 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h80) h16)
    (fun h27 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h28 => ctx.cL329 m h0 h7 h28 h123)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h80 : W80 m) (h123 : W123 m) : False :=
  t8346 ctx m h0 h7 h16 h65 h80 h123

theorem t8347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => ctx.cL370 m h0 h7 h16 h44 h65 h121)
    (fun h45 => ctx.cL333 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h0) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) : False :=
  t8347 ctx m h0 h7 h16 h65 h121 h142

theorem t8348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => ctx.cL721 m h0 h7 h16 h27 h124 h126)
    (fun h28 => ctx.cL737 m h0 h7 h16 h28 h65 h126)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) : False :=
  t8348 ctx m h0 h7 h16 h65 h124 h126

theorem t8349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h124 : W124 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL394 m h0 h7 h28 h65 h130 h184)
    (fun h185 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))

theorem t8350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h124 : W124 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => ctx.cL731 m h0 h7 h16 h27 h65 h130)
    (fun h28 => t8349 ctx m h0 h7 h16 h28 h65 h124 h130)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h124 : W124 m) (h130 : W130 m) : False :=
  t8350 ctx m h0 h7 h16 h65 h124 h130

theorem t8351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h27 => Seeds.unit72 (r1378 m) h130 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h66) h27 (Seeds.swap_last h16))
    (fun h28 => ctx.cL970 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h80))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t8352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL582 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h80 h0 (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h139))
    (fun h121 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => t8351 ctx m h0 h7 h16 h35 h64 h66 h80 h96 h125 h130)

theorem t8353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.six11 (r2220 m) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h96) (Seeds.swap_first h63) h66)
    (fun h64 => t8352 ctx m h0 h7 h16 h35 h64 h66 h80 h96 h130 h139)
    (fun h65 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))

theorem t8354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h82 : W82 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL392 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last h16) h35)
    (fun h121 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => ctx.cL500 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h82 h0 (Seeds.swap_last h125) (Seeds.swap_last h96))

theorem t8355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => t8354 ctx m h0 h7 h16 h35 h64 h66 h82 h96 h130 h139)
    (fun h65 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))

theorem t8356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t8353 ctx m h0 h7 h16 h35 h66 h80 h96 h130 h139)
    (fun h81 => ctx.cL394 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h16)) h96 (Seeds.swap_first h35))
    (fun h82 => t8355 ctx m h0 h7 h16 h35 h66 h82 h96 h130 h139)
    (fun h83 => ctx.cL342 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h7))

theorem t8357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.six4 (r1860 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) h42 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66) h0)
    (fun h121 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h122 => ctx.cL484 (r1022 m) h156 (Seeds.swap_last h122) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h42))
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL190 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141) (Seeds.swap_first h7))

theorem t8358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t8357 ctx m h0 h7 h16 h42 h66 h96 h130 h141 h156)
    (fun h157 => ctx.cL8 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h141) (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h158 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h159 => ctx.cL7 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))

theorem t8359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h47 : W47 m) (h66 : W66 m) (h96 : W96 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.six21 (r2522 m) (Seeds.swap_first h156) (Seeds.swap_last h0) h120 h66 h16 (Seeds.swap_first h96) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h157 => ctx.cL542 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h157) (Seeds.swap_last h96))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL7 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))

theorem t8360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h62 : W62 m) (h66 : W66 m) (h96 : W96 m) (h122 : W122 m) (h130 : W130 m) (h141 : W141 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL350 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7) (Seeds.swap_first h35) h0)
    (fun h80 => ctx.cL125 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h16) h62 (Seeds.swap_first h29) h0)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.six59 (r3780 m) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h96)) h7 (Seeds.swap_first h130) (Seeds.swap_first h16) (Seeds.swap_last h183))
    (fun h83 => ctx.cL342 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h7))

theorem t8361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h62 : W62 m) (h66 : W66 m) (h96 : W96 m) (h122 : W122 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r152 m) h66 h96 h180)
    (fun h181 => ctx.cL20 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => t8360 ctx m h0 h7 h16 h29 h35 h47 h62 h66 h96 h122 h130 h141 h183)
    (fun h184 => ctx.cL213 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h96)) h122 (Seeds.swap_first h62))
    (fun h185 => ctx.cL967 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h66 : W66 m) (h96 : W96 m) (h122 : W122 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t8361 ctx m h0 h7 h16 h29 h35 h47 h62 h66 h96 h122 h130 h141)
    (fun h63 => ctx.cL361 (r126 m) h7 h0 h63 h47 h96 h141)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit107 (r2137 m) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h7) h130 (Seeds.swap_last (Seeds.swap_first h65)))

theorem t8363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t8359 ctx m h0 h7 h16 h35 h47 h66 h96 h120 h130 h141)
    (fun h121 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h122 => t8362 ctx m h0 h7 h16 h29 h35 h47 h66 h96 h122 h130 h141)
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit60 (r2088 m) (Seeds.swap_last h125) h35 h47)

theorem t8364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h47 : W47 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))
    (fun h27 => Seeds.unit72 (r1378 m) h130 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h66) h27 (Seeds.swap_last h16))
    (fun h28 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))
    (fun h29 => t8363 ctx m h0 h7 h16 h29 h35 h47 h66 h96 h130 h141)

theorem t8365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t8358 ctx m h0 h7 h16 h35 h42 h66 h96 h130 h141)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL500 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h45) (Seeds.swap_last h96) (Seeds.swap_first h0))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t8364 ctx m h0 h7 h16 h35 h47 h66 h96 h130 h141)

theorem t8366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL37 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h130 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h96))
    (fun h139 => t8356 ctx m h0 h7 h16 h35 h66 h96 h130 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t8365 ctx m h0 h7 h16 h35 h66 h96 h130 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL47 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h143) (Seeds.swap_last h96) (Seeds.swap_first h0))

theorem t8367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit61 (r1414 m) (Seeds.swap_first h130) (Seeds.swap_last h33) h16 (Seeds.swap_last h66) (Seeds.swap_first h96))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t8366 ctx m h0 h7 h16 h35 h66 h96 h130)

theorem L1018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) : False :=
  t8367 ctx m h0 h7 h16 h66 h96 h130

theorem t8368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h97 => ctx.cL1011 (r444 m) (Seeds.swap_last h97) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL921 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h44))

theorem t8369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h66 : W66 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL573 (r1998 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t8368 ctx m h0 h7 h16 h35 h44 h66 h127 h142 h159)

theorem t8370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h44 : W44 m) (h66 : W66 m) (h131 : W131 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.five37 (r444 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_first h16) (Seeds.swap_first h180))
    (fun h181 => ctx.cL1011 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL243 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0))

theorem t8371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h66 : W66 m) (h131 : W131 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL573 (r1998 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => t8370 ctx m h0 h7 h16 h33 h44 h66 h131 h142 h159)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t8372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h66 : W66 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t8369 ctx m h0 h7 h16 h44 h66 h127 h142 h159)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => t8371 ctx m h0 h7 h16 h44 h66 h131 h142 h159)

theorem t8373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h66 : W66 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t8372 ctx m h0 h7 h16 h44 h66 h142 h159)
    (fun h45 => ctx.cL329 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h66 : W66 m) (h142 : W142 m) (h159 : W159 m) : False :=
  t8373 ctx m h0 h7 h16 h66 h142 h159

theorem t8374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h67 : W67 m) (h83 : W83 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => ctx.cL329 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))
    (fun h43 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h44 => ctx.cL161 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h83) (Seeds.swap_last h67) (Seeds.swap_first h131) h0)
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h67 : W67 m) (h83 : W83 m) (h131 : W131 m) : False :=
  t8374 ctx m h0 h7 h16 h67 h83 h131

theorem t8375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => ctx.cL555 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h81 => ctx.cL242 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h0 h124 (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h82 => ctx.cL328 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h124) h82 (Seeds.swap_last h7))
    (fun h83 => L756 ctx m h0 h7 h16 h67 h83 h131)

theorem t8376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => ctx.cL475 m h0 h7 h16 h67 h124 h126)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h130 => ctx.cL619 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h0 (Seeds.swap_last h130) (Seeds.swap_last h16) h29)
    (fun h131 => t8375 ctx m h0 h7 h16 h63 h67 h97 h124 h131)

theorem t8377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => ctx.cL197 m h0 h7 h16 h28 h67 h124)
    (fun h29 => t8376 ctx m h0 h7 h16 h29 h63 h67 h97 h124)

theorem t8378 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL653 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_last h67) h27 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h143 => Seeds.unit83 (r1438 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h45) h16 (Seeds.swap_first h143) h7)

theorem t8379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => ctx.cL839 m h0 h7 h16 h42 h65 h124)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => L908 ctx m h0 h7 h16 h44 h65 h97)
    (fun h45 => t8378 ctx m h7 h16 h27 h35 h45 h65 h67 h97 h124)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t8380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL134 m h0 h7 h16 h32 h67 h124)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t8379 ctx m h0 h7 h16 h27 h35 h65 h67 h97 h124)

theorem t8381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => t8380 ctx m h0 h7 h16 h27 h65 h67 h97 h124)
    (fun h28 => ctx.cL197 m h0 h7 h16 h28 h67 h124)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t8382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t8377 ctx m h0 h7 h16 h63 h67 h97 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t8381 ctx m h0 h7 h16 h65 h67 h97 h124)

theorem L1050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  t8382 ctx m h0 h7 h16 h67 h97 h124

theorem t8383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL20 (r488 m) h32 (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h44 => ctx.cL647 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h69) (Seeds.swap_first h0))
    (fun h45 => ctx.cL177 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL322 m h0 h7 h16 h47 h69 h82 h127)

theorem t8384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL6 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43) (Seeds.swap_first h82))
    (fun h44 => ctx.cL647 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h69) (Seeds.swap_first h0))
    (fun h45 => ctx.cL51 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last h127) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h7) (Seeds.swap_first h82))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL322 m h0 h7 h16 h47 h69 h82 h127)

theorem t8385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h32 => t8383 ctx m h0 h7 h16 h32 h69 h82 h127 h138 h159)
    (fun h33 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t8384 ctx m h0 h7 h16 h35 h69 h82 h127 h138 h159)

theorem t8386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five21 (r12 m) h0 h69 h79 (Seeds.swap_last h138) h159)
    (fun h80 => ctx.cL427 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h16) (Seeds.swap_last h69) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h159)) h0)
    (fun h81 => Seeds.unit60 (r1373 m) h159 (Seeds.swap_first h69) (Seeds.swap_first h81))
    (fun h82 => t8385 ctx m h0 h7 h16 h69 h82 h127 h138 h159)
    (fun h83 => ctx.cL329 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h79 : W79 m) (h127 : W127 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL165 (r170 m) (Seeds.swap_last h7) h79 h16 (Seeds.swap_last h181) (Seeds.swap_first h159))
    (fun h182 => ctx.cL394 (r4136 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL190 (r170 m) (Seeds.swap_last h7) h79 h16 h69 (Seeds.swap_last h143) (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t8388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h127 : W127 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8387 ctx m h0 h7 h16 h69 h79 h127 h143 h159)
    (fun h80 => ctx.cL427 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h16) (Seeds.swap_last h69) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h159)) h0)
    (fun h81 => Seeds.unit60 (r1373 m) h159 (Seeds.swap_first h69) (Seeds.swap_first h81))
    (fun h82 => Seeds.unit66 (r361 m) h69 (Seeds.swap_first h159) h143 h82)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t8389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => t8386 ctx m h0 h7 h16 h69 h127 h138 h159)
    (fun h139 => Seeds.unit6 (r2552 m) h159 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 h141)
    (fun h142 => ctx.cL179 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h7))
    (fun h143 => t8388 ctx m h0 h7 h16 h69 h127 h143 h159)

theorem L765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h127 : W127 m) (h159 : W159 m) : False :=
  t8389 ctx m h0 h7 h16 h69 h127 h159

theorem t8390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h70 : W70 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r26 m) (Seeds.swap_last h0) h31 (Seeds.swap_last h42) h159)
    (fun h43 => ctx.cL730 m h0 h7 h16 h43 h70 h131)
    (fun h44 => ctx.cL20 (r494 m) h44 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h45 => ctx.cL404 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h159) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL311 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h159) (Seeds.swap_first h47) h0)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L908 ctx, L918 ctx, L925 ctx, L947 ctx, L899 ctx, L779 ctx, L928 ctx, L789 ctx, L740 ctx, L1018 ctx, L762 ctx, L756 ctx, L1050 ctx, L765 ctx, t8390 ctx⟩

end SevenDirections.Checked.B106
