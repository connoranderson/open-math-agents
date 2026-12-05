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

/-! Conditional deductions for the seven-point chord proof, block 90. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B89

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL170 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W71 m → W126 m → False
  cL83 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W130 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL284 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W96 m → W125 m → W182 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL530 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W138 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  cL464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W184 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL676 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W181 m → False
  cL466 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W64 m → W131 m → False
  cL532 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W83 m → W125 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL593 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W99 m → False
  cL610 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W143 m → False
  cL483 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W83 m → W159 m → False
  cL401 : ∀ m : Model G, W0 m → W7 m → W26 m → W67 m → W125 m → W184 m → False
  cL642 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W131 m → False
  cL602 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W184 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  cL575 : ∀ m : Model G, W0 m → W7 m → W32 m → W80 m → W131 m → W183 m → False
  cL516 : ∀ m : Model G, W0 m → W7 m → W34 m → W124 m → W130 m → W184 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL670 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W64 m → W82 m → False
  cL611 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W71 m → W126 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False
  cL456 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W71 m → W97 m → False
  cL579 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W70 m → W183 m → False
  cL656 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W98 m → W122 m → False
  ct7010 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W66 m → W82 m → W97 m → W129 m → W181 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL434 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W82 m → W97 m → False
  cL491 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W66 m → W124 m → False
  cL696 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W67 m → W98 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL341 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W127 m → W138 m → False
  cL615 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W126 m → W141 m → False
  cL395 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W127 m → W159 m → False
  cL560 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W101 m → W184 m → False
  cL407 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W67 m → W126 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL566 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W45 m → W67 m → W126 m → False
  cL337 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W138 m → W161 m → W184 m → False
  cL444 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W66 m → W79 m → False
  cL316 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W79 m → False

theorem t7011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.ct7010 m h0 h7 h14 h33 h42 h66 h82 h97 h129 h181)
    (fun h130 => ctx.cL525 (r84 m) (Seeds.swap_last h42) h14 h33 (Seeds.swap_last h139) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t7011 ctx m h0 h7 h14 h33 h42 h66 h82 h97 h139 h181)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => t7012 ctx m h0 h7 h14 h33 h42 h66 h82 h97 h181)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL15 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33) (Seeds.swap_last h66))
    (fun h46 => ctx.cL12 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h82 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h46))
    (fun h47 => ctx.cL117 m h0 h7 h14 h33 h47 h181)

theorem t7014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h181 => t7013 ctx m h0 h7 h14 h33 h66 h82 h97 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL20 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h97) (Seeds.swap_first h66))
    (fun h184 => ctx.cL329 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h184) (Seeds.swap_last h97))
    (fun h185 => Seeds.unit52 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h82 (Seeds.swap_first h185) (Seeds.swap_last h97))

theorem L434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) : False :=
  t7014 ctx m h0 h7 h14 h33 h66 h82 h97

theorem t7015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.six4 (r78 m) h43 (Seeds.swap_last h96) h65 h124 h7 (Seeds.swap_last h66) h81)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six33 (r126 m) (Seeds.swap_last h14) h124 h0 h161 (Seeds.swap_last h98) h140 h7)
    (fun h99 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h100 => ctx.cL321 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h0 (Seeds.swap_first h34) (Seeds.swap_first h100))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t7016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.six5 (r1832 m) (Seeds.swap_first h43) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h139 => ctx.cL676 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h161 (Seeds.swap_last h34))
    (fun h140 => t7015 ctx m h0 h7 h14 h27 h34 h43 h65 h66 h81 h124 h140 h161)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.six70 (r2954 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h66) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL329 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h159 (Seeds.swap_last h34) (Seeds.swap_first h43))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t7016 ctx m h0 h7 h14 h27 h34 h43 h65 h66 h81 h124 h161)

theorem t7018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL520 (r158 m) h66 h61 h0 h81 (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h124))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t7017 ctx m h0 h7 h14 h27 h34 h43 h65 h66 h81 h124)

theorem t7019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six6 (r992 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h43))
    (fun h99 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h100 => ctx.cL321 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h0 (Seeds.swap_first h34) (Seeds.swap_first h100))
    (fun h101 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem t7020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL520 (r158 m) h66 h61 h0 h81 (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h124))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t7019 ctx m h0 h7 h14 h29 h34 h43 h63 h66 h81 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t7021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t7018 ctx m h0 h7 h14 h27 h34 h43 h66 h81 h124)
    (fun h28 => Seeds.six52 (r3050 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h7) (Seeds.swap_first h81) h66 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h124) (Seeds.swap_first h43))
    (fun h29 => t7020 ctx m h0 h7 h14 h29 h34 h43 h66 h81 h124)

theorem t7022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => ctx.cL617 (r1478 m) (Seeds.swap_first h66) h63 h0 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h124) h29)

theorem t7023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL456 (r158 m) h66 h61 h0 (Seeds.swap_first h83) (Seeds.swap_last h14) (Seeds.swap_first h34) (Seeds.swap_last h43))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t7022 ctx m h0 h7 h34 h43 h63 h66 h83 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL342 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_first h65) (Seeds.swap_last h66))

theorem t7024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t7021 ctx m h0 h7 h14 h34 h43 h66 h81 h124)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t7023 ctx m h0 h7 h14 h34 h43 h66 h83 h124)

theorem L491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h124 : W124 m) : False :=
  t7024 ctx m h0 h7 h14 h34 h43 h66 h124

theorem t7025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h98 : W98 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => ctx.cL656 m h0 h7 h14 h29 h34 h98 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL391 m h0 h7 h14 h34 h67 h124)
    (fun h125 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL138 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h81) (Seeds.swap_last h25) (Seeds.swap_last h67) (Seeds.swap_last h0))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL87 m h0 h7 h14 h27 h67 h81)
    (fun h28 => ctx.cL12 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h98) h28)
    (fun h29 => t7025 ctx m h0 h7 h14 h29 h34 h62 h67 h98)

theorem t7027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t7026 ctx m h0 h7 h14 h34 h43 h62 h67 h81 h98)
    (fun h63 => ctx.cL218 (r126 m) h7 h0 h63 h43 h34 (Seeds.swap_last h98))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL448 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h34) (Seeds.swap_last h43))

theorem t7028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL284 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_last h25) h14 (Seeds.swap_last h0) h156 (Seeds.swap_first h130))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL670 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h67 h27 h34)
    (fun h28 => ctx.cL12 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h98) h28)
    (fun h29 => Seeds.six35 (r1806 m) (Seeds.swap_last h130) (Seeds.swap_last h83) (Seeds.swap_first h29) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14) h67)

theorem t7029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t7028 ctx m h0 h7 h14 h34 h43 h62 h67 h83 h98 h130 h156)
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.six11 (r2910 m) h67 (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_first h62) h83 (Seeds.swap_last h98))
    (fun h161 => ctx.cL507 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) (Seeds.swap_first h130) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch21 m
    (fun h126 => ctx.cL498 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_last h62) (Seeds.swap_last h0) (Seeds.swap_first h83) (Seeds.swap_first h126))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL186 m h0 h7 h14 h43 h67 h129)
    (fun h130 => t7029 ctx m h0 h7 h14 h34 h43 h62 h67 h83 h98 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t7030 ctx m h0 h7 h14 h34 h43 h62 h67 h83 h98)
    (fun h63 => ctx.cL218 (r126 m) h7 h0 h63 h43 h34 (Seeds.swap_last h98))
    (fun h64 => ctx.cL318 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h43) (Seeds.swap_first h83) h14 (Seeds.swap_first h64) (Seeds.swap_last h0))
    (fun h65 => ctx.cL448 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h34) (Seeds.swap_last h43))

theorem t7032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t7027 ctx m h0 h7 h14 h34 h43 h67 h81 h98)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t7031 ctx m h0 h7 h14 h34 h43 h67 h83 h98)

theorem L696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) : False :=
  t7032 ctx m h0 h7 h14 h34 h43 h67 h98

theorem t7033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h83 : W83 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL342 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h34))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL141 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_first h161) (Seeds.swap_first h43))

theorem t7034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t7033 ctx m h0 h7 h14 h25 h34 h43 h62 h83 h127 h138)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h65 => ctx.cL602 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h65) h138 (Seeds.swap_last h127))

theorem t7035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h65 => ctx.cL209 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h65) h138 (Seeds.swap_last (Seeds.swap_first h157)))

theorem t7036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h157 => t7035 ctx m h0 h7 h14 h25 h43 h83 h138 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL342 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h34))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL573 (r288 m) (Seeds.swap_last h25) (Seeds.swap_last h7) (Seeds.swap_last h161) (Seeds.swap_last h130))

theorem t7037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t7034 ctx m h0 h7 h14 h25 h34 h43 h83 h127 h138)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t7036 ctx m h0 h7 h14 h25 h34 h43 h83 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7038 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL466 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_first h130) (Seeds.swap_last h138) (Seeds.swap_last h29) (Seeds.swap_last h66))
    (fun h157 => ctx.cL286 m h0 h7 h14 h29 h138 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL342 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h34))
    (fun h160 => ctx.cL456 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h160) (Seeds.swap_first h130) (Seeds.swap_last h43) (Seeds.swap_first h14) (Seeds.swap_last h66) (Seeds.swap_first h83))
    (fun h161 => ctx.cL498 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_first h161) (Seeds.swap_last h66) (Seeds.swap_last h29))

theorem t7039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t7038 ctx m h0 h7 h14 h29 h34 h43 h66 h83 h130 h138)
    (fun h67 => ctx.cL84 m h0 h7 h14 h29 h34 h67 h130)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five21 (r1634 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h69) h34 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t7040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL593 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last h138) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h130 => t7039 ctx m h0 h7 h14 h29 h34 h43 h83 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t7037 ctx m h0 h7 h14 h25 h34 h43 h83 h138)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL123 m h0 h7 h14 h27 h43 h83 h138)
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => t7040 ctx m h0 h7 h14 h29 h34 h43 h83 h138)

theorem L478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  t7041 ctx m h0 h7 h14 h34 h43 h83 h138

theorem t7042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL401 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h138) (Seeds.swap_first h66) (Seeds.swap_last h81))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six26 (r390 m) (Seeds.swap_first h81) h43 (Seeds.swap_last h7) h69 (Seeds.swap_first h127) (Seeds.swap_first h138))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL321 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h43) (Seeds.swap_first h71) (Seeds.swap_last h127) (Seeds.swap_last h138))

theorem t7043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t7042 ctx m h0 h7 h14 h34 h43 h81 h127 h138)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => L478 ctx m h0 h7 h14 h34 h43 h83 h138)

theorem L341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h127 : W127 m) (h138 : W138 m) : False :=
  t7043 ctx m h0 h7 h14 h34 h43 h127 h138

theorem t7044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL154 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h141) (Seeds.swap_last h0))
    (fun h98 => ctx.cL575 (r246 m) h25 (Seeds.swap_last h0) h98 h14 (Seeds.swap_last h161) (Seeds.swap_first h141))
    (fun h99 => ctx.cL637 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_last h99) h7)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => ctx.cL547 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_first h101) (Seeds.swap_last h141))

theorem t7045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL530 (r1044 m) (Seeds.swap_last h156) (Seeds.swap_last h34) (Seeds.swap_first h25) h7 h71)
    (fun h157 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL20 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 h159)
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => t7044 ctx m h0 h7 h14 h25 h34 h71 h126 h141 h161)

theorem t7046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t7045 ctx m h0 h7 h14 h25 h34 h71 h126 h141)
    (fun h26 => ctx.cL170 m h0 h7 h14 h26 h34 h71 h126)
    (fun h27 => ctx.cL83 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h126 h71)
    (fun h28 => ctx.cL611 m h0 h7 h14 h28 h34 h71 h126)
    (fun h29 => ctx.cL610 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_last h126) h7 h29)

theorem L615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) (h141 : W141 m) : False :=
  t7046 ctx m h0 h7 h14 h34 h71 h126 h141

theorem t7047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.six39 (r2966 m) (Seeds.swap_last h0) (Seeds.swap_first h138) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h71) (Seeds.swap_last h7))
    (fun h139 => Seeds.unit6 (r2552 m) h159 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h140 => Seeds.six25 (r84 m) h34 (Seeds.swap_last h127) h0 (Seeds.swap_first h71) h14 (Seeds.swap_last h140))
    (fun h141 => ctx.cL7 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h159 h141 (Seeds.swap_first h7))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h127 : W127 m) (h159 : W159 m) : False :=
  t7047 ctx m h0 h7 h14 h34 h71 h127 h159

theorem t7048 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h157 => Seeds.unit72 (r3493 m) (Seeds.swap_last (Seeds.swap_first h27)) h14 h35 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h157))
    (fun h158 => ctx.cL591 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h184))
    (fun h159 => ctx.cL164 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t7049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.six26 (r3128 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h79) (Seeds.swap_last h25) h35 (Seeds.swap_last h14))
    (fun h26 => Seeds.six5 (r198 m) (Seeds.swap_last h141) h7 (Seeds.swap_first h101) (Seeds.swap_last h26) h79 (Seeds.swap_last h14))
    (fun h27 => t7048 ctx m h7 h14 h27 h35 h42 h79 h101 h141 h184)
    (fun h28 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))
    (fun h29 => Seeds.unit6 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t7050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL642 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h141 => t7049 ctx m h0 h7 h14 h35 h42 h79 h101 h141 h184)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h157 => ctx.cL672 (r4154 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h42) (Seeds.swap_last h66))
    (fun h158 => Seeds.unit59 (r230 m) (Seeds.swap_last h158) h66 h101 h0 h81)
    (fun h159 => ctx.cL126 (r482 m) h14 (Seeds.swap_last h42) h81 (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h184))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t7052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t7051 ctx m h0 h14 h35 h42 h66 h81 h101 h139 h184)
    (fun h140 => ctx.cL602 (r4154 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h66) (Seeds.swap_last h0))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h139 : W139 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.six52 (r60 m) (Seeds.swap_last h158) (Seeds.swap_first h35) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h184)) h42 h25 h14)
    (fun h26 => ctx.cL73 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) (Seeds.swap_first h14) (Seeds.swap_first h26) h7)
    (fun h27 => ctx.cL87 m h0 h7 h14 h27 h67 h81)
    (fun h28 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))
    (fun h29 => Seeds.unit6 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t7054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t7053 ctx m h0 h7 h14 h35 h42 h67 h81 h101 h139 h158 h184)
    (fun h159 => ctx.cL126 (r482 m) h14 (Seeds.swap_last h42) h81 (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h184))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t7055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h140 : W140 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL8 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 h184)
    (fun h121 => Seeds.six58 (r878 m) (Seeds.swap_last h63) h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h101)) h159 h121 (Seeds.swap_last h35) (Seeds.swap_first h14))
    (fun h122 => ctx.cL20 (r1112 m) h122 (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h123 => ctx.cL20 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h184 h140)
    (fun h124 => ctx.cL342 (r4154 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => ctx.cL73 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h125)) h184)

theorem t7056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h140 : W140 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => ctx.cL483 (r2912 m) (Seeds.swap_first h62) (Seeds.swap_first h81) h101 (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h140)) h35)
    (fun h63 => t7055 ctx m h0 h7 h14 h35 h63 h67 h81 h101 h140 h159 h184)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL391 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h101) (Seeds.swap_last h184) (Seeds.swap_first h81) (Seeds.swap_last h0))

theorem t7057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h157 => ctx.cL49 (r368 m) h26 h42 (Seeds.swap_last h7) h101 h14 (Seeds.swap_first h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t7056 ctx m h0 h7 h14 h26 h35 h67 h81 h101 h140 h159 h184)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t7058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL573 (r126 m) h7 h25 h140 h184)
    (fun h26 => t7057 ctx m h0 h7 h14 h26 h35 h42 h67 h81 h101 h140 h184)
    (fun h27 => ctx.cL87 m h0 h7 h14 h27 h67 h81)
    (fun h28 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))
    (fun h29 => Seeds.unit6 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t7059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t7054 ctx m h0 h7 h14 h35 h42 h67 h81 h101 h139 h184)
    (fun h140 => t7058 ctx m h0 h7 h14 h35 h42 h67 h81 h101 h140 h184)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h81 : W81 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t7052 ctx m h0 h7 h14 h35 h42 h66 h81 h101 h184)
    (fun h67 => t7059 ctx m h0 h7 h14 h35 h42 h67 h81 h101 h184)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit52 (r2474 m) (Seeds.swap_last (Seeds.swap_first h69)) h184 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h81))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t7061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h62 : W62 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL573 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h0) (Seeds.swap_last h184) (Seeds.swap_last h140))
    (fun h141 => ctx.cL282 (r168 m) (Seeds.swap_last h7) h62 (Seeds.swap_last h14) h101 h141 h184)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h140 => ctx.cL498 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h140) (Seeds.swap_first h184) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h141 => Seeds.six49 (r2336 m) (Seeds.swap_last h82) (Seeds.swap_first h42) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t7063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h82 : W82 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => t7061 ctx m h0 h7 h14 h42 h62 h101 h184)
    (fun h63 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit6 (r2004 m) (Seeds.swap_last h82) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h65 => t7062 ctx m h0 h7 h14 h35 h42 h65 h82 h184)

theorem t7064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t7050 ctx m h0 h7 h14 h35 h42 h79 h101 h184)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t7060 ctx m h0 h7 h14 h35 h42 h81 h101 h184)
    (fun h82 => t7063 ctx m h0 h7 h14 h35 h42 h82 h101 h184)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h101 : W101 m) (h184 : W184 m) : False :=
  t7064 ctx m h0 h7 h14 h35 h42 h101 h184

theorem t7065 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h83 : W83 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six64 (r320 m) h98 h35 (Seeds.swap_last h43) (Seeds.swap_first h83) (Seeds.swap_last h14) (Seeds.swap_last h67))
    (fun h99 => Seeds.unit59 (r350 m) (Seeds.swap_last h140) h67 h83 (Seeds.swap_last h0) h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t7066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL68 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h140 h43 (Seeds.swap_first h35))
    (fun h82 => L478 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h82 h67 h35 (Seeds.swap_first h126))
    (fun h83 => t7065 ctx m h0 h14 h35 h43 h67 h83 h140)

theorem t7067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL186 (r126 m) h7 h0 (Seeds.swap_last h14) h67 h43 h139)
    (fun h140 => t7066 ctx m h0 h7 h14 h35 h43 h67 h126 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h126 : W126 m) : False :=
  t7067 ctx m h0 h7 h14 h35 h43 h67 h126

theorem t7068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h138 : W138 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL46 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h83 (Seeds.swap_last h98) (Seeds.swap_first h138))
    (fun h64 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t7069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h98 : W98 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => t7068 ctx m h0 h7 h14 h28 h35 h43 h83 h98 h130 h138 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL408 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h183) (Seeds.swap_last h138) (Seeds.swap_last h28))
    (fun h184 => ctx.cL575 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h98) (Seeds.swap_first h0) (Seeds.swap_last h28))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t7070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL394 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) h138 (Seeds.swap_first h35) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL404 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h138) (Seeds.swap_last h28))
    (fun h130 => t7069 ctx m h0 h7 h14 h28 h35 h43 h83 h98 h124 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.five13 (r2318 m) (Seeds.swap_first h121) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h98) (Seeds.swap_first h43))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t7070 ctx m h0 h7 h14 h28 h35 h43 h83 h98 h124 h138)
    (fun h125 => ctx.cL654 m h0 h7 h14 h43 h125 h138)

theorem t7072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL498 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_last h25) (Seeds.swap_last h7) (Seeds.swap_first h35) h138)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL123 m h0 h7 h14 h27 h43 h83 h138)
    (fun h28 => t7071 ctx m h0 h7 h14 h28 h35 h43 h83 h98 h138)
    (fun h29 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t7073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h99 : W99 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL123 m h0 h7 h14 h27 h43 h83 h138)
    (fun h28 => ctx.cL650 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h14 (Seeds.swap_first h129) h99)
    (fun h29 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t7074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL394 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) h138 (Seeds.swap_first h35) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t7073 ctx m h0 h7 h14 h35 h43 h83 h99 h129 h138)
    (fun h130 => Seeds.unit59 (r468 m) (Seeds.swap_last h130) h43 h35 (Seeds.swap_last h7) (Seeds.swap_first h99))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL187 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 h96 (Seeds.swap_last h7) h138 h14 (Seeds.swap_first h35))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t7072 ctx m h0 h7 h14 h35 h43 h83 h98 h138)
    (fun h99 => t7074 ctx m h0 h7 h14 h35 h43 h83 h99 h138)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  t7075 ctx m h0 h7 h14 h35 h43 h83 h138

theorem t7076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h45 : W45 m) (h67 : W67 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL309 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h67 (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => L478 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h82 h67 h35 (Seeds.swap_first h126))
    (fun h83 => L481 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h83 h67 h35 (Seeds.swap_first h126))

theorem L566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h45 : W45 m) (h67 : W67 m) (h126 : W126 m) : False :=
  t7076 ctx m h0 h7 h14 h35 h45 h67 h126

theorem t7077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h66 : W66 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL532 (r902 m) h138 h122 (Seeds.swap_first h7) h161 (Seeds.swap_first h25) (Seeds.swap_first h184))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL494 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h14 h138 h66)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => ctx.cL579 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) h161 (Seeds.swap_last (Seeds.swap_first h7)) h138 (Seeds.swap_last h184) (Seeds.swap_first h66))

theorem t7078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h62 : W62 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t7077 ctx m h0 h7 h14 h34 h66 h122 h138 h161 h184)
    (fun h67 => ctx.cL516 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL52 (r1112 m) h122 h138 h161 (Seeds.swap_first h14) (Seeds.swap_last h184) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t7079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six62 (r168 m) h129 h161 h62 h33 (Seeds.swap_last h14) (Seeds.swap_first h138))
    (fun h34 => t7078 ctx m h0 h7 h14 h34 h62 h122 h138 h161 h184)
    (fun h35 => Seeds.unit61 (r2041 m) h122 h129 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h161) h35)

theorem t7080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL344 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t7079 ctx m h0 h7 h14 h62 h122 h129 h138 h161 h184)
    (fun h130 => Seeds.unit52 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) h122 (Seeds.swap_first h161))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7081 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t7080 ctx m h0 h7 h14 h62 h122 h138 h161 h184)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  t7081 ctx m h0 h7 h14 h122 h138 h161 h184

theorem t7082 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h141 => Seeds.six25 (r722 m) h7 h79 (Seeds.swap_last (Seeds.swap_first h42)) h141 h15 h66)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.six42 (r3248 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h143) (Seeds.swap_last h130) (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_first h15) (Seeds.swap_last h7))

theorem t7083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.six5 (r872 m) (Seeds.swap_first h66) (Seeds.swap_last h15) (Seeds.swap_first h25) (Seeds.swap_first h42) (Seeds.swap_first h0) h127)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t7082 ctx m h0 h7 h15 h42 h65 h66 h79 h123 h130)
    (fun h131 => ctx.cL464 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h42 (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t7084 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) : False :=
  branch20 m
    (fun h120 => ctx.cL12 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h120)) h25)
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t7083 ctx m h0 h7 h15 h25 h42 h65 h66 h79 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t7085 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h66 : W66 m) (h79 : W79 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.six64 m h7 h15 h79 h64 h66 h0)
    (fun h65 => t7084 ctx m h0 h7 h15 h25 h42 h65 h66 h79)

theorem L444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h66 : W66 m) (h79 : W79 m) : False :=
  t7085 ctx m h0 h7 h15 h25 h42 h66 h79

theorem t7086 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h79 : W79 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem L316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h79 : W79 m) : False :=
  t7086 ctx m h0 h7 h15 h26 h32 h46 h79

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L434 ctx, L491 ctx, L696 ctx, L478 ctx, L341 ctx, L615 ctx, L395 ctx, L560 ctx, L407 ctx, L481 ctx, L566 ctx, L337 ctx, L444 ctx, L316 ctx⟩

end SevenDirections.Checked.B89
