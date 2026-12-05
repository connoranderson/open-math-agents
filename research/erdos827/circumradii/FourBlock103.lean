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
import FourLabels30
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

/-! Conditional deductions for the seven-point chord proof, block 104. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B103

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL27 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W161 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL293 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W99 m → W126 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL283 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W121 m → W139 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL217 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W80 m → W143 m → False
  cL156 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W65 m → W66 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL598 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W127 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL379 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W126 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  cL380 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W122 m → W129 m → False
  cL501 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W181 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL454 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W182 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL628 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W63 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL605 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W143 m → W160 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  cL608 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W180 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL479 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W120 m → W181 m → False
  cL349 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W127 m → W143 m → False
  cL373 : ∀ m : Model G, W0 m → W7 m → W31 m → W138 m → W160 m → W181 m → False
  cL647 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W71 m → W126 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL389 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W71 m → W127 m → False
  cL615 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W126 m → W141 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL367 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W64 m → W66 m → False
  cL332 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W66 m → False
  cL322 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W69 m → W82 m → W127 m → False
  cL707 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W121 m → W182 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL954 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W180 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL820 : ∀ m : Model G, W0 m → W8 m → W67 m → W123 m → W142 m → False
  cL988 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W47 m → False
  cL719 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W126 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  ct8087 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W69 m → W126 m → W156 m → False
  ct8089 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W126 m → W156 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1025 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W126 m → W156 m → False
  cL911 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W99 m → W126 m → False
  cL972 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W122 m → W141 m → False
  cL885 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W157 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL862 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W70 m → W139 m → False
  cL817 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W71 m → W127 m → False
  cL971 : ∀ m : Model G, W0 m → W7 m → W14 m → W100 m → W124 m → W127 m → False
  cL809 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W126 m → W184 m → False
  cL889 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W140 m → W183 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL1048 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W44 m → W67 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL858 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W67 m → False
  cL734 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W96 m → W131 m → False
  ct8164 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W31 m → W47 m → W70 m → W100 m → False

theorem t8090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.ct8087 m h0 h7 h14 h31 h69 h126 h156)
    (fun h70 => Seeds.unit61 (r694 m) (Seeds.swap_first h70) (Seeds.swap_last h31) h14 (Seeds.swap_last h126) (Seeds.swap_first h156))
    (fun h71 => ctx.ct8089 m h0 h7 h14 h31 h71 h126 h156)

theorem L1025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h126 : W126 m) (h156 : W156 m) : False :=
  t8090 ctx m h0 h7 h14 h31 h126 h156

theorem t8091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last (Seeds.swap_first h42)) h99)
    (fun h43 => ctx.cL20 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h99) h33)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL203 m h0 h7 h14 h33 h45 h126)
    (fun h46 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h47 => ctx.cL20 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))

theorem L911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h99 : W99 m) (h126 : W126 m) : False :=
  t8091 ctx m h0 h7 h14 h33 h99 h126

theorem t8092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h33 : W33 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit74 (r4245 m) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h45) (Seeds.swap_first h62))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => ctx.cL342 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h45 h98)
    (fun h99 => ctx.cL465 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h33))
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t8093 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL278 (r84 m) (Seeds.swap_last h42) h14 h33 h7 h62 (Seeds.swap_first h141))
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t8092 ctx m h0 h33 h45 h62 h122 h141)
    (fun h46 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h47 => ctx.cL293 (r168 m) (Seeds.swap_last h7) h62 (Seeds.swap_last h14) h47 h33 h141)

theorem t8094 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t8093 ctx m h0 h7 h14 h33 h62 h122 h141)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h122 : W122 m) (h141 : W141 m) : False :=
  t8094 ctx m h0 h7 h14 h33 h122 h141

theorem t8095 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h69 : W69 m) (h81 : W81 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five37 (r1974 m) (Seeds.swap_last h69) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h61) (Seeds.swap_last h157))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))

theorem t8096 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL342 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h138) (Seeds.swap_first h83))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => ctx.cL957 (r1280 m) (Seeds.swap_last h140) (Seeds.swap_last h157) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h141 => ctx.cL312 (r84 m) (Seeds.swap_last h42) h14 h7 h69 (Seeds.swap_last h61) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8097 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h42 : W42 m) (h69 : W69 m) (h83 : W83 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8096 ctx m h7 h14 h34 h42 h61 h69 h83 h157)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL748 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h42 h34)
    (fun h65 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8098 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL539 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h157)
    (fun h28 => ctx.cL639 m h0 h7 h14 h28 h34 h69)
    (fun h29 => Seeds.unit73 (r3400 m) h83 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8099 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h69 : W69 m) (h83 : W83 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8098 ctx m h0 h7 h14 h34 h43 h61 h69 h83 h157)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL954 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 (Seeds.swap_last h14) h43 (Seeds.swap_first h157))
    (fun h65 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8100 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h83 : W83 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t8097 ctx m h0 h7 h14 h34 h42 h69 h83 h157)
    (fun h43 => t8099 ctx m h0 h7 h14 h34 h43 h69 h83 h157)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8101 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t8095 ctx m h0 h7 h69 h81 h157)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t8100 ctx m h0 h7 h14 h34 h69 h83 h157)

theorem L885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h157 : W157 m) : False :=
  t8101 ctx m h0 h7 h14 h34 h69 h157

theorem t8102 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h71 : W71 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cK69 (r26 m) (Seeds.swap_last h0) h31 h14 h71 h130)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit72 (r2050 m) (Seeds.swap_last h71) (Seeds.swap_last h42) (Seeds.swap_first h33) (Seeds.swap_first h7) (Seeds.swap_last h130))
    (fun h34 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h71 : W71 m) (h130 : W130 m) : False :=
  t8102 ctx m h0 h7 h14 h42 h71 h130

theorem t8103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL322 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h81) (Seeds.swap_last h139) (Seeds.swap_last h96) (Seeds.swap_last h43) h63)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL154 (r1688 m) h63 (Seeds.swap_last h70) h0 h185 (Seeds.swap_first h139) h98)
    (fun h99 => ctx.cL647 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_last h43) (Seeds.swap_last h99) (Seeds.swap_last h139) h7)
    (fun h100 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t8104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit66 (r865 m) h43 h181 (Seeds.swap_last h70) h14)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL608 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h70) h81 (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h184 => ctx.cL604 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139) (Seeds.swap_first h184) h70 (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h185 => t8103 ctx m h0 h7 h14 h43 h63 h70 h81 h139 h185)

theorem t8105 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL954 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_last h43) h7 (Seeds.swap_first h120))
    (fun h121 => ctx.cL429 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h121)) h70 h0)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL380 (r126 m) h7 h0 (Seeds.swap_last h14) h70 h123 h139)
    (fun h124 => ctx.cL283 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h70 h124 h129)
    (fun h125 => ctx.cL957 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_last h43) h7 (Seeds.swap_last h125))

theorem t8106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => ctx.cL98 (r126 m) h7 h0 (Seeds.swap_first h65) h70 h139 (Seeds.swap_first h126))
    (fun h127 => ctx.cL211 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h139) (Seeds.swap_last h43) h0)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t8105 ctx m h0 h7 h14 h43 h65 h70 h81 h129 h139)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL645 (r126 m) h7 h0 h61 h70 h43 h139)
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t8104 ctx m h0 h7 h14 h43 h63 h70 h81 h139)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t8106 ctx m h0 h7 h14 h43 h65 h70 h81 h139)

theorem t8108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h70 : W70 m) (h83 : W83 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL645 (r126 m) h7 h0 h61 h70 h43 h139)
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL615 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_first h83) (Seeds.swap_last h43) (Seeds.swap_last h139) h7 h63)
    (fun h64 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h65 => ctx.cL16 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65) h0)

theorem t8109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h70 : W70 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t8107 ctx m h0 h7 h14 h43 h70 h81 h139)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t8108 ctx m h0 h7 h14 h43 h70 h83 h139)

theorem L862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h70 : W70 m) (h139 : W139 m) : False :=
  t8109 ctx m h0 h7 h14 h43 h70 h139

theorem t8110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h71 : W71 m) (h81 : W81 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six25 (r966 m) (Seeds.swap_first h31) h71 h127 h14 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => ctx.cL511 (r26 m) (Seeds.swap_last h0) h31 h14 h71 (Seeds.swap_last h62) h81)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL347 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 (Seeds.swap_last h14) h127 h47)
    (fun h65 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t8111 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL753 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h47 h127)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t8110 ctx m h0 h7 h14 h27 h31 h47 h71 h81 h127)
    (fun h82 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8112 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL637 m h0 h7 h26 h47 h127)
    (fun h27 => t8111 ctx m h0 h7 h14 h27 h31 h47 h71 h127)
    (fun h28 => ctx.cL389 m h0 h7 h14 h28 h31 h71 h127)
    (fun h29 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t8113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL820 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h71) h25 h7)
    (fun h26 => ctx.cL637 m h0 h7 h26 h47 h127)
    (fun h27 => ctx.cL988 m h0 h7 h14 h27 h34 h47)
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t8114 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8112 ctx m h0 h7 h14 h31 h47 h71 h127)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t8113 ctx m h0 h7 h14 h34 h47 h71 h127)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h71 : W71 m) (h127 : W127 m) : False :=
  t8114 ctx m h0 h7 h14 h47 h71 h127

theorem t8115 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h63 : W63 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL342 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 (Seeds.swap_first h63) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL12 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h81 (Seeds.swap_last h100))
    (fun h82 => ctx.cL598 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h100) (Seeds.swap_last h127) h0)
    (fun h83 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))

theorem t8116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h100 : W100 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL715 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h79 h31)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL832 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h127) h0)
    (fun h82 => ctx.cL598 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h100) (Seeds.swap_last h127) h0)
    (fun h83 => ctx.cL804 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h83 h31)

theorem t8117 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r992 m) h127 h138 (Seeds.swap_first h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t8116 ctx m h0 h7 h14 h31 h65 h100 h127 h138 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.six73 (r26 m) h7 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h138) h31 h127 h65 h100)

theorem t8118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => t8117 ctx m h0 h7 h14 h31 h65 h100 h124 h127 h138)
    (fun h139 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => ctx.cL331 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8119 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six5 (r84 m) (Seeds.swap_last h127) h0 (Seeds.swap_first h100) (Seeds.swap_last h61) h31 h14)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t8115 ctx m h0 h7 h14 h31 h63 h100 h124 h127)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t8118 ctx m h0 h7 h14 h31 h65 h100 h124 h127)

theorem t8120 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => L885 ctx m h0 h7 h14 h34 h69 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL597 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL160 (r4032 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0))

theorem t8121 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => ctx.cK69 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_first h127))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t8120 ctx m h0 h7 h14 h34 h69 h100 h124 h127)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t8122 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8119 ctx m h0 h7 h14 h31 h100 h124 h127)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t8121 ctx m h0 h7 h14 h34 h100 h124 h127)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h100 : W100 m) (h124 : W124 m) (h127 : W127 m) : False :=
  t8122 ctx m h0 h7 h14 h100 h124 h127

theorem t8123 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h45 : W45 m) (h62 : W62 m) (h69 : W69 m) (h82 : W82 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL619 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h62) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => ctx.cL175 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h7) (Seeds.swap_last h69) (Seeds.swap_last h45) (Seeds.swap_first h98))
    (fun h99 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => ctx.cL282 (r168 m) (Seeds.swap_last h7) h62 (Seeds.swap_last h14) h101 h141 h184)

theorem t8124 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h69 : W69 m) (h82 : W82 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cK69 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_first h141))
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t8123 ctx m h0 h7 h14 h45 h62 h69 h82 h122 h126 h141 h184)
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => ctx.cL1058 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 (Seeds.swap_first h0) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t8125 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h69 : W69 m) (h82 : W82 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t8124 ctx m h0 h7 h14 h62 h69 h82 h122 h126 h141 h184)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t8126 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h82 : W82 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL141 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0) (Seeds.swap_first h184) (Seeds.swap_first h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t8125 ctx m h0 h7 h14 h69 h82 h122 h126 h141 h184)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t8127 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => t8126 ctx m h0 h7 h14 h82 h122 h126 h141 h184)
    (fun h83 => ctx.cL525 (r3408 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) h0)

theorem t8128 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => ctx.cL20 (r1112 m) h122 (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h141 => t8127 ctx m h0 h7 h14 h122 h126 h141 h184)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h126 : W126 m) (h184 : W184 m) : False :=
  t8128 ctx m h0 h7 h14 h122 h126 h184

theorem t8129 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h98 : W98 m) (h122 : W122 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL628 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_first h160))
    (fun h127 => Seeds.unit6 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r2783 m) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)) h98 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h130 => Seeds.six33 (r3758 m) (Seeds.swap_first h14) h122 (Seeds.swap_first h130) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h7) (Seeds.swap_first h140))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8130 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL349 (r390 m) h62 (Seeds.swap_last h7) h96 (Seeds.swap_last h14) (Seeds.swap_first h183) (Seeds.swap_last h140))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => t8129 ctx m h0 h7 h14 h29 h62 h98 h122 h140 h160 h183)
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL319 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h101) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t8131 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL505 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) (Seeds.swap_last h7) (Seeds.swap_first h183) (Seeds.swap_last h160))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL452 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) h160 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last h140))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t8130 ctx m h0 h7 h14 h29 h62 h122 h140 h160 h183)

theorem t8132 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cK69 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h161) h183)
    (fun h127 => Seeds.unit6 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL707 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h130 => ctx.cL4 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8133 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.six26 (r2546 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h183) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h0)) h14 (Seeds.swap_last h140))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => t8131 ctx m h0 h7 h14 h62 h122 h140 h160 h183)
    (fun h161 => t8132 ctx m h0 h7 h14 h122 h140 h161 h183)

theorem t8134 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t8133 ctx m h0 h7 h14 h62 h122 h140 h183)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h140 : W140 m) (h183 : W183 m) : False :=
  t8134 ctx m h0 h7 h14 h122 h140 h183

theorem t8135 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h61 : W61 m) (h68 : W68 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL460 (r396 m) h79 (Seeds.swap_last h7) h42 h27 (Seeds.swap_first h15) (Seeds.swap_first h124))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL20 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_first h81))
    (fun h82 => ctx.cL373 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_first h35) (Seeds.swap_last h7) (Seeds.swap_first h27) (Seeds.swap_last h124))
    (fun h83 => ctx.cL367 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h83 h27 h42)

theorem t8136 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h68 : W68 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six64 (r126 m) h0 (Seeds.swap_first h15) h31 h27 h42 h7)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => t8135 ctx m h0 h7 h15 h27 h35 h42 h61 h68 h124)

theorem t8137 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL460 (r396 m) h79 (Seeds.swap_last h7) h42 h27 (Seeds.swap_first h15) (Seeds.swap_first h124))
    (fun h80 => ctx.cL954 (r3638 m) (Seeds.swap_first h80) (Seeds.swap_first h70) (Seeds.swap_last h42) (Seeds.swap_last h7) (Seeds.swap_last h124))
    (fun h81 => ctx.cL20 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL367 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h83 h27 h42)

theorem t8138 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r3207 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => t8136 ctx m h0 h7 h15 h27 h42 h61 h68 h124)
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => t8137 ctx m h0 h7 h15 h27 h42 h61 h70 h124)
    (fun h71 => ctx.cL332 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h71 h27 h42)

theorem t8139 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8138 ctx m h0 h7 h15 h27 h42 h61 h124)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))

theorem L716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h124 : W124 m) : False :=
  t8139 ctx m h0 h7 h15 h27 h42 h124

theorem t8140 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h44 : W44 m) (h67 : W67 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL379 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h44 h67)
    (fun h35 => ctx.cL247 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h67 h44 (Seeds.swap_first h35))

theorem L1048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h44 : W44 m) (h67 : W67 m) : False :=
  t8140 ctx m h0 h7 h15 h27 h44 h67

theorem t8141 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h45 : W45 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL11 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_last h27) (Seeds.swap_first h15))
    (fun h80 => ctx.cL329 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 h45)
    (fun h81 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => ctx.cL20 (r1932 m) h82 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h83 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem L717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h45 : W45 m) (h159 : W159 m) : False :=
  t8141 ctx m h0 h7 h15 h27 h45 h159

theorem t8142 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h67 : W67 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL143 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_last h64) (Seeds.swap_first h27) (Seeds.swap_first h15) (Seeds.swap_first h47))
    (fun h65 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))

theorem t8143 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h67 : W67 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t8142 ctx m h7 h15 h27 h32 h47 h67 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL592 (r126 m) h7 h0 h67 h47 (Seeds.swap_first h99))
    (fun h100 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8144 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h67 : W67 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t8143 ctx m h0 h7 h15 h27 h32 h47 h67)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL719 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47) h67)
    (fun h35 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem L858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h67 : W67 m) : False :=
  t8144 ctx m h0 h7 h15 h27 h47 h67

theorem t8145 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.six7 (r998 m) (Seeds.swap_first h43) (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h15) h120 h139)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL479 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) h122 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h96))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL302 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h158) (Seeds.swap_first h96) (Seeds.swap_last h131))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8146 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL654 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) h66 (Seeds.swap_last h0) (Seeds.swap_first h157) h131)
    (fun h158 => t8145 ctx m h0 h7 h15 h27 h43 h65 h66 h96 h131 h139 h158)
    (fun h159 => Seeds.five2 (r3966 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL145 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_first h27) h15 (Seeds.swap_last (Seeds.swap_first h161)))

theorem t8147 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r974 m) h27 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h43 => t8146 ctx m h0 h7 h15 h27 h32 h43 h65 h66 h96 h131 h139)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL249 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h45) (Seeds.swap_last h7))
    (fun h46 => ctx.cL20 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h47 => ctx.cL46 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h66) (Seeds.swap_first h47) h15 h7 (Seeds.swap_first h131))

theorem t8148 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t8147 ctx m h0 h7 h15 h27 h32 h65 h66 h96 h131 h139)
    (fun h140 => ctx.cL344 (r2222 m) (Seeds.swap_first h96) h65 h66 (Seeds.swap_first h182) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL501 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h27) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r648 m) h65 h131 h143)

theorem t8149 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h181))
    (fun h182 => t8148 ctx m h0 h7 h15 h27 h32 h65 h66 h96 h131 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t8150 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL217 (r126 m) h7 h0 (Seeds.swap_first h15) h62 h66 h32 (Seeds.swap_last h131))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL481 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) h66 (Seeds.swap_first h64) (Seeds.swap_last h0) h15 h131)
    (fun h65 => t8149 ctx m h0 h7 h15 h27 h32 h65 h66 h96 h131)

theorem t8151 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h96 : W96 m) (h131 : W131 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL396 m h0 h7 h15 h27 h79 h181)
    (fun h80 => ctx.cL283 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h7))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t8152 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => t8151 ctx m h0 h7 h15 h27 h65 h70 h96 h131 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t8153 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h70 : W70 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL27 (r168 m) (Seeds.swap_last h7) h62 h0 h70 h96 (Seeds.swap_last h131))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL342 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h70 h96)
    (fun h65 => t8152 ctx m h0 h7 h15 h27 h65 h70 h96 h131)

theorem t8154 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t8150 ctx m h0 h7 h15 h27 h32 h66 h96 h131)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => t8153 ctx m h0 h7 h15 h27 h70 h96 h131)
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t8155 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h64 : W64 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => ctx.cK69 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL479 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) h122 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h96))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => ctx.cL379 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h125 h131 (Seeds.swap_first h96))

theorem t8156 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h124 : W124 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL605 (r1010 m) (Seeds.swap_last h27) h157 (Seeds.swap_last h34) h65 (Seeds.swap_first h182) h66)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL64 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL804 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h124) h161 h15)

theorem t8157 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL479 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) h122 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h96))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t8156 ctx m h0 h15 h27 h34 h65 h66 h96 h124 h131 h182)
    (fun h125 => ctx.cL379 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h125 h131 (Seeds.swap_first h96))

theorem t8158 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h181))
    (fun h182 => t8157 ctx m h0 h7 h15 h27 h34 h65 h66 h96 h131 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t8159 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h66 : W66 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL309 (r302 m) h96 (Seeds.swap_last h62) h66 (Seeds.swap_last h0) (Seeds.swap_first h15) (Seeds.swap_last h131))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => t8155 ctx m h0 h7 h15 h27 h34 h64 h66 h96 h131)
    (fun h65 => t8158 ctx m h0 h7 h15 h27 h34 h65 h66 h96 h131)

theorem t8160 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t8159 ctx m h0 h7 h15 h27 h34 h66 h96 h131)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t8161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h96 : W96 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t8154 ctx m h0 h7 h15 h27 h32 h96 h131)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t8160 ctx m h0 h7 h15 h27 h34 h96 h131)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h96 : W96 m) (h131 : W131 m) : False :=
  t8161 ctx m h0 h7 h15 h27 h96 h131

theorem t8162 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h70 : W70 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five13 (r1256 m) h158 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => ctx.cL715 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8163 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h100 : W100 m) : False :=
  branch26 m
    (fun h156 => L734 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h31 (Seeds.swap_last h156) h65)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t8162 ctx m h7 h15 h28 h47 h70 h100 h158)
    (fun h159 => ctx.cL454 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8164 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h100 : W100 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL156 (r26 m) (Seeds.swap_last h0) h31 h28 h7 (Seeds.swap_first h47) h70 h61)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t8163 ctx m h0 h7 h15 h28 h31 h47 h65 h70 h100)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1025 ctx, L911 ctx, L972 ctx, L885 ctx, L733 ctx, L862 ctx, L817 ctx, L971 ctx, L809 ctx, L889 ctx, L716 ctx, L1048 ctx, L717 ctx, L858 ctx, L734 ctx, t8164 ctx⟩

end SevenDirections.Checked.B103
