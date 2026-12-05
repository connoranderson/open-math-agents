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
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 109. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B108

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL40 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W131 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL504 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W79 m → False
  cL334 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W181 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  cL330 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → W125 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL357 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W122 m → W160 m → False
  cL616 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W127 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL608 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W180 m → False
  cL314 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W99 m → W120 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL614 : ∀ m : Model G, W0 m → W8 m → W29 m → W100 m → W124 m → W182 m → False
  cL384 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W64 m → W130 m → False
  cL655 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W69 m → W126 m → W141 m → False
  cL430 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W98 m → W183 m → False
  cL615 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W126 m → W141 m → False
  cL442 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W44 m → W159 m → False
  cL378 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W121 m → W129 m → False
  cL322 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W69 m → W82 m → W127 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL985 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W139 m → False
  cL718 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W97 m → False
  cL996 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W139 m → False
  cL1046 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W67 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL864 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W185 m → False
  cL724 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W185 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL775 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W81 m → W123 m → False
  cL918 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W158 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL779 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W80 m → W123 m → False
  ct8460 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W69 m → W98 m → W120 m → W130 m → W156 m → False
  ct8461 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W69 m → W98 m → W120 m → W130 m → W156 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL723 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W156 m → False
  cL726 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W100 m → W125 m → False
  cL824 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W120 m → W159 m → False
  cL1032 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W101 m → W158 m → False
  cL997 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W142 m → W181 m → False
  cL976 : ∀ m : Model G, W0 m → W7 m → W26 m → W139 m → W161 m → W180 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL926 : ∀ m : Model G, W0 m → W7 m → W27 m → W43 m → W129 m → W140 m → False
  cL883 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W159 m → False
  cL1042 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W185 m → False
  cL1012 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W71 m → W124 m → False
  cL1014 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W185 m → False
  cL747 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → W130 m → False
  cL979 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W66 m → W160 m → False
  cL1041 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W97 m → W181 m → False
  cL991 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W181 m → False
  cL744 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W126 m → W185 m → False
  cL1044 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W128 m → W138 m → False
  cL745 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W129 m → W185 m → False
  ct8532 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W31 m → W65 m → W71 m → W130 m → W160 m → False

theorem t8462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.ct8460 m h0 h7 h14 h26 h61 h69 h98 h120 h130 h156)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL290 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h98) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h65 => ctx.ct8461 m h0 h7 h14 h26 h65 h69 h98 h120 h130 h156)

theorem t8463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8462 ctx m h0 h7 h14 h26 h69 h98 h120 h130 h156)
    (fun h15 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h16 => ctx.cL244 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_first h120) (Seeds.swap_last h26))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL103 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h46 => ctx.cL655 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h98 h46 (Seeds.swap_last (Seeds.swap_first h156)) h120)
    (fun h47 => ctx.cL753 (r314 m) (Seeds.swap_last h31) h98 (Seeds.swap_last h26) (Seeds.swap_first h47) h120)

theorem t8465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h69 : W69 m) (h98 : W98 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL103 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.five2 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h26) h47 h17)

theorem t8466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h69 : W69 m) (h98 : W98 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t8465 ctx m h0 h7 h17 h26 h34 h69 h98 h156)

theorem t8467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8464 ctx m h0 h7 h26 h31 h69 h98 h120 h156)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => t8466 ctx m h0 h7 h26 h34 h69 h98 h131 h156)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t8468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t8463 ctx m h0 h7 h26 h69 h98 h120 h130 h156)
    (fun h131 => t8467 ctx m h0 h7 h26 h69 h98 h120 h131 h156)

theorem t8469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t8468 ctx m h0 h7 h26 h69 h98 h120 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL173 m h0 h7 h26 h69 h98 h125)

theorem L723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h156 : W156 m) : False :=
  t8469 ctx m h0 h7 h26 h69 h98 h156

theorem t8470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL172 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t8470 ctx m h0 h7 h26 h69 h100 h125

theorem t8471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL597 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h159 h181)
    (fun h15 => ctx.cL404 (r722 m) (Seeds.swap_first h0) h15 h26 h159 h71)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => ctx.cL775 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h71) h159)
    (fun h130 => t8471 ctx m h0 h7 h26 h33 h71 h130 h159 h181)
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t8473 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL266 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) h71 (Seeds.swap_last h120) (Seeds.swap_first h159))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL650 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_first h120) (Seeds.swap_last h26) (Seeds.swap_last h14))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t8474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8473 ctx m h7 h14 h26 h47 h71 h120 h159 h181)
    (fun h15 => ctx.cL404 (r722 m) (Seeds.swap_first h0) h15 h26 h159 h71)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t8475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL853 (r368 m) h26 h42 h71 (Seeds.swap_first h159) (Seeds.swap_last h120))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL547 m h0 h7 h26 h44 h71)
    (fun h45 => ctx.cL105 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h159) (Seeds.swap_last h120) h34 (Seeds.swap_last h0))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t8474 ctx m h0 h7 h26 h47 h71 h120 h159 h181)

theorem t8476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => t8472 ctx m h0 h7 h26 h33 h71 h120 h159 h181)
    (fun h34 => t8475 ctx m h0 h7 h26 h34 h71 h120 h159 h181)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t8477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL592 (r2690 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h159) (Seeds.swap_last h0) (Seeds.swap_last h26))
    (fun h181 => t8476 ctx m h0 h7 h26 h71 h120 h159 h181)
    (fun h182 => ctx.cL160 (r4010 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h182) (Seeds.swap_last h159) (Seeds.swap_first h120) (Seeds.swap_last h26))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL973 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h26) h185 (Seeds.swap_last h71))

theorem L824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h71 : W71 m) (h120 : W120 m) (h159 : W159 m) : False :=
  t8477 ctx m h0 h7 h26 h71 h120 h159

theorem t8478 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h82 : W82 m) (h101 : W101 m) (h121 : W121 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL297 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last (Seeds.swap_first h65)) h121 h42 h101)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL321 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h101 (Seeds.swap_last h158) (Seeds.swap_last h121))
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h101 : W101 m) (h121 : W121 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL14 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit6 (r2004 m) (Seeds.swap_last h82) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h65 => t8478 ctx m h7 h26 h65 h82 h101 h121 h158)

theorem t8480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => t8479 ctx m h0 h7 h26 h82 h101 h121 h158)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL404 (r126 m) h7 h0 h82 h101 (Seeds.swap_last (Seeds.swap_first h125)))

theorem L1032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h101 : W101 m) (h158 : W158 m) : False :=
  t8480 ctx m h0 h7 h26 h82 h101 h158

theorem t8481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h70 : W70 m) (h127 : W127 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL616 m h0 h7 h26 h63 h70 h127)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => ctx.cL853 (r3180 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h70) (Seeds.swap_first h127))

theorem t8482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h70 : W70 m) (h127 : W127 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t8481 ctx m h0 h7 h15 h26 h44 h70 h127 h181)
    (fun h16 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t8483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h83 : W83 m) (h127 : W127 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL195 (r3918 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h26))
    (fun h70 => t8482 ctx m h0 h7 h26 h44 h70 h127 h142 h181)
    (fun h71 => ctx.cL163 (r126 m) h7 h0 h71 h142 h127)

theorem t8484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h127 : W127 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL6 (r60 m) h42 h7 (Seeds.swap_first h142) (Seeds.swap_last h127))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t8483 ctx m h0 h7 h26 h44 h83 h127 h142 h181)
    (fun h45 => ctx.cL342 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL637 m h0 h7 h26 h47 h127)

theorem t8485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h127 : W127 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL918 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t8484 ctx m h0 h7 h26 h83 h127 h142 h181)

theorem L997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h127 : W127 m) (h142 : W142 m) (h181 : W181 m) : False :=
  t8485 ctx m h0 h7 h26 h127 h142 h181

theorem t8486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL11 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h139))
    (fun h128 => Seeds.five0 (r504 m) h0 h26 (Seeds.swap_first h128) (Seeds.swap_first h161))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)
    (fun h131 => ctx.cL40 m h0 h7 h15 h26 h32 h46 h131)

theorem t8487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h15 => t8486 ctx m h0 h7 h15 h26 h32 h46 h139 h161 h180)
    (fun h16 => ctx.cL165 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h17 => ctx.cL32 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h180) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL918 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h42) (Seeds.swap_first h26) h180 (Seeds.swap_first h0))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL342 m h0 h7 h44 h139)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => t8487 ctx m h0 h7 h26 h32 h46 h139 h161 h180)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r254 m) h31 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h32 => t8488 ctx m h0 h7 h26 h32 h139 h161 h180)
    (fun h33 => ctx.cL342 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h26) (Seeds.swap_last h33))
    (fun h34 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))
    (fun h35 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem L976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  t8489 ctx m h0 h7 h26 h139 h161 h180

theorem t8490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) : False :=
  branch20 m
    (fun h120 => Seeds.six11 (r1616 m) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h0))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) : False :=
  t8490 ctx m h0 h7 h27 h42 h65 h67

theorem t8491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h43 : W43 m) (h62 : W62 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.six57 (r966 m) (Seeds.swap_last h140) h43 h27 (Seeds.swap_first h81) (Seeds.swap_first h96) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) h7 h161)
    (fun h82 => ctx.cL357 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit72 (r2821 m) (Seeds.swap_last (Seeds.swap_first h62)) h17 (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h96))

theorem t8492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h62 : W62 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL643 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h7) h122)
    (fun h15 => ctx.cL717 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h140 h122 (Seeds.swap_first h161))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t8491 ctx m h0 h7 h17 h27 h43 h62 h96 h122 h129 h140 h161)

theorem t8493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h62 : W62 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.five3 (r4128 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h160 => ctx.cL779 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) h160 h7 (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h161 => t8492 ctx m h0 h7 h27 h43 h62 h96 h122 h129 h140 h161)

theorem t8494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h62 : W62 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => ctx.cL103 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h140 (Seeds.swap_last h27) (Seeds.swap_first h43))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => t8493 ctx m h0 h7 h27 h43 h62 h96 h122 h129 h140)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h96 : W96 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r2264 m) h140 (Seeds.swap_first h96) h182 (Seeds.swap_first h27) h66)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.six62 (r2246 m) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) h71 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h27) (Seeds.swap_last h43))

theorem t8496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t8495 ctx m h0 h7 h27 h43 h96 h124 h129 h140 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r602 m) h27 h140 h184)
    (fun h185 => ctx.cL107 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 (Seeds.swap_first h129) (Seeds.swap_last h185))

theorem t8497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => ctx.cL103 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h140 (Seeds.swap_last h27) (Seeds.swap_first h43))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit74 (r2069 m) h122 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h0) (Seeds.swap_last h96))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t8496 ctx m h0 h7 h27 h43 h65 h96 h124 h129 h140)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h96 : W96 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t8494 ctx m h0 h7 h27 h43 h62 h96 h129 h140)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL584 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h43 (Seeds.swap_first h129) h64)
    (fun h65 => t8497 ctx m h0 h7 h27 h43 h65 h96 h129 h140)

theorem t8499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h83 : W83 m) (h99 : W99 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL154 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h7))
    (fun h15 => ctx.cL864 (r914 m) (Seeds.swap_last h15) h140 h129 (Seeds.swap_first h7) h43 (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL378 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h43) (Seeds.swap_first h7) (Seeds.swap_first h0))

theorem t8500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h99 : W99 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit60 (r1348 m) h129 h81 h99)
    (fun h82 => ctx.cL973 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h140 h27 (Seeds.swap_first h99))
    (fun h83 => t8499 ctx m h0 h7 h43 h83 h99 h129 h140)

theorem t8501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => t8498 ctx m h0 h7 h27 h43 h96 h129 h140)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h99 => t8500 ctx m h0 h7 h27 h43 h99 h129 h140)
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => ctx.cL704 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem L926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h43 : W43 m) (h129 : W129 m) (h140 : W140 m) : False :=
  t8501 ctx m h0 h7 h27 h43 h129 h140

theorem t8502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h44 : W44 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r494 m) h44 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL504 (r872 m) h120 h127 (Seeds.swap_first h0) h142 (Seeds.swap_first h7) (Seeds.swap_last h34))
    (fun h35 => ctx.cL442 m h0 h7 h15 h27 h35 h44 h159)

theorem t8503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t8502 ctx m h0 h7 h15 h27 h44 h120 h127 h142 h159)
    (fun h16 => ctx.cL957 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h127) (Seeds.swap_first h0) (Seeds.swap_first h65))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t8504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h120 : W120 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL451 (r126 m) h7 h0 (Seeds.swap_first h65) h44 (Seeds.swap_first h126))
    (fun h127 => t8503 ctx m h0 h7 h27 h44 h65 h120 h127 h142 h159)
    (fun h128 => ctx.cL506 (r3752 m) (Seeds.swap_first h128) (Seeds.swap_first h142) (Seeds.swap_last h159) (Seeds.swap_first h0) (Seeds.swap_first h7))
    (fun h129 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => ctx.cL507 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_first h7) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h27))

theorem t8505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t8504 ctx m h0 h7 h27 h44 h65 h120 h142 h159)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL34 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h7))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t8505 ctx m h0 h7 h27 h44 h65 h142 h159)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h159 : W159 m) : False :=
  t8506 ctx m h0 h7 h27 h44 h65 h159

theorem t8507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL548 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h185 h44 h27)
    (fun h16 => ctx.cL864 m h0 h7 h16 h27 h65 h185)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L1042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h185 : W185 m) : False :=
  t8507 ctx m h0 h7 h27 h44 h65 h185

theorem t8508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h44 : W44 m) (h71 : W71 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL806 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h71)) h44 h31)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL488 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h44 h124)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t8509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h71 : W71 m) (h124 : W124 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t8508 ctx m h0 h7 h15 h27 h44 h71 h124)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L1012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h71 : W71 m) (h124 : W124 m) : False :=
  t8509 ctx m h0 h7 h27 h44 h71 h124

theorem t8510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL548 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h185 h44 h27)
    (fun h16 => ctx.cL724 m h0 h7 h16 h27 h124 h185)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L1014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) (h185 : W185 m) : False :=
  t8510 ctx m h0 h7 h27 h44 h124 h185

theorem t8511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit107 (r2137 m) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h7) h130 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h97 => ctx.cL996 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47) h97)
    (fun h98 => ctx.cL384 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h120 h130 h7 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL330 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last h0) h65 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h47))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t8511 ctx m h0 h7 h27 h34 h47 h65 h120 h130)
    (fun h35 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t8513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => t8512 ctx m h0 h7 h27 h47 h65 h120 h130)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit60 (r685 m) h47 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h130 : W130 m) : False :=
  t8513 ctx m h0 h7 h27 h47 h65 h130

theorem t8514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h96 : W96 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL881 (r252 m) h31 (Seeds.swap_last h0) h66 h160 h141)
    (fun h32 => ctx.cL604 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_first h47) h15 (Seeds.swap_last h0) (Seeds.swap_first h160))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL298 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47) h160)
    (fun h35 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t8515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h80 : W80 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t8514 ctx m h0 h7 h15 h27 h47 h66 h96 h141 h160)
    (fun h97 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL973 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last h66))
    (fun h100 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL314 (r722 m) (Seeds.swap_first h0) h15 h27 h139 h160 h66)
    (fun h140 => ctx.cL220 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h0))
    (fun h141 => t8515 ctx m h0 h7 h15 h27 h47 h66 h80 h141 h160)
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five34 (r126 m) h0 h79 h27 h47 h160)
    (fun h80 => t8516 ctx m h0 h7 h15 h27 h47 h66 h80 h160)
    (fun h81 => Seeds.five17 (r2666 m) h160 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL615 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h66) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL258 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h160 (Seeds.swap_last (Seeds.swap_first h130)) h66 (Seeds.swap_last h47))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t8519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL947 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h120 h160 h96)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL430 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h66) (Seeds.swap_first h16) (Seeds.swap_last h80) h7 (Seeds.swap_last h122))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL154 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h32) h66 (Seeds.swap_last h47))
    (fun h125 => ctx.cL947 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h32)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t8520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h80 : W80 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t8519 ctx m h0 h7 h16 h27 h32 h47 h66 h80 h96 h127 h160)
    (fun h97 => ctx.cL608 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h32) (Seeds.swap_last h66) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL604 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_last h99) (Seeds.swap_first h160) (Seeds.swap_last h0))
    (fun h100 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five34 (r126 m) h0 h79 h27 h47 h160)
    (fun h80 => t8520 ctx m h0 h7 h16 h27 h32 h47 h66 h80 h127 h160)
    (fun h81 => ctx.cL614 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 (Seeds.swap_last h32) h66 (Seeds.swap_last h47) (Seeds.swap_first h81))
    (fun h82 => Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t8521 ctx m h0 h7 h16 h27 h32 h47 h66 h127 h160)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL322 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 (Seeds.swap_last h47) (Seeds.swap_first h129) h160 h66)
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t8523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8518 ctx m h0 h7 h16 h27 h31 h47 h66 h160)
    (fun h32 => t8522 ctx m h0 h7 h16 h27 h32 h47 h66 h160)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL298 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47) h160)
    (fun h35 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t8524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h15 => t8517 ctx m h0 h7 h15 h27 h47 h66 h160)
    (fun h16 => t8523 ctx m h0 h7 h16 h27 h47 h66 h160)
    (fun h17 => ctx.cL16 (r1448 m) (Seeds.swap_first h7) h17 h47 h27)

theorem L979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  t8524 ctx m h0 h7 h27 h47 h66 h160

theorem t8525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL718 m h0 h7 h14 h27 h47 h97)
    (fun h15 => ctx.cL334 m h0 h7 h15 h27 h47 h181)
    (fun h16 => ctx.cL704 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h17 => ctx.cL16 (r1448 m) (Seeds.swap_first h7) h17 h47 h27)

theorem t8526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h97 : W97 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL775 (r296 m) (Seeds.swap_last h61) h97 (Seeds.swap_first h27) (Seeds.swap_last h0) h47 (Seeds.swap_first h181))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t8525 ctx m h0 h7 h27 h47 h65 h97 h181)

theorem L1041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h97 : W97 m) (h181 : W181 m) : False :=
  t8526 ctx m h0 h7 h27 h47 h97 h181

theorem t8527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1046 m h0 h7 h14 h27 h65 h67)
    (fun h15 => ctx.cL318 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) h67 (Seeds.swap_last h181))
    (fun h16 => ctx.cL704 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h17 => ctx.cL948 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h67 h27)

theorem t8528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t8527 ctx m h0 h7 h27 h65 h67 h120 h181)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h181 : W181 m) : False :=
  t8528 ctx m h0 h7 h27 h65 h67 h181

theorem t8529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL244 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 h126 (Seeds.swap_last h185))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h126 : W126 m) (h185 : W185 m) : False :=
  t8529 ctx m h0 h7 h27 h65 h126 h185

theorem t8530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL985 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h128 (Seeds.swap_first h0) (Seeds.swap_last h27))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h128 : W128 m) (h138 : W138 m) : False :=
  t8530 ctx m h0 h7 h27 h65 h128 h138

theorem t8531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL753 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 (Seeds.swap_last h185))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL107 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 (Seeds.swap_first h129) (Seeds.swap_last h185))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h129 : W129 m) (h185 : W185 m) : False :=
  t8531 ctx m h0 h7 h27 h65 h129 h185

theorem t8532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h71 : W71 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five32 (r1766 m) (Seeds.swap_last h130) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => ctx.cL12 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) h160 (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL573 (r914 m) (Seeds.swap_last h15) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h46 => L1012 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h46 h130 h65)
    (fun h47 => L747 ctx m h0 h7 h27 h47 h65 h130)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L723 ctx, L726 ctx, L824 ctx, L1032 ctx, L997 ctx, L976 ctx, L1047 ctx, L926 ctx, L883 ctx, L1042 ctx, L1012 ctx, L1014 ctx, L747 ctx, L979 ctx, L1041 ctx, L991 ctx, L744 ctx, L1044 ctx, L745 ctx, t8532 ctx⟩

end SevenDirections.Checked.B108
