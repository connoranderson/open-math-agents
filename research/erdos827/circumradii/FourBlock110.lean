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

/-! Conditional deductions for the seven-point chord proof, block 111. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B110

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL27 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W161 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL292 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W127 m → W139 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL67 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W120 m → W130 m → W159 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL681 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W158 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL665 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W126 m → W161 m → False
  cL375 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W70 m → W126 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL426 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W47 m → W141 m → False
  cL482 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W158 m → False
  cL470 : ∀ m : Model G, W0 m → W7 m → W26 m → W128 m → W142 m → W180 m → False
  cL711 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W82 m → W161 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL533 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W142 m → W184 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  cL653 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W158 m → W185 m → False
  cL553 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W125 m → W180 m → False
  cL620 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W100 m → W120 m → False
  cL545 : ∀ m : Model G, W0 m → W7 m → W29 m → W100 m → W120 m → W128 m → False
  cL607 : ∀ m : Model G, W0 m → W7 m → W121 m → W143 m → W160 m → W180 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL343 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W69 m → W82 m → False
  cL609 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W123 m → False
  cL621 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W101 m → W182 m → False
  cL695 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W120 m → W131 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL384 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W64 m → W130 m → False
  cL437 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W98 m → W140 m → False
  cL656 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W98 m → W122 m → False
  cL566 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W45 m → W67 m → W126 m → False
  cL367 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W64 m → W66 m → False
  cL450 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W121 m → W131 m → False
  cL536 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W33 m → W64 m → W121 m → False
  cL338 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W69 m → W130 m → False
  cL558 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W80 m → W125 m → W181 m → False
  cL537 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W100 m → W157 m → W182 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL954 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W180 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL719 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W126 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL1020 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W140 m → W180 m → False
  cL889 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W140 m → W183 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL925 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W67 m → W79 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL1050 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W97 m → W124 m → False
  cL922 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W141 m → False
  cL945 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W67 m → W120 m → False
  cL1004 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W138 m → W158 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL883 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W159 m → False
  cL842 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W141 m → False
  cL852 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W101 m → W125 m → False
  cL878 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W96 m → W125 m → False
  ct8609 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W68 m → W125 m → W128 m → W161 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL780 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W125 m → W184 m → False
  cL917 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W120 m → W130 m → False
  cL955 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W124 m → W158 m → False
  cL930 : ∀ m : Model G, W0 m → W7 m → W28 m → W81 m → W101 m → W125 m → False
  cL940 : ∀ m : Model G, W0 m → W7 m → W28 m → W97 m → W158 m → W185 m → False
  cL1033 : ∀ m : Model G, W0 m → W7 m → W28 m → W98 m → W125 m → W141 m → False
  cL909 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W120 m → W185 m → False
  cL914 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W131 m → W161 m → False
  cL1037 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W184 m → False
  cL1036 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W143 m → W184 m → False
  ct8686 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W143 m → W156 m → W182 m → False

theorem t8610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h68 : W68 m) (h125 : W125 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => ctx.ct8609 m h0 h7 h28 h63 h68 h125 h128 h161 h184)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8611 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h68 : W68 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL804 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) h184 (Seeds.swap_last h0) (Seeds.swap_last h68) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => t8610 ctx m h0 h7 h28 h63 h68 h125 h161 h184)

theorem t8612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8611 ctx m h0 h7 h28 h63 h68 h125 h184)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h125 : W125 m) (h184 : W184 m) : False :=
  t8612 ctx m h0 h7 h28 h68 h125 h184

theorem t8613 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r158 m) (Seeds.swap_first h120) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42) h0 h61)
    (fun h43 => ctx.cL3 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 h120 h43)
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL665 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h181 (Seeds.swap_last h7) (Seeds.swap_first h46))
    (fun h47 => ctx.cL365 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t8614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => t8613 ctx m h0 h7 h15 h28 h33 h61 h69 h120 h130 h159 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL717 (r4022 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h185 => ctx.cL375 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h185) (Seeds.swap_first h120) (Seeds.swap_last h7))

theorem t8615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => t8614 ctx m h0 h7 h15 h28 h33 h61 h69 h120 h130 h159)
    (fun h160 => ctx.cL219 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h160 h7 (Seeds.swap_first h69))
    (fun h161 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)

theorem t8616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h15)
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => t8615 ctx m h0 h7 h15 h28 h33 h61 h69 h120 h130)
    (fun h34 => ctx.cK54 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cK55 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t8617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL853 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h120) (Seeds.swap_first h16) (Seeds.swap_last h31))
    (fun h80 => ctx.cL507 (r170 m) (Seeds.swap_last h7) h80 h61 h16 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h81 => ctx.cL1050 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 (Seeds.swap_last (Seeds.swap_first h120)) h130 h47)
    (fun h82 => ctx.cL1047 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) h82 (Seeds.swap_first h0) (Seeds.swap_first h120))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t8618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => Seeds.five35 (r368 m) h42 (Seeds.swap_last h61) h16 (Seeds.swap_first h69) (Seeds.swap_first h130))
    (fun h43 => Seeds.unit52 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) h156 h31)
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t8617 ctx m h0 h7 h16 h28 h31 h47 h61 h69 h120 h130)

theorem t8619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t8618 ctx m h0 h7 h16 h28 h31 h61 h69 h120 h130 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL67 m h0 h7 h16 h69 h120 h130 h159)
    (fun h160 => ctx.cL70 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_last h16) h160 h69)
    (fun h161 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)

theorem t8620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8619 ctx m h0 h7 h16 h28 h31 h61 h69 h120 h130)
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit52 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL1004 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h69) h120 h28)

theorem t8621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL424 m h0 h7 h14 h28 h69 h120)
    (fun h15 => t8616 ctx m h0 h7 h15 h28 h61 h69 h120 h130)
    (fun h16 => t8620 ctx m h0 h7 h16 h28 h61 h69 h120 h130)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six64 (r722 m) h15 h7 h140 h130 h120 (Seeds.swap_first h0))
    (fun h141 => ctx.cL681 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 h141 (Seeds.swap_first h7) h79 h28)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit66 (r489 m) h65 (Seeds.swap_first h143) (Seeds.swap_first h130) (Seeds.swap_first h69))

theorem t8623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8622 ctx m h0 h7 h15 h28 h65 h69 h79 h120 h130)
    (fun h80 => ctx.cL1020 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_first h130) h65 h80)
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL889 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_first h69) h65 (Seeds.swap_first h82))
    (fun h83 => ctx.cL3 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h15)
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => t8623 ctx m h0 h7 h15 h28 h33 h65 h69 h120 h130)
    (fun h34 => ctx.cL498 (r722 m) (Seeds.swap_first h0) h15 h34 h28 h130 h65)
    (fun h35 => ctx.cL609 (r870 m) h120 (Seeds.swap_first h0) h130 (Seeds.swap_last h28) (Seeds.swap_last h35) (Seeds.swap_last h65))

theorem t8625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL424 m h0 h7 h14 h28 h69 h120)
    (fun h15 => t8624 ctx m h0 h7 h15 h28 h65 h69 h120 h130)
    (fun h16 => ctx.cL187 m h0 h7 h16 h28 h65 h120 h130)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8621 ctx m h0 h7 h28 h61 h69 h120 h130)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t8625 ctx m h0 h7 h28 h65 h69 h120 h130)

theorem L917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  t8626 ctx m h0 h7 h28 h69 h120 h130

theorem t8627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h96 : W96 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.five2 (r3024 m) (Seeds.swap_first h124) (Seeds.swap_first h28) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit66 (r1039 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h183) h124)
    (fun h184 => ctx.cL343 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h124) (Seeds.swap_last h158) (Seeds.swap_last h7) (Seeds.swap_first h96) (Seeds.swap_last h184))
    (fun h185 => ctx.cL237 m h0 h7 h28 h44 h158 h185)

theorem t8628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h96 : W96 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => t8627 ctx m h0 h7 h28 h44 h96 h124 h158)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL158 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 h96 (Seeds.swap_first h28) (Seeds.swap_first h124) h0)

theorem t8629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h79 : W79 m) (h99 : W99 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.five2 (r3024 m) (Seeds.swap_first h124) (Seeds.swap_first h28) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => ctx.cL20 (r398 m) h79 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL431 (r170 m) (Seeds.swap_last h7) h79 h61 h0 (Seeds.swap_first h99) h185)

theorem t8630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h99 : W99 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8629 ctx m h0 h7 h28 h61 h79 h99 h124 h158)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL927 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_first h99))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t8631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t8628 ctx m h0 h7 h28 h79 h96 h124 h158)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t8630 ctx m h0 h7 h28 h79 h99 h124 h158)
    (fun h100 => ctx.cL333 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h124 h100 h79)
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem L955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h124 : W124 m) (h158 : W158 m) : False :=
  t8631 ctx m h0 h7 h28 h79 h124 h158

theorem t8632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL883 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit60 (r2057 m) h67 h42 (Seeds.swap_first h156))
    (fun h68 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))
    (fun h69 => ctx.cL20 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL292 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h71)) h101 (Seeds.swap_first h28))

theorem t8633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t8632 ctx m h0 h7 h28 h42 h63 h81 h101 h125 h156 h182)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL656 (r4152 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t8634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t8633 ctx m h0 h7 h17 h28 h42 h63 h81 h101 h125 h182)
    (fun h43 => ctx.cL537 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h43) (Seeds.swap_last h17))
    (fun h44 => ctx.cL852 m h0 h7 h28 h44 h101 h125)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => ctx.cL553 m h0 h7 h28 h101 h125 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t8634 ctx m h0 h7 h17 h28 h34 h63 h81 h101 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL488 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t8636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL533 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h34) (Seeds.swap_last h17))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8635 ctx m h0 h7 h17 h28 h34 h63 h81 h101 h125)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL231 m h0 h7 h14 h28 h34 h125)
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h17 => t8636 ctx m h0 h7 h17 h28 h34 h81 h101 h125)

theorem t8638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL152 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h101) (Seeds.swap_first h31))
    (fun h32 => ctx.cL11 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h81)) h28)
    (fun h33 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h34 => t8637 ctx m h0 h7 h28 h34 h81 h101 h125)
    (fun h35 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem L930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  t8638 ctx m h0 h7 h28 h81 h101 h125

theorem t8639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h97 : W97 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL8 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL695 (r170 m) (Seeds.swap_last h7) h80 h63 h42 h141 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL450 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h158))
    (fun h125 => ctx.cL878 (r126 m) h7 h0 h63 h42 h97 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t8640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h97 : W97 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.six1 (r200 m) (Seeds.swap_first h158) (Seeds.swap_first h139) h80 h0 (Seeds.swap_last h97) (Seeds.swap_last h42))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t8639 ctx m h0 h7 h28 h42 h63 h80 h97 h141 h158 h185)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t8641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h80 : W80 m) (h97 : W97 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t8640 ctx m h0 h7 h28 h42 h63 h80 h97 h158 h185)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL237 m h0 h7 h28 h44 h158 h185)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL367 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_last h80) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h185))

theorem t8642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h97 : W97 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL6 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8641 ctx m h0 h7 h28 h63 h80 h97 h158 h185)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL384 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h80) (Seeds.swap_last h0))

theorem t8643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL947 m h0 h7 h16 h61 h82 h138)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL329 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL601 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) h138 (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t8644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h82 : W82 m) (h97 : W97 m) (h138 : W138 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL237 m h0 h7 h28 h44 h158 h185)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t8643 ctx m h0 h7 h16 h28 h47 h82 h97 h138 h185)

theorem t8645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h97 : W97 m) (h138 : W138 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL448 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t8644 ctx m h0 h7 h16 h28 h82 h97 h138 h158 h185)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t8646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h82 : W82 m) (h97 : W97 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL329 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL111 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h121)))

theorem t8647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL8 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => t8646 ctx m h0 h7 h28 h42 h82 h97 h121 h158 h185)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five21 (r3924 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h124) h0)
    (fun h125 => ctx.cL437 (r1160 m) (Seeds.swap_last h139) (Seeds.swap_last h158) (Seeds.swap_first h42) (Seeds.swap_first h125) (Seeds.swap_last h28) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h97)))

theorem t8648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL8 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL68 (r3384 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h7) (Seeds.swap_first h16) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL653 m h0 h7 h28 h71 h158 h185)

theorem t8649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8648 ctx m h0 h7 h16 h28 h31 h47 h82 h97 h139 h158 h185)
    (fun h32 => Seeds.six25 (r560 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h32) (Seeds.swap_first h28) (Seeds.swap_last h97) (Seeds.swap_first h185))
    (fun h33 => ctx.cK69 (r1034 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) h97)
    (fun h34 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t8650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six11 (r1128 m) (Seeds.swap_first h97) (Seeds.swap_last h185) h14 (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h47))
    (fun h15 => Seeds.six7 (r4034 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h158) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h16 => t8649 ctx m h0 h7 h16 h28 h47 h82 h97 h139 h158 h185)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t8651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t8647 ctx m h0 h7 h28 h42 h82 h97 h139 h158 h185)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL237 m h0 h7 h28 h44 h158 h185)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t8650 ctx m h0 h7 h28 h47 h82 h97 h139 h158 h185)

theorem t8652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h97 : W97 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t8645 ctx m h0 h7 h28 h82 h97 h138 h158 h185)
    (fun h139 => t8651 ctx m h0 h7 h28 h82 h97 h139 h158 h185)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit107 (r615 m) (Seeds.swap_last h158) (Seeds.swap_first h141) h97 (Seeds.swap_last h0) (Seeds.swap_first h82))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t8653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h97 : W97 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => t8642 ctx m h0 h7 h28 h80 h97 h158 h185)
    (fun h81 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h82 => t8652 ctx m h0 h7 h28 h82 h97 h158 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h97 : W97 m) (h158 : W158 m) (h185 : W185 m) : False :=
  t8653 ctx m h0 h7 h28 h97 h158 h185

theorem t8654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six1 (r14 m) (Seeds.swap_last h180) (Seeds.swap_first h125) h7 h31 h79 h61)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL312 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_last h61) (Seeds.swap_first h33) h0 h180)
    (fun h34 => ctx.cL20 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h35 => ctx.cL842 m h0 h7 h28 h35 h98 h141)

theorem t8655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8654 ctx m h0 h7 h28 h61 h79 h98 h125 h141 h180)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL426 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h61 (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h83 => ctx.cL52 m h0 h7 h28 h83 h125 h180)

theorem t8656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => t8655 ctx m h0 h7 h28 h61 h98 h125 h141 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)

theorem t8657 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL719 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) h98 (Seeds.swap_first h141))
    (fun h185 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)

theorem t8658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8656 ctx m h0 h7 h28 h61 h98 h125 h141)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8657 ctx m h7 h28 h63 h98 h125 h141)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) : False :=
  t8658 ctx m h0 h7 h28 h98 h125 h141

theorem t8659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h120 : W120 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL51 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h82 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h15 => ctx.cL748 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h7)) h0)
    (fun h16 => ctx.cL659 m h0 h7 h16 h82 h160)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t8660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h99 : W99 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL711 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL7 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t8659 ctx m h0 h7 h28 h61 h66 h82 h120 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t8661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h82 : W82 m) (h99 : W99 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t8660 ctx m h0 h7 h28 h61 h66 h82 h99 h120 h185)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL36 (r870 m) h120 (Seeds.swap_first h0) h185 h68)
    (fun h69 => ctx.cL375 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h185) (Seeds.swap_first h120) (Seeds.swap_last h7))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL753 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h99)) h0)

theorem t8662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h99 : W99 m) (h120 : W120 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL431 (r170 m) (Seeds.swap_last h7) h79 h61 h0 (Seeds.swap_first h99) h185)
    (fun h80 => ctx.cL6 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h81 => ctx.cL22 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h82 => t8661 ctx m h0 h7 h28 h61 h82 h99 h120 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t8663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h99 : W99 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t8662 ctx m h0 h7 h28 h61 h99 h120 h139 h185)
    (fun h140 => ctx.cL659 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL954 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h142 => ctx.cL607 (r3920 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h61) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t8664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h99 : W99 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8663 ctx m h0 h7 h28 h61 h99 h120 h185)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h99 : W99 m) (h120 : W120 m) (h185 : W185 m) : False :=
  t8664 ctx m h0 h7 h28 h99 h120 h185

theorem t8665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL343 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h7 (Seeds.swap_first h31) h131)
    (fun h32 => Seeds.five18 (r1440 m) (Seeds.swap_first h7) (Seeds.swap_first h120) h28 h32 h161)
    (fun h33 => ctx.cL899 (r2670 m) h131 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h0)) h120 (Seeds.swap_first h7))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h131 : W131 m) (h161 : W161 m) : False :=
  t8665 ctx m h0 h7 h28 h120 h131 h161

theorem t8666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL482 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h160 => ctx.cL14 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h160 h142)
    (fun h161 => ctx.cK69 (r1592 m) (Seeds.swap_first h120) h129 h142 h184 h161)

theorem t8667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL391 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h28) h184)
    (fun h128 => ctx.cL470 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_first h128) (Seeds.swap_first h184) (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h28))
    (fun h129 => t8666 ctx m h0 h7 h28 h44 h120 h129 h142 h184)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t8668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t8667 ctx m h0 h7 h28 h44 h120 h142 h184)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L1037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h142 : W142 m) (h184 : W184 m) : False :=
  t8668 ctx m h0 h7 h28 h120 h142 h184

theorem t8669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL14 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h143) (Seeds.swap_last h14))
    (fun h15 => Seeds.six7 (r272 m) (Seeds.swap_first h46) (Seeds.swap_first h120) (Seeds.swap_first h15) (Seeds.swap_last h0) (Seeds.swap_last h7) h66 h80)
    (fun h16 => ctx.cL507 (r170 m) (Seeds.swap_last h7) h80 h61 h16 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h17 => ctx.cL310 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h143)) h0 h61 (Seeds.swap_last (Seeds.swap_first h120)))

theorem t8670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t8669 ctx m h0 h7 h28 h46 h61 h66 h80 h120 h143)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h69 => ctx.cL408 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h70 => ctx.cL140 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t8671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t8670 ctx m h0 h7 h28 h46 h61 h80 h97 h120 h143 h184)
    (fun h98 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h99 => ctx.cL922 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h184) (Seeds.swap_first h120) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t8672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => ctx.cL945 (r126 m) h7 h0 h61 h80 h43 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t8671 ctx m h0 h7 h28 h46 h61 h80 h120 h143 h184)
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h120 : W120 m) (h143 : W143 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL3 (r398 m) h79 (Seeds.swap_last h61) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h80 => t8672 ctx m h0 h7 h28 h61 h80 h120 h143 h156 h184)
    (fun h81 => ctx.cL899 (r3414 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h0))
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t8674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h143 : W143 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8673 ctx m h0 h7 h28 h61 h120 h143 h156 h184)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => L914 ctx (r126 m) h7 h0 h63 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) h184)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL566 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_last h120) h7 h143 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65))

theorem t8675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h128 : W128 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL394 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => ctx.cL899 (r3414 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h0))
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t8676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h120 : W120 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL391 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h28) h184)
    (fun h128 => t8675 ctx m h0 h7 h28 h120 h128 h143 h159 h184)
    (fun h129 => ctx.cK55 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h159) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => Seeds.five35 (r728 m) h15 h28 h130 (Seeds.swap_first h159) (Seeds.swap_first h184))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t8677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h120 : W120 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL620 (r2600 m) (Seeds.swap_last h159) (Seeds.swap_last h184) h120 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h0)) h143)
    (fun h32 => ctx.cL621 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h120 h143 h184)
    (fun h33 => ctx.cL947 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h33) (Seeds.swap_first h28))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL558 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0))

theorem t8678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h120 : W120 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL14 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h143) (Seeds.swap_last h14))
    (fun h15 => t8676 ctx m h0 h7 h15 h28 h120 h143 h159 h184)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t8677 ctx m h0 h7 h17 h28 h46 h120 h143 h159 h184)

theorem t8679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL899 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_first h159) h143 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h43 => ctx.cL545 (r2600 m) (Seeds.swap_last h159) (Seeds.swap_last h184) h120 (Seeds.swap_last (Seeds.swap_first h0)) h143 (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t8678 ctx m h0 h7 h28 h46 h120 h143 h159 h184)
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => t8674 ctx m h0 h7 h28 h120 h143 h156 h184)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL4 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h120) (Seeds.swap_first h0))
    (fun h159 => t8679 ctx m h0 h7 h28 h120 h143 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem L1036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  t8680 ctx m h0 h7 h28 h120 h143 h184

theorem t8681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h79 : W79 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => ctx.cL338 (r4136 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL344 (r170 m) (Seeds.swap_last h7) h79 h17 h46 (Seeds.swap_last (Seeds.swap_first h131)) h156)

theorem t8682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h79 : W79 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.six42 (r1980 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h156)) h182 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h125))
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t8681 ctx m h0 h7 h46 h79 h131 h143 h156 h182)
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8682 ctx m h0 h7 h28 h61 h79 h125 h131 h143 h156 h182)
    (fun h80 => Seeds.unit60 (r1383 m) h131 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.six86 (r296 m) (Seeds.swap_first h28) h182 (Seeds.swap_first h81) (Seeds.swap_last h143) (Seeds.swap_last h125) (Seeds.swap_first h156))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t8684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL536 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) h182 (Seeds.swap_last h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h67 => ctx.cL925 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h131) (Seeds.swap_last h125))
    (fun h68 => ctx.cL573 (r26 m) (Seeds.swap_last h0) (Seeds.swap_last h68) h125 (Seeds.swap_first h143))
    (fun h69 => ctx.cL27 (r2366 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h7))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit60 (r649 m) h71 h125 (Seeds.swap_first h143))

theorem t8685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8683 ctx m h0 h7 h28 h61 h125 h131 h143 h156 h182)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8684 ctx m h0 h7 h28 h63 h125 h131 h143 h156 h182)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL74 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h143 (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => ctx.cL8 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_first h143))
    (fun h128 => ctx.cL15 (r3752 m) (Seeds.swap_first h128) (Seeds.swap_first h143) h125 (Seeds.swap_first h0))
    (fun h129 => ctx.cL20 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))
    (fun h131 => t8685 ctx m h0 h7 h28 h125 h131 h143 h156 h182)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L780 ctx, L917 ctx, L955 ctx, L930 ctx, L940 ctx, L1033 ctx, L909 ctx, L914 ctx, L1037 ctx, L1036 ctx, t8686 ctx⟩

end SevenDirections.Checked.B110
