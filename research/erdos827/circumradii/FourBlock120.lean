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
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40

/-! Conditional deductions for the seven-point chord proof, block 121. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B120

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL31 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W126 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL72 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W98 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL221 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W101 m → W120 m → W184 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False
  cL401 : ∀ m : Model G, W0 m → W7 m → W26 m → W67 m → W125 m → W184 m → False
  cL605 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W143 m → W160 m → False
  cL383 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W97 m → W130 m → False
  cL660 : ∀ m : Model G, W0 m → W7 m → W121 m → W130 m → W143 m → W160 m → False
  cL695 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W120 m → W131 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL389 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W71 m → W127 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False
  cL579 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W70 m → W183 m → False
  cL655 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W69 m → W126 m → W141 m → False
  cL493 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W123 m → False
  cL405 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W82 m → W139 m → False
  cL615 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W126 m → W141 m → False
  cL322 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W69 m → W82 m → W127 m → False
  cL707 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W121 m → W182 m → False
  cL702 : ∀ m : Model G, W0 m → W8 m → W34 m → W65 m → W98 m → W143 m → W159 m → False
  cL563 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W82 m → W98 m → W140 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL820 : ∀ m : Model G, W0 m → W8 m → W67 m → W123 m → W142 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL1020 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W140 m → W180 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL971 : ∀ m : Model G, W0 m → W7 m → W14 m → W100 m → W124 m → W127 m → False
  cL809 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W126 m → W184 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL721 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W126 m → False
  cL724 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W185 m → False
  cL831 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W124 m → W129 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL779 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W80 m → W123 m → False
  cL723 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W156 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL1041 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W97 m → W181 m → False
  cL842 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W141 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL955 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W124 m → W158 m → False
  cL914 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W131 m → W161 m → False
  cL968 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W101 m → W126 m → False
  cL830 : ∀ m : Model G, W0 m → W7 m → W33 m → W42 m → W67 m → W122 m → False
  cL956 : ∀ m : Model G, W0 m → W8 m → W16 m → W63 m → W101 m → W121 m → False
  cL959 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W99 m → W129 m → False
  cL856 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W127 m → W185 m → False
  cL757 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W139 m → W184 m → False
  cL980 : ∀ m : Model G, W0 m → W8 m → W34 m → W61 m → W101 m → W126 m → False
  cL901 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W98 m → W185 m → False
  cL792 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W141 m → W161 m → False
  cL903 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W69 m → W127 m → False
  cL992 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W45 m → W65 m → False
  cL867 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W65 m → W120 m → False
  cL919 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W44 m → W65 m → W70 m → False
  cL767 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W44 m → W124 m → W127 m → False
  cL785 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W143 m → False
  cL722 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W80 m → W141 m → False
  ct9330 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W68 m → W121 m → W139 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1059 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W68 m → W121 m → W139 m → False
  cL1009 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W71 m → W120 m → W182 m → False
  cL1056 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W71 m → W121 m → W139 m → False
  cL1028 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → W182 m → False
  cL1016 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W160 m → W182 m → False
  cL1013 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W70 m → W124 m → W180 m → False
  cL1051 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W66 m → W159 m → False
  cL1053 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W70 m → W120 m → False
  cL1031 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W129 m → W140 m → W160 m → False
  cL969 : ∀ m : Model G, W0 m → W7 m → W28 m → W81 m → W124 m → W127 m → W140 m → False
  cL1027 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W42 m → W122 m → W182 m → False
  cL886 : ∀ m : Model G, W0 m → W7 m → W29 m → W43 m → W96 m → W124 m → W140 m → False
  cL998 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W127 m → W138 m → False
  cL739 : ∀ m : Model G, W0 m → W8 m → W17 m → W65 m → W100 m → W120 m → W157 m → False
  cL849 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W45 m → W79 m → W121 m → W138 m → False
  cL749 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W43 m → W65 m → W98 m → False
  cL986 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W97 m → W124 m → W161 m → False
  cL776 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W83 m → W140 m → False
  cL816 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W69 m → W96 m → W127 m → W158 m → False
  cL850 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W64 m → W66 m → W121 m → W129 m → False
  ct9400 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W38 m → W65 m → W66 m → W81 m → W98 m → W124 m → W127 m → W185 m → False

theorem t9331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => ctx.ct9330 m h0 h7 h15 h26 h63 h68 h121 h139 h159)
    (fun h160 => ctx.cL219 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last h139) (Seeds.swap_first h160) (Seeds.swap_first h7) (Seeds.swap_first h68))
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t9332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t9331 ctx m h0 h7 h15 h26 h63 h68 h121 h128 h139)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t9333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t9332 ctx m h0 h7 h15 h26 h63 h68 h121 h139)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => ctx.cL624 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h139) h17)

theorem L1059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h121 : W121 m) (h139 : W139 m) : False :=
  t9333 ctx m h0 h7 h26 h63 h68 h121 h139

theorem t9334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL650 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_first h120) (Seeds.swap_last h26) (Seeds.swap_last h14))
    (fun h15 => Seeds.unit74 (r602 m) h33 h71 h15 (Seeds.swap_last h182))
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.six66 (r1982 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t9335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => ctx.cL573 (r368 m) h26 h32 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h33 => t9334 ctx m h0 h7 h26 h33 h63 h71 h120 h129 h182)
    (fun h34 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t9336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL615 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h63) (Seeds.swap_last h71))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => t9335 ctx m h0 h7 h26 h63 h71 h120 h129 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem L1009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h120 : W120 m) (h182 : W182 m) : False :=
  t9336 ctx m h0 h7 h26 h63 h71 h120 h182

theorem t9337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cL93 (r722 m) (Seeds.swap_first h0) h15 h26 h71 h63 h80)
    (fun h81 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => ctx.cL14 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last h83) (Seeds.swap_last h71))

theorem t9338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL690 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_first h14) (Seeds.swap_last h63))
    (fun h15 => t9337 ctx m h0 h7 h15 h26 h63 h71 h139)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => ctx.cL624 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h139) h17)

theorem L1056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h139 : W139 m) : False :=
  t9338 ctx m h0 h7 h26 h63 h71 h121 h139

theorem t9339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL331 (r912 m) (Seeds.swap_last h15) h128 h26 h182 h63)
    (fun h129 => ctx.cL1047 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_first h121) (Seeds.swap_last h63) h139 (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL126 (r3902 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h121) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t9340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL690 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_first h14) (Seeds.swap_last h63))
    (fun h15 => t9339 ctx m h0 h7 h15 h26 h63 h121 h139 h182)
    (fun h16 => ctx.cL497 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h139) (Seeds.swap_last h16))
    (fun h17 => ctx.cL624 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h139) h17)

theorem L1028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  t9340 ctx m h0 h7 h26 h63 h121 h139 h182

theorem t9341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL655 (r26 m) (Seeds.swap_last h0) h31 h26 h7 (Seeds.swap_first h63) h121 h160)
    (fun h32 => ctx.cL6 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => ctx.cL956 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) h182 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem L1016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  t9341 ctx m h0 h7 h26 h63 h121 h160 h182

theorem t9342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h131 : W131 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL617 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_first h124) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h158 => ctx.cK69 (r1856 m) (Seeds.swap_last h124) h180 (Seeds.swap_last h142) (Seeds.swap_last h131) (Seeds.swap_last h158))
    (fun h159 => ctx.cL34 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit74 (r3579 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h44)) h0)
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t9343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL31 m h0 h7 h27 h44 h124 h126)
    (fun h127 => ctx.cL767 m h0 h7 h16 h27 h44 h124 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t9342 ctx m h0 h7 h27 h44 h61 h70 h124 h131 h142 h180)

theorem t9344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL563 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h142 h124 h61 (Seeds.swap_last h180) h27)
    (fun h16 => t9343 ctx m h0 h7 h16 h27 h44 h61 h70 h124 h142 h180)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t9345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h70 : W70 m) (h124 : W124 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t9344 ctx m h0 h7 h27 h44 h61 h70 h124 h142 h180)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL1041 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_last h65) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t9346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h70 : W70 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t9345 ctx m h0 h7 h27 h44 h70 h124 h142 h180)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h70 : W70 m) (h124 : W124 m) (h180 : W180 m) : False :=
  t9346 ctx m h0 h7 h27 h44 h70 h124 h180

theorem t9347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL401 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h96) (Seeds.swap_first h127) (Seeds.swap_last h159))
    (fun h97 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => ctx.cL579 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h159) h66 (Seeds.swap_first h98) (Seeds.swap_last h28) h7)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t9348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL52 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h35) h65 (Seeds.swap_last h127) (Seeds.swap_first h120))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t9347 ctx m h0 h7 h14 h28 h35 h65 h66 h124 h127 h159)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t9349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t9348 ctx m h0 h7 h14 h28 h35 h65 h66 h127 h159)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL1021 m h0 h7 h28 h35 h129 h159)
    (fun h130 => ctx.cL221 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h35) h28 (Seeds.swap_last h130) (Seeds.swap_last h159))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t9350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL72 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h159) h66 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h28) h65)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL57 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_first h182) (Seeds.swap_last h65))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL792 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h184) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h0)) h66)
    (fun h185 => ctx.cL605 (r3320 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h35) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t9351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL405 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h7) (Seeds.swap_last h65))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t9350 ctx m h0 h28 h35 h65 h66 h124 h127 h159)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t9352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t9351 ctx m h0 h7 h28 h35 h65 h66 h127 h159)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL1021 m h0 h7 h28 h35 h129 h159)
    (fun h130 => ctx.cL707 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h28))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t9353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t9349 ctx m h0 h7 h14 h28 h35 h65 h66 h159)
    (fun h15 => t9352 ctx m h0 h7 h15 h28 h35 h65 h66 h159)
    (fun h16 => ctx.cL672 m h0 h7 h16 h28 h35 h65)
    (fun h17 => ctx.cL329 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h0 (Seeds.swap_first h35))

theorem L1051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h159 : W159 m) : False :=
  t9353 ctx m h0 h7 h28 h35 h65 h66 h159

theorem t9354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL123 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL1021 m h0 h7 h28 h35 h129 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL68 m h0 h7 h28 h65 h120 h161)

theorem t9355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL405 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h7) (Seeds.swap_last h65))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t9354 ctx m h0 h7 h28 h35 h65 h70 h120 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h120 : W120 m) : False :=
  t9355 ctx m h0 h7 h28 h35 h65 h70 h120

theorem t9356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h97 => Seeds.unit107 (r674 m) (Seeds.swap_first h124) (Seeds.swap_last h140) (Seeds.swap_last h0) h97 h17)
    (fun h98 => ctx.cL690 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h124) (Seeds.swap_last h160) (Seeds.swap_last h140) (Seeds.swap_last h98) (Seeds.swap_first h129))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL900 (r4038 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h7))

theorem t9357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t9356 ctx m h0 h7 h17 h28 h42 h63 h124 h129 h140 h160)
    (fun h43 => ctx.cL143 (r2 m) h0 h17 h43 h124 h160)
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit60 (r2808 m) (Seeds.swap_last h124) h17 h47)

theorem t9358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL297 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h28))
    (fun h15 => ctx.cL294 (r852 m) h15 (Seeds.swap_first h0) h129 h124 h28 (Seeds.swap_first h160))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t9357 ctx m h0 h7 h17 h28 h63 h124 h129 h140 h160)

theorem t9359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL856 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h7))
    (fun h97 => ctx.cL992 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h98 => ctx.cL867 (r3296 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h140) (Seeds.swap_first h129))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL900 (r4038 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h7))

theorem t9360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t9359 ctx m h0 h7 h28 h63 h125 h129 h140 h160 h181)
    (fun h182 => ctx.cL785 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) h182 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) h140)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL166 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h140) (Seeds.swap_first h129))

theorem t9361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL695 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 (Seeds.swap_last h63) (Seeds.swap_last h28) h160)
    (fun h121 => Seeds.unit6 (r2672 m) h160 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t9358 ctx m h0 h7 h28 h63 h124 h129 h140 h160)
    (fun h125 => t9360 ctx m h0 h7 h28 h63 h125 h129 h140 h160)

theorem L1031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  t9361 ctx m h0 h7 h28 h63 h129 h140 h160

theorem t9362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL842 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h97 => ctx.cL968 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140) h124 h127 (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => ctx.cL853 (r126 m) h7 h0 (Seeds.swap_first h99) h124 h140)
    (fun h100 => ctx.cL971 m h0 h7 h14 h100 h124 h127)
    (fun h101 => ctx.cL702 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h14 h124 h140 h101 h81)

theorem t9363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL427 (r1874 m) (Seeds.swap_last h81) h180 (Seeds.swap_first h140) (Seeds.swap_first h127) h0 (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t9362 ctx m h0 h7 h14 h28 h81 h124 h127 h140 h159 h182)
    (fun h183 => ctx.cL20 (r1238 m) h140 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit6 (r1046 m) (Seeds.swap_last h127) (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h185 => ctx.cL333 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h28)))

theorem t9364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL175 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h124 (Seeds.swap_last h28) h140 (Seeds.swap_first h61) (Seeds.swap_last h81))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit80 (r574 m) (Seeds.swap_first h28) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h0) (Seeds.swap_first h81) h14)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL383 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h65) (Seeds.swap_first h14))

theorem t9365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t9363 ctx m h0 h7 h14 h28 h81 h124 h127 h140 h159)
    (fun h160 => t9364 ctx m h0 h7 h14 h28 h81 h124 h127 h140 h160)
    (fun h161 => ctx.cL329 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_last h127) (Seeds.swap_first h124))

theorem t9366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL265 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 h140 h31 (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h32 => ctx.cL1047 (r782 m) (Seeds.swap_first h42) h28 h32 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h160) (Seeds.swap_last h140))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL831 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h127) (Seeds.swap_first h34) (Seeds.swap_first h7) h124)
    (fun h35 => ctx.cL329 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t9367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t9366 ctx m h0 h7 h17 h28 h42 h81 h124 h127 h140 h160)
    (fun h43 => Seeds.six28 (r1830 m) (Seeds.swap_last h160) (Seeds.swap_last h17) h127 (Seeds.swap_first h43) h124 (Seeds.swap_first h0))
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit60 (r2808 m) (Seeds.swap_last h124) h17 h47)

theorem t9368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => ctx.cL525 (r126 m) h7 h0 h17 h124 h127 (Seeds.swap_first h159))
    (fun h160 => t9367 ctx m h0 h7 h17 h28 h81 h124 h127 h140 h160)
    (fun h161 => ctx.cL329 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_last h127) (Seeds.swap_first h124))

theorem t9369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t9365 ctx m h0 h7 h14 h28 h81 h124 h127 h140)
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t9368 ctx m h0 h7 h17 h28 h81 h124 h127 h140)

theorem L969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h81 : W81 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) : False :=
  t9369 ctx m h0 h7 h28 h81 h124 h127 h140

theorem t9370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h42 : W42 m) (h62 : W62 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.five35 (r1230 m) (Seeds.swap_last h15) (Seeds.swap_last h156) (Seeds.swap_first h7) (Seeds.swap_last h29) h62)
    (fun h16 => Seeds.six86 (r1446 m) (Seeds.swap_last h16) (Seeds.swap_first h29) h122 h156 h42 h32)
    (fun h17 => ctx.cL779 (r126 m) h7 h0 h17 (Seeds.swap_first h29) h32 h122)

theorem t9371 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h42 : W42 m) (h62 : W62 m) (h122 : W122 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => ctx.cL695 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h182)) h122 (Seeds.swap_first h7))
    (fun h141 => ctx.cL919 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h42))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL452 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h7) h143)

theorem t9372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h42 : W42 m) (h62 : W62 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t9370 ctx m h0 h7 h29 h32 h42 h62 h122 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1136 m) (Seeds.swap_last h122) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t9371 ctx m h7 h29 h32 h42 h62 h122 h160 h182)
    (fun h161 => ctx.cL20 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h32))

theorem t9373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h42 : W42 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t9372 ctx m h0 h7 h29 h32 h42 h62 h122 h182)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h42 : W42 m) (h122 : W122 m) (h182 : W182 m) : False :=
  t9373 ctx m h0 h7 h29 h32 h42 h122 h182

theorem t9374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => ctx.cL597 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h43) h29)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL820 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128))
    (fun h129 => Seeds.six1 (r1574 m) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h7) h129 h81 h63)
    (fun h130 => Seeds.six26 (r2580 m) (Seeds.swap_last (Seeds.swap_first h124)) h29 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => ctx.cL242 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h0 h124 (Seeds.swap_last (Seeds.swap_first h131)))

theorem t9375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => ctx.cL1020 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_first h140) (Seeds.swap_first h29) h32)
    (fun h33 => t9374 ctx m h0 h7 h14 h29 h33 h43 h63 h70 h81 h96 h124)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t9376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h140 : W140 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t9375 ctx m h0 h7 h14 h29 h43 h63 h70 h81 h96 h124 h140)
    (fun h71 => ctx.cL733 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) h124 (Seeds.swap_last (Seeds.swap_first h71)) h96)

theorem t9377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t9376 ctx m h0 h7 h14 h29 h43 h63 h81 h96 h124 h140)
    (fun h15 => ctx.cL11 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) (Seeds.swap_last h63) h15)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL704 (r2522 m) h29 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t9378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h96 : W96 m) (h124 : W124 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => t9377 ctx m h0 h7 h29 h43 h63 h81 h96 h124 h140)
    (fun h82 => ctx.cL3 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h82))
    (fun h83 => ctx.cL229 m h0 h7 h29 h83 h96 h124)

theorem t9379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h96 : W96 m) (h124 : W124 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t9378 ctx m h0 h7 h29 h43 h63 h96 h124 h140)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h96 : W96 m) (h124 : W124 m) (h140 : W140 m) : False :=
  t9379 ctx m h0 h7 h29 h43 h96 h124 h140

theorem t9380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h82 : W82 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL615 (r126 m) h7 h0 (Seeds.swap_last h14) h82 h47 (Seeds.swap_first h138) h127)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL980 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h0) (Seeds.swap_last h29) (Seeds.swap_first h82))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h82 : W82 m) (h127 : W127 m) (h138 : W138 m) : False :=
  t9380 ctx m h0 h7 h29 h47 h82 h127 h138

theorem t9381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => ctx.cL809 (r1010 m) (Seeds.swap_last h27) h157 h120 (Seeds.swap_last h100) h65 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL955 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 h157 h65 h80)
    (fun h81 => ctx.cL189 (r3132 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h157)) h17)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t9382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL959 (r1142 m) h157 (Seeds.swap_last h120) (Seeds.swap_first h25) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h100))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t9381 ctx m h0 h8 h17 h27 h65 h100 h120 h157)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) (h157 : W157 m) : False :=
  t9382 ctx m h0 h8 h17 h65 h100 h120 h157

theorem t9383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h121 : W121 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit111 (r657 m) (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_last h160) (Seeds.swap_last h14) (Seeds.swap_first h63) (Seeds.swap_first h138))
    (fun h64 => ctx.cL900 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 (Seeds.swap_last h14) (Seeds.swap_first h138) (Seeds.swap_last h160))
    (fun h65 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))

theorem t9384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h79 : W79 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL903 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) h138 h7 (Seeds.swap_last h121) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h159 => ctx.cL955 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) h0 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => t9383 ctx m h0 h7 h14 h26 h45 h121 h138 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem L849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h79 : W79 m) (h121 : W121 m) (h138 : W138 m) : False :=
  t9384 ctx m h0 h7 h14 h26 h45 h79 h121 h138

theorem t9385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL717 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h43 h81)
    (fun h82 => ctx.cL452 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h43) (Seeds.swap_first h82) (Seeds.swap_last h31) (Seeds.swap_first h27) (Seeds.swap_last h7))
    (fun h83 => ctx.cL804 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h83 h31)

theorem L749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) : False :=
  t9385 ctx m h0 h7 h14 h27 h31 h43 h65 h98

theorem t9386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.five18 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last h126) (Seeds.swap_first h161) h124)
    (fun h127 => ctx.cL389 m h0 h7 h14 h28 h31 h71 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL733 m h0 h7 h14 h42 h71 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t9387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h97 : W97 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL448 (r314 m) (Seeds.swap_last h31) h97 (Seeds.swap_first h69) h28 h7)
    (fun h70 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))
    (fun h71 => t9386 ctx m h0 h7 h14 h28 h31 h42 h71 h124 h161)

theorem t9388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h97 : W97 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t9387 ctx m h0 h7 h14 h28 h31 h42 h97 h124 h161)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL525 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) h7 h28 h124)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem L986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h97 : W97 m) (h124 : W124 m) (h161 : W161 m) : False :=
  t9388 ctx m h0 h7 h14 h28 h31 h97 h124 h161

theorem t9389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h83 : W83 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => ctx.cL901 (r60 m) h42 h7 h33 h83 (Seeds.swap_last h67) h180)
    (fun h181 => ctx.cL947 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h181 (Seeds.swap_first h67) (Seeds.swap_last h33))
    (fun h182 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.five2 (r3672 m) (Seeds.swap_first h83) (Seeds.swap_first h14) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit52 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h120) (Seeds.swap_first h140))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t9390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => t9389 ctx m h0 h7 h14 h33 h42 h67 h83 h120 h129 h140)
    (fun h121 => Seeds.six52 (r2450 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h0) (Seeds.swap_first h33) h42 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) (Seeds.swap_first h67))
    (fun h122 => ctx.cL830 m h0 h7 h33 h42 h67 h122)
    (fun h123 => ctx.cL493 m h0 h7 h14 h33 h42 h67 h123)
    (fun h124 => ctx.cL1058 (r60 m) h42 h7 h33 h83 (Seeds.swap_first h124))
    (fun h125 => ctx.cL660 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) h140 (Seeds.swap_last h14))

theorem t9391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t9390 ctx m h0 h7 h14 h33 h42 h63 h67 h83 h129 h140)
    (fun h130 => ctx.cL68 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67 (Seeds.swap_first h83))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t9392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h83 : W83 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL387 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h67 h33)
    (fun h63 => t9391 ctx m h0 h7 h14 h33 h42 h63 h67 h83 h140)
    (fun h64 => ctx.cL914 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h67 h64 (Seeds.swap_first h83))
    (fun h65 => Seeds.five2 (r528 m) (Seeds.swap_last h67) h14 (Seeds.swap_first h83) h65)

theorem L776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h83 : W83 m) (h140 : W140 m) : False :=
  t9392 ctx m h0 h7 h14 h33 h42 h67 h83 h140

theorem t9393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h69 : W69 m) (h96 : W96 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL561 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h80 => ctx.cL520 (r558 m) (Seeds.swap_last h80) (Seeds.swap_last h43) (Seeds.swap_last h96) (Seeds.swap_first h16) h32 h0 (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h81 => ctx.cL20 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h69) (Seeds.swap_first h81))
    (fun h82 => ctx.cL645 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h43) (Seeds.swap_first h82) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h83 => ctx.cL342 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h83) h7)

theorem t9394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h69 : W69 m) (h96 : W96 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL561 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h80 => Seeds.six52 (r1008 m) (Seeds.swap_first h96) h32 h16 (Seeds.swap_last h80) (Seeds.swap_last h27) h158 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h81 => ctx.cL20 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h69) (Seeds.swap_first h81))
    (fun h82 => ctx.cL322 m h0 h7 h16 h47 h69 h82 h127)
    (fun h83 => ctx.cL342 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h83) h7)

theorem t9395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h69 : W69 m) (h96 : W96 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h27 => t9394 ctx m h0 h7 h16 h27 h32 h47 h69 h96 h127 h158)
    (fun h28 => ctx.cL757 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) h96 h16 (Seeds.swap_first h69))
    (fun h29 => ctx.cL14 (r26 m) (Seeds.swap_last h0) h32 h29 (Seeds.swap_first h47))

theorem t9396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h69 : W69 m) (h96 : W96 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => t9393 ctx m h0 h7 h16 h32 h43 h69 h96 h127 h158)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL377 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h127) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t9395 ctx m h0 h7 h16 h32 h47 h69 h96 h127 h158)

theorem L816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h69 : W69 m) (h96 : W96 m) (h127 : W127 m) (h158 : W158 m) : False :=
  t9396 ctx m h0 h7 h16 h32 h69 h96 h127 h158

theorem t9397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL903 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_first h66) (Seeds.swap_first h0) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL147 m h0 h7 h26 h64 h129 h185)

theorem t9398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t9397 ctx m h0 h7 h16 h26 h33 h64 h66 h121 h129)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))

theorem L850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h129 : W129 m) : False :=
  t9398 ctx m h0 h7 h16 h33 h64 h66 h121 h129

theorem t9399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h38 : W38 m) (h65 : W65 m) (h66 : W66 m) (h75 : W75 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1779 m) (Seeds.swap_last h75) (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => ctx.cL722 (r1703 m) h75 (Seeds.swap_first h66) (Seeds.swap_last h65) h188 (Seeds.swap_first h185) h81 h98)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL723 (r2498 m) (Seeds.swap_last (Seeds.swap_first h75)) h190 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h191 => ctx.cL724 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 (Seeds.swap_last h191))

theorem t9400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL721 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => t9399 ctx m h0 h7 h27 h38 h65 h66 h75 h81 h98 h124 h185)
    (fun h76 => ctx.cL311 (r505 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h76 h38 (Seeds.swap_last h127))
    (fun h77 => ctx.cL312 (r505 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h77 h38 (Seeds.swap_last h127))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1059 ctx, L1009 ctx, L1056 ctx, L1028 ctx, L1016 ctx, L1013 ctx, L1051 ctx, L1053 ctx, L1031 ctx, L969 ctx, L1027 ctx, L886 ctx, L998 ctx, L739 ctx, L849 ctx, L749 ctx, L986 ctx, L776 ctx, L816 ctx, L850 ctx, t9400 ctx⟩

end SevenDirections.Checked.B120
