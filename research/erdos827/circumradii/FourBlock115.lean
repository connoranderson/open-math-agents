import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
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

/-! Conditional deductions for the seven-point chord proof, block 116. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B115

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL132 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W138 m → W157 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cK77 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W123 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL466 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W64 m → W131 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL641 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W128 m → False
  cL613 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W128 m → W160 m → False
  cL361 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W97 m → W127 m → False
  cL489 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W185 m → False
  cL479 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W120 m → W181 m → False
  cL349 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W127 m → W143 m → False
  cL600 : ∀ m : Model G, W0 m → W7 m → W32 m → W123 m → W140 m → W185 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL445 : ∀ m : Model G, W0 m → W7 m → W35 m → W45 m → W120 m → W128 m → False
  cL660 : ∀ m : Model G, W0 m → W7 m → W121 m → W130 m → W143 m → W160 m → False
  cL607 : ∀ m : Model G, W0 m → W7 m → W121 m → W143 m → W160 m → W180 m → False
  cL612 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W83 m → W129 m → False
  cL658 : ∀ m : Model G, W0 m → W8 m → W29 m → W35 m → W66 m → W124 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL421 : ∀ m : Model G, W0 m → W8 m → W29 m → W101 m → W123 m → W182 m → False
  cL566 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W45 m → W67 m → W126 m → False
  cL444 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W66 m → W79 m → False
  cL316 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W79 m → False
  cL703 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W70 m → W79 m → False
  cL577 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W80 m → W100 m → False
  cL490 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W125 m → W129 m → False
  cL432 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W66 m → W82 m → W161 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL1011 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W121 m → False
  cL988 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W47 m → False
  cL985 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W139 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL972 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W122 m → W141 m → False
  cL862 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W70 m → W139 m → False
  cL872 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W100 m → False
  cL759 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W129 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL724 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W185 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL926 : ∀ m : Model G, W0 m → W7 m → W27 m → W43 m → W129 m → W140 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL929 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W67 m → W184 m → False
  cL1037 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W184 m → False
  cL1036 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W143 m → W184 m → False
  cL868 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W141 m → W156 m → False
  cL1024 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W120 m → W131 m → False
  cL939 : ∀ m : Model G, W0 m → W7 m → W29 m → W141 m → W156 m → W184 m → False
  cL1039 : ∀ m : Model G, W0 m → W7 m → W43 m → W122 m → W129 m → W140 m → False
  cL763 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W183 m → False
  cL836 : ∀ m : Model G, W0 m → W8 m → W32 m → W83 m → W129 m → W139 m → False
  cL791 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W83 m → W158 m → False
  cL750 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W129 m → W140 m → False
  ct8983 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W65 m → W66 m → W130 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL841 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W81 m → W184 m → False
  cL796 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W122 m → W127 m → False
  cL792 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W141 m → W161 m → False
  cL990 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W122 m → W129 m → False
  cL848 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W67 m → W129 m → W138 m → False
  cL962 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W123 m → W138 m → W157 m → False
  cL903 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W69 m → W127 m → False
  cL907 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W67 m → W129 m → False
  cL904 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W69 m → W157 m → False
  cL941 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W130 m → W139 m → W159 m → False
  cL770 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W35 m → W130 m → W139 m → False
  cL854 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W43 m → W101 m → False
  cL992 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W45 m → W65 m → False
  cL993 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W46 m → W124 m → False
  cL769 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W65 m → W79 m → False
  cL871 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W143 m → False
  cL845 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W157 m → False
  cL873 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W160 m → False
  cL938 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W43 m → W101 m → False
  cL931 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W43 m → W139 m → False
  cL924 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W45 m → W143 m → False
  cL844 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W65 m → W68 m → False
  ct9048 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W65 m → W80 m → W97 m → W120 m → False
  ct9049 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W81 m → W120 m → W158 m → False
  ct9051 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W65 m → W81 m → W97 m → W120 m → W161 m → False

theorem t8984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL490 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h0 h65 (Seeds.swap_first h127) (Seeds.swap_first h184))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.ct8983 m h0 h7 h14 h31 h65 h66 h130 h184)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL329 (r158 m) h66 h61 h81 h184)
    (fun h62 => ctx.cL309 (r252 m) h31 (Seeds.swap_last h0) h66 (Seeds.swap_last h62) h81 h184)
    (fun h63 => ctx.cL791 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h184) h31)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t8984 ctx m h0 h7 h14 h31 h65 h66 h81 h184)

theorem L841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h184 : W184 m) : False :=
  t8985 ctx m h0 h7 h14 h31 h66 h81 h184

theorem t8986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h122 : W122 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => ctx.cL309 (r902 m) h138 h122 h127 (Seeds.swap_first h0) (Seeds.swap_first h31) (Seeds.swap_last h70))
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => ctx.cL929 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_last h31) (Seeds.swap_last h127) (Seeds.swap_first h140) h122)
    (fun h141 => ctx.cL613 (r26 m) (Seeds.swap_last h0) h31 h14 h127 (Seeds.swap_last h122) h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h122 : W122 m) (h127 : W127 m) : False :=
  t8986 ctx m h0 h7 h14 h31 h70 h122 h127

theorem t8987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h83 : W83 m) (h97 : W97 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL235 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 h42 (Seeds.swap_last h25) (Seeds.swap_last h7) (Seeds.swap_first h33))
    (fun h26 => ctx.cL71 (r62 m) h42 h26 h7 h33 h161 (Seeds.swap_first h141))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL832 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 (Seeds.swap_first h161) h141)
    (fun h29 => ctx.cL490 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_first h29) (Seeds.swap_first h141) (Seeds.swap_first h161))

theorem t8988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h83 : W83 m) (h126 : W126 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => t8987 ctx m h0 h7 h14 h33 h42 h83 h97 h141 h161)
    (fun h98 => Seeds.unit59 (r950 m) (Seeds.swap_last h98) h126 h161 (Seeds.swap_first h0) h141)
    (fun h99 => ctx.cL12 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last (Seeds.swap_first h42)) h99)
    (fun h100 => ctx.cL597 (r4032 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t8989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h126 : W126 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L841 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h79 h42 h33 h161)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cK69 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_first h141))
    (fun h83 => t8988 ctx m h0 h7 h14 h33 h42 h83 h126 h141 h161)

theorem t8990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => t8989 ctx m h0 h7 h14 h33 h42 h126 h141 h161)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h141 : W141 m) (h161 : W161 m) : False :=
  t8990 ctx m h0 h7 h14 h33 h42 h141 h161

theorem t8991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.five0 (r440 m) (Seeds.swap_last h66) h0 (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h122))
    (fun h182 => ctx.cL365 (r126 m) h7 h0 h62 h33 (Seeds.swap_last h182))
    (fun h183 => ctx.cL624 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 (Seeds.swap_last h122) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h7))
    (fun h184 => ctx.cL781 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_first h66) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h185 => ctx.cL36 (r156 m) h66 h0 (Seeds.swap_first h185) h122)

theorem t8992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t8991 ctx m h0 h7 h33 h62 h66 h83 h122 h129 h138 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL540 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h66 h160)
    (fun h161 => Seeds.six62 (r168 m) h129 h161 h62 h33 (Seeds.swap_last h14) (Seeds.swap_first h138))

theorem t8993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => t8992 ctx m h0 h7 h14 h29 h33 h62 h66 h83 h122 h129 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => ctx.cL750 m h0 h7 h14 h29 h122 h129 h140)
    (fun h141 => ctx.cL972 m h0 h7 h14 h33 h122 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL219 m h0 h7 h14 h33 h81 h122)
    (fun h82 => ctx.cL764 (r168 m) (Seeds.swap_last h7) h62 h82 (Seeds.swap_last h14) (Seeds.swap_first h122) h129)
    (fun h83 => t8993 ctx m h0 h7 h14 h29 h33 h62 h66 h83 h122 h129)

theorem t8995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t8994 ctx m h0 h7 h14 h29 h33 h62 h66 h122 h129)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t8996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t8995 ctx m h0 h7 h14 h29 h33 h66 h122 h129)

theorem L990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h122 : W122 m) (h129 : W129 m) : False :=
  t8996 ctx m h0 h7 h14 h33 h66 h122 h129

theorem t8997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL186 m h0 h7 h14 h43 h67 h129)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL658 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) h33 h45 h7 (Seeds.swap_last h129))
    (fun h46 => ctx.cL862 (r126 m) h7 h0 (Seeds.swap_last h14) h67 h46 h129)
    (fun h47 => ctx.cL836 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h33))

theorem L848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) : False :=
  t8997 ctx m h0 h7 h14 h33 h67 h129 h138

theorem t8998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h123 : W123 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL132 m h0 h7 h14 h25 h33 h138 h157)
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL45 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem L962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h123 : W123 m) (h138 : W138 m) (h157 : W157 m) : False :=
  t8998 ctx m h0 h7 h14 h33 h123 h138 h157

theorem t8999 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r670 m) (Seeds.swap_first h82) (Seeds.swap_last h43) h14 (Seeds.swap_last h138) (Seeds.swap_first h157))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => ctx.cL421 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h82) h69 (Seeds.swap_last h140) (Seeds.swap_last h127))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t9000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h127 : W127 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL331 (r872 m) h120 h127 (Seeds.swap_first h43) (Seeds.swap_last h69) (Seeds.swap_last h82))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL510 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_first h35) (Seeds.swap_last h0))
    (fun h125 => ctx.cL872 (r1040 m) (Seeds.swap_last h127) h158 (Seeds.swap_last h35) h125 (Seeds.swap_first h14) (Seeds.swap_first h7))

theorem t9001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h127 : W127 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL687 m h0 h7 h14 h25 h43 h139)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t9000 ctx m h0 h7 h14 h27 h35 h43 h69 h82 h101 h127 h139 h158)
    (fun h28 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))
    (fun h29 => ctx.cL20 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t9002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL56 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h139) (Seeds.swap_first h82))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL11 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t9001 ctx m h0 h7 h14 h35 h43 h69 h82 h101 h127 h139 h158)

theorem t9003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r55 m) (Seeds.swap_first h69) h138 (Seeds.swap_last h158) h35)
    (fun h139 => t9002 ctx m h0 h7 h14 h35 h43 h69 h82 h127 h139 h158)
    (fun h140 => ctx.cL421 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h82) h69 (Seeds.swap_last h140) (Seeds.swap_last h127))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t9004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h82 : W82 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => t8999 ctx m h7 h14 h43 h69 h82 h127 h157)
    (fun h158 => t9003 ctx m h0 h7 h14 h35 h43 h69 h82 h127 h158)
    (fun h159 => Seeds.five2 (r3654 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL361 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h43) (Seeds.swap_last h127) (Seeds.swap_first h161) h0)

theorem t9005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL622 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h69 h35)
    (fun h82 => t9004 ctx m h0 h7 h14 h35 h43 h69 h82 h127)
    (fun h83 => ctx.cL1036 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) h14 h69 (Seeds.swap_last h127))

theorem L903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h69 : W69 m) (h127 : W127 m) : False :=
  t9005 ctx m h0 h7 h14 h35 h43 h69 h127

theorem t9006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h67 : W67 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL804 m h0 h7 h14 h29 h35 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL52 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h129) (Seeds.swap_last h7) (Seeds.swap_first h0))
    (fun h82 => ctx.cL641 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h67) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t9007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => ctx.cL612 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h139 => ctx.cL607 (r3384 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h14) (Seeds.swap_last h129) (Seeds.swap_last h67) (Seeds.swap_first h0))
    (fun h140 => t9006 ctx m h0 h7 h14 h29 h35 h47 h67 h129 h140)
    (fun h141 => ctx.cL1037 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last h14) (Seeds.swap_first h47) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t9008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL15 (r2168 m) (Seeds.swap_first h25) h35 h47 h7)
    (fun h26 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)
    (fun h27 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)
    (fun h28 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))
    (fun h29 => t9007 ctx m h0 h7 h14 h29 h35 h47 h67 h129)

theorem L907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h67 : W67 m) (h129 : W129 m) : False :=
  t9008 ctx m h0 h7 h14 h35 h47 h67 h129

theorem t9009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h79 : W79 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL15 (r2168 m) (Seeds.swap_first h25) h35 h47 h7)
    (fun h26 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)
    (fun h27 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)
    (fun h28 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))
    (fun h29 => ctx.cL804 m h0 h7 h14 h29 h35 h79)

theorem t9010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h69 : W69 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t9009 ctx m h0 h7 h14 h35 h47 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five0 (r2556 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h69 : W69 m) (h157 : W157 m) : False :=
  t9010 ctx m h0 h7 h14 h35 h47 h69 h157

theorem t9011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h46 : W46 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h27 => ctx.cL985 m h0 h7 h14 h27 h46 h139)
    (fun h28 => ctx.cL329 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h46) (Seeds.swap_first h31))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t9012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t9011 ctx m h0 h7 h14 h31 h46 h139 h159)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL249 m h0 h7 h14 h33 h46 h130 h139)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL763 (r3984 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) (Seeds.swap_first h14) (Seeds.swap_last h139) h7)

theorem L941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  t9012 ctx m h0 h7 h14 h46 h130 h139 h159

theorem t9013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit6 (r1814 m) h64 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.five21 (r1112 m) h139 h130 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => ctx.cL724 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 h139 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t9014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h66 : W66 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => t9013 ctx m h0 h15 h25 h35 h64 h66 h130 h139)
    (fun h65 => ctx.cL1024 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last h35) h139 h66 h65)

theorem t9015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h123 : W123 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => t9014 ctx m h0 h7 h15 h25 h35 h66 h130 h139)
    (fun h67 => ctx.cL1039 (r126 m) h7 h0 h67 h123 h139 h130)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t9016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => t9015 ctx m h0 h7 h15 h25 h35 h123 h130 h139)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h130 : W130 m) (h139 : W139 m) : False :=
  t9016 ctx m h0 h7 h15 h25 h35 h130 h139

theorem t9017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h101 : W101 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL577 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h27 h32 h101)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL479 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h27) (Seeds.swap_first h64) h32 (Seeds.swap_first h131))
    (fun h65 => ctx.cL455 (r722 m) (Seeds.swap_first h0) h15 h7 h32 h65 (Seeds.swap_first h101))

theorem t9018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h101 : W101 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t9017 ctx m h0 h7 h15 h27 h32 h43 h101 h131 h157)
    (fun h158 => ctx.cL566 (r3782 m) (Seeds.swap_first h158) (Seeds.swap_first h131) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h27))
    (fun h159 => ctx.cL20 (r488 m) h32 (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r444 m) (Seeds.swap_last h43) (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t9019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h101 : W101 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL703 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h127 h32 h43 h27)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL489 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h27) (Seeds.swap_last h7) h32 (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => t9018 ctx m h0 h7 h15 h27 h32 h43 h101 h131)

theorem L854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h101 : W101 m) : False :=
  t9019 ctx m h0 h7 h15 h27 h32 h43 h101

theorem t9020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL11 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_last h27) (Seeds.swap_first h15))
    (fun h80 => ctx.cL342 (r722 m) (Seeds.swap_first h0) h15 h45 h80)
    (fun h81 => L770 ctx (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 (Seeds.swap_last (Seeds.swap_first h65)) h27 h32)
    (fun h82 => ctx.cL20 (r1932 m) h82 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h83 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem L992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) : False :=
  t9020 ctx m h0 h7 h15 h27 h32 h45 h65

theorem t9021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => ctx.cL659 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last h66) (Seeds.swap_first h124))
    (fun h67 => ctx.cL451 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124) h46 (Seeds.swap_first h67))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL600 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_first h70) h27 h7 (Seeds.swap_first h124))
    (fun h71 => Seeds.unit60 (r2101 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem L993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h124 : W124 m) : False :=
  t9021 ctx m h0 h7 h15 h27 h32 h46 h124

theorem t9022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL396 m h0 h7 h15 h27 h79 h181)
    (fun h182 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL349 (r170 m) (Seeds.swap_last h7) h79 h0 h96 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h184))
    (fun h185 => ctx.cL724 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h65 (Seeds.swap_last h185))

theorem t9023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t9022 ctx m h0 h7 h15 h27 h32 h65 h79 h96 h120 h140)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL1024 (r126 m) h7 h0 (Seeds.swap_first h65) h32 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143))

theorem t9024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => t9023 ctx m h0 h7 h15 h27 h32 h65 h79 h96 h120)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL350 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h100 h79)
    (fun h101 => ctx.cL455 (r722 m) (Seeds.swap_first h0) h15 h7 h32 h65 (Seeds.swap_first h101))

theorem t9025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL857 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h124 h127)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.five21 (r3294 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_first h129) (Seeds.swap_last h32))
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => ctx.cL8 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_last h131))

theorem t9026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL584 (r914 m) (Seeds.swap_last h15) h140 h124 (Seeds.swap_first h32) h79)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t9025 ctx m h0 h7 h15 h27 h32 h65 h124 h143)

theorem t9027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) : False :=
  branch20 m
    (fun h120 => t9024 ctx m h0 h7 h15 h27 h32 h65 h79 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t9026 ctx m h0 h7 h15 h27 h32 h65 h79 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) : False :=
  t9027 ctx m h0 h7 h15 h27 h32 h65 h79

theorem t9028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL857 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h124 h127)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL143 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_first h129) h7 h143)
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => ctx.cL16 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last h131) (Seeds.swap_first h0))

theorem L871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h124 : W124 m) (h143 : W143 m) : False :=
  t9028 ctx m h0 h7 h15 h27 h32 h124 h143

theorem t9029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h124 : W124 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => ctx.cL926 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h140 h124 h32 h27)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => L871 ctx m h0 h7 h15 h27 h32 h124 h143)

theorem L845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h124 : W124 m) (h157 : W157 m) : False :=
  t9029 ctx m h0 h7 h15 h27 h32 h124 h157

theorem t9030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL857 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h124 h127)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem L873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h124 : W124 m) (h160 : W160 m) : False :=
  t9030 ctx m h0 h7 h15 h27 h32 h124 h160

theorem t9031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL510 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_first h35) (Seeds.swap_last h0))
    (fun h125 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t9032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h80 : W80 m) (h101 : W101 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t9031 ctx m h0 h7 h27 h35 h43 h101 h143 h157)

theorem t9033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t9032 ctx m h0 h7 h15 h27 h35 h43 h80 h101 h157)
    (fun h81 => ctx.cL899 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h7 h43 (Seeds.swap_first h81))
    (fun h82 => Seeds.five36 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t9034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => ctx.cL466 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last h128) h7 (Seeds.swap_last h101))
    (fun h129 => ctx.cL900 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => L769 ctx (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h130 h139 (Seeds.swap_last (Seeds.swap_first h35)) h27)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t9035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL510 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_first h35) (Seeds.swap_last h0))
    (fun h125 => t9034 ctx m h0 h7 h15 h27 h35 h43 h101 h125 h139)

theorem t9036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit66 (r393 m) h35 (Seeds.swap_last h143) (Seeds.swap_first h122) (Seeds.swap_first h27))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL510 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_first h35) (Seeds.swap_last h0))
    (fun h125 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t9037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t9035 ctx m h0 h7 h15 h27 h35 h43 h101 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t9036 ctx m h0 h7 h27 h35 h43 h101 h143)

theorem t9038 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t9033 ctx m h0 h7 h15 h27 h35 h43 h101 h157)
    (fun h158 => t9037 ctx m h0 h7 h15 h27 h35 h43 h101 h158)
    (fun h159 => ctx.cL20 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem L938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) : False :=
  t9038 ctx m h0 h7 h15 h27 h35 h43 h101

theorem t9039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL899 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h158) (Seeds.swap_last h27) (Seeds.swap_last h35))
    (fun h125 => ctx.cL672 (r1160 m) (Seeds.swap_last h139) (Seeds.swap_last h158) (Seeds.swap_first h43) (Seeds.swap_first h125) (Seeds.swap_first h7) h129)

theorem t9040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h96 : W96 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL866 (r852 m) h15 (Seeds.swap_first h0) h127 (Seeds.swap_last (Seeds.swap_first h35)) h43 (Seeds.swap_last h96))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => t9039 ctx m h0 h7 h27 h35 h43 h129 h139 h158)
    (fun h130 => L769 ctx (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h130 h139 (Seeds.swap_last (Seeds.swap_first h35)) h27)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t9041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t9040 ctx m h0 h7 h15 h27 h35 h43 h96 h139 h158)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL660 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h43 h27 (Seeds.swap_first h35) (Seeds.swap_first h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => L938 ctx m h0 h7 h15 h27 h35 h43 h101)

theorem t9042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL316 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h127 h139 h124 h27)
    (fun h125 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t9043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t9042 ctx m h0 h7 h15 h27 h35 h43 h127 h139)
    (fun h128 => ctx.cL988 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h161) h43)
    (fun h129 => ctx.cL872 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h129 h43 (Seeds.swap_first h161))
    (fun h130 => L769 ctx (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h130 h139 (Seeds.swap_last (Seeds.swap_first h35)) h27)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t9044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t9041 ctx m h0 h7 h15 h27 h35 h43 h139 h158)
    (fun h159 => ctx.cL20 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t9043 ctx m h0 h7 h15 h27 h35 h43 h139 h161)

theorem L931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h139 : W139 m) : False :=
  t9044 ctx m h0 h7 h15 h27 h35 h43 h139

theorem L924 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h143 : W143 m) : False :=
  Seeds.six42 (r4136 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h15))

theorem t9045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch7 m
    (fun h42 => ctx.cL444 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h128 h120 (Seeds.swap_last (Seeds.swap_first h42)) h27)
    (fun h43 => ctx.cL868 (r3654 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h43) (Seeds.swap_first h27) h7)
    (fun h44 => ctx.cL484 (r126 m) h7 h0 (Seeds.swap_first h65) h68 h44)
    (fun h45 => ctx.cL445 m h0 h7 h35 h45 h120 h128)
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem t9046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h68 : W68 m) (h128 : W128 m) : False :=
  branch20 m
    (fun h120 => t9045 ctx m h0 h7 h15 h27 h35 h65 h68 h120 h128)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL939 (r3654 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h27) h7 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t9047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h68 : W68 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t9046 ctx m h0 h7 h15 h27 h35 h65 h68 h128)
    (fun h129 => ctx.cK77 (r852 m) h15 (Seeds.swap_first h0) h129 (Seeds.swap_last (Seeds.swap_first h35)) h68)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h68 : W68 m) : False :=
  t9047 ctx m h0 h7 h15 h27 h35 h65 h68

theorem t9048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL432 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_first h7) (Seeds.swap_first h97))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL859 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h65)) h129 h27)
    (fun h130 => ctx.cL759 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h130 h97)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t9049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h81 : W81 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL138 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h15 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h143 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)

theorem t9050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => ctx.cL143 (r420 m) h97 (Seeds.swap_first h27) (Seeds.swap_last h7) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL1011 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL8 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 h184)
    (fun h185 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t9051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL138 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h15 h139)
    (fun h140 => t9050 ctx m h0 h7 h15 h27 h65 h81 h97 h120 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit59 (r956 m) (Seeds.swap_last h97) h120 (Seeds.swap_first h161) (Seeds.swap_first h0) h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L841 ctx, L796 ctx, L792 ctx, L990 ctx, L848 ctx, L962 ctx, L903 ctx, L907 ctx, L904 ctx, L941 ctx, L770 ctx, L854 ctx, L992 ctx, L993 ctx, L769 ctx, L871 ctx, L845 ctx, L873 ctx, L938 ctx, L931 ctx, L924 ctx, L844 ctx, t9048 ctx, t9049 ctx, t9051 ctx⟩

end SevenDirections.Checked.B115
