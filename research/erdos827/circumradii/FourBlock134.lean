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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 135. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B134

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL185 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W184 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL200 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W65 m → W120 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL551 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W101 m → W138 m → False
  cL428 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W120 m → W158 m → False
  cL546 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W44 m → W185 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL676 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W181 m → False
  cL375 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W70 m → W126 m → False
  cL513 : ∀ m : Model G, W0 m → W7 m → W16 m → W124 m → W126 m → W180 m → False
  cL663 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W79 m → W126 m → False
  cL359 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → W160 m → False
  cL641 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W128 m → False
  cL524 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W130 m → False
  cL642 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W131 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL410 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W66 m → W184 m → False
  cL337 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W138 m → W161 m → W184 m → False
  cL412 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W100 m → W120 m → False
  cL675 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W127 m → W182 m → False
  cL469 : ∀ m : Model G, W0 m → W7 m → W32 m → W45 m → W80 m → W127 m → W138 m → False
  cL420 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W66 m → W82 m → W98 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL820 : ∀ m : Model G, W0 m → W8 m → W67 m → W123 m → W142 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL734 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W96 m → W131 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL765 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W127 m → W159 m → False
  cL772 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W161 m → False
  cL771 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W158 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL1003 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W96 m → W182 m → False
  cL1036 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W143 m → W184 m → False
  cL936 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W124 m → W159 m → False
  cL750 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W129 m → W140 m → False
  cL854 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W43 m → W101 m → False
  cL867 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W65 m → W120 m → False
  cL963 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W47 m → W82 m → W139 m → False
  cL722 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W80 m → W141 m → False
  cL783 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W61 m → W82 m → W120 m → False
  cL1016 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W160 m → W182 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1200 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W138 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1095 : ∀ m : Model G, W0 m → W8 m → W32 m → W82 m → W99 m → False
  cL1068 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W141 m → False
  cL1147 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W61 m → False
  cL1204 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W79 m → False
  cL1120 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W157 m → False
  cL1212 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → False
  cL1102 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W42 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1236 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W121 m → False
  cL1062 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W100 m → False
  cL1162 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W99 m → W130 m → False
  cL1101 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W61 m → False
  cL1064 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W61 m → False
  cL1220 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W80 m → W183 m → False
  cL1085 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W65 m → W126 m → False
  cL1221 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W81 m → W123 m → False
  cL1076 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W61 m → W125 m → False
  cL1156 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W129 m → W141 m → False
  cL1110 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W98 m → W125 m → False
  cL1235 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W158 m → False
  cL1094 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W83 m → False
  cL1130 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W66 m → W99 m → False
  cL1131 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W81 m → W100 m → False
  cL1237 : ∀ m : Model G, W0 m → W7 m → W26 m → W81 m → W101 m → W180 m → False
  cL1087 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W140 m → W181 m → False
  cL1071 : ∀ m : Model G, W0 m → W7 m → W29 m → W97 m → W120 m → W131 m → False
  cL1139 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W100 m → False
  cL1119 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W79 m → False
  cL1061 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W99 m → False
  cL1121 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W125 m → False
  cL1213 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W79 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1103 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W65 m → W141 m → False
  cL1184 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W79 m → W100 m → False
  cL1187 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W125 m → W130 m → False
  cL1214 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W67 m → W79 m → False
  cL1226 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W69 m → W79 m → W100 m → False
  cL1215 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W46 m → W120 m → False
  cL1104 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W98 m → False
  cL1118 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W99 m → False
  cL1223 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W141 m → False
  cL1216 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W160 m → False
  cL1170 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W122 m → W129 m → False
  cL1171 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W122 m → W130 m → False
  cL1233 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W42 m → W79 m → W98 m → False
  cL1158 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W42 m → W79 m → W141 m → False
  cL1189 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W47 m → W66 m → W81 m → False
  cL1169 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W81 m → W185 m → False
  cL1091 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W82 m → W98 m → False
  cL1125 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → W141 m → False
  cL1098 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W120 m → W129 m → W140 m → False
  cL1136 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W129 m → W138 m → W184 m → False
  cL1143 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W61 m → W100 m → False
  cL1218 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W98 m → W157 m → False
  cL1066 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W66 m → W121 m → False
  cL1079 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W65 m → W120 m → W143 m → False
  ct10470 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W65 m → W69 m → False

theorem t10405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL806 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h158) (Seeds.swap_first h42))
    (fun h121 => ctx.cL1003 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h158) (Seeds.swap_first h141) (Seeds.swap_last h14))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t10406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL641 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h65) (Seeds.swap_first h141) (Seeds.swap_last h156))
    (fun h157 => ctx.cL438 m h0 h7 h14 h26 h65 h157)
    (fun h158 => t10405 ctx m h0 h7 h14 h26 h42 h65 h141 h158)
    (fun h159 => ctx.cL642 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h65) (Seeds.swap_first h141) (Seeds.swap_first h159))
    (fun h160 => ctx.cL524 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h65) (Seeds.swap_first h141) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem L1103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h141 : W141 m) : False :=
  t10406 ctx m h0 h7 h14 h26 h42 h65 h141

theorem t10407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h100 : W100 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1147 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) (Seeds.swap_last h79) (Seeds.swap_first h100) h7)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL1213 m h0 h7 h14 h26 h33 h42 h79)
    (fun h34 => ctx.cL1064 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h34) (Seeds.swap_last h79) (Seeds.swap_first h100) h7)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L1184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h100 : W100 m) : False :=
  t10407 ctx m h0 h7 h14 h26 h42 h79 h100

theorem t10408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1121 m h0 h7 h14 h26 h31 h61 h125)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL375 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h130 h125 h61)
    (fun h34 => ctx.cL973 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h130) (Seeds.swap_last h34))
    (fun h35 => ctx.cL1122 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h35 (Seeds.swap_last h14) (Seeds.swap_last h125))

theorem L1187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h125 : W125 m) (h130 : W130 m) : False :=
  t10408 ctx m h0 h7 h14 h26 h61 h125 h130

theorem t10409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h67 : W67 m) (h79 : W79 m) (h121 : W121 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL663 m h0 h7 h26 h34 h79 h126)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL1087 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h67) (Seeds.swap_last h129) h26 h121)
    (fun h130 => ctx.cL142 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h67) (Seeds.swap_last h183) h121)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t10410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h121 : W121 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => ctx.cL675 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h35 h183 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL3 (r2582 m) h183 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL676 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h35 h183 (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t10411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h121 : W121 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL469 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_first h121) (Seeds.swap_last h14) (Seeds.swap_last h7))
    (fun h34 => t10409 ctx m h0 h7 h14 h26 h34 h67 h79 h121 h183)
    (fun h35 => t10410 ctx m h0 h7 h14 h26 h35 h63 h67 h79 h121 h183)

theorem t10412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL765 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14))
    (fun h121 => t10411 ctx m h0 h7 h14 h26 h63 h67 h79 h121 h183)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL673 m h0 h7 h14 h26 h67 h125)

theorem t10413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h79) (Seeds.swap_first h67))
    (fun h182 => ctx.cL342 (r170 m) (Seeds.swap_last h7) h79 h67 (Seeds.swap_last h182))
    (fun h183 => t10412 ctx m h0 h7 h14 h26 h63 h67 h79 h183)
    (fun h184 => ctx.cL20 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h185 => ctx.cL20 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))

theorem L1214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) : False :=
  t10413 ctx m h0 h7 h14 h26 h63 h67 h79

theorem t10414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1119 m h0 h7 h14 h26 h31 h61 h79)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL1212 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h79 h69)
    (fun h65 => ctx.cL601 (r506 m) (Seeds.swap_last h14) (Seeds.swap_last h79) h69 (Seeds.swap_first h100) h0 (Seeds.swap_first h65))

theorem t10415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t10414 ctx m h0 h7 h14 h26 h31 h69 h79 h100)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h34 => ctx.cL1130 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h69 h26 h34)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L1226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) : False :=
  t10415 ctx m h0 h7 h14 h26 h69 h79 h100

theorem t10416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1076 (r26 m) (Seeds.swap_last h0) h31 h28 h46 h66 h130)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL648 (r26 m) (Seeds.swap_last h0) h31 h28 h14 (Seeds.swap_first h69) h120)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cK69 (r26 m) (Seeds.swap_last h0) h31 h14 h71 h130)

theorem t10417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t10416 ctx m h0 h14 h28 h31 h46 h120 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h120 : W120 m) : False :=
  t10417 ctx m h0 h7 h14 h28 h31 h46 h120

theorem t10418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => ctx.cL410 (r314 m) (Seeds.swap_last h31) h98 h66 h28 (Seeds.swap_last h0) h14 (Seeds.swap_last h138))
    (fun h139 => ctx.cL164 (r26 m) (Seeds.swap_last h0) h31 h14 h66 h127 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL524 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h28 (Seeds.swap_last h127) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t10419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1213 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h28 h0 (Seeds.swap_last h66))
    (fun h43 => ctx.cL1220 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) h83 (Seeds.swap_first h28) (Seeds.swap_last h66) (Seeds.swap_last h127))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t10418 ctx m h0 h7 h14 h28 h31 h46 h66 h98 h127)
    (fun h47 => ctx.cL853 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h127) (Seeds.swap_first h28) (Seeds.swap_last h7))

theorem t10420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL715 (r314 m) (Seeds.swap_last h31) h98 h66 h28 (Seeds.swap_last h0) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL92 (r314 m) (Seeds.swap_last h31) h98 h66 h28 h14 (Seeds.swap_first h81) h7)
    (fun h82 => Seeds.unit82 (r4860 m) h0 (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_first h127) (Seeds.swap_first h31) (Seeds.swap_last h82))
    (fun h83 => t10419 ctx m h0 h7 h14 h28 h31 h66 h83 h98 h127)

theorem t10421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1213 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h28 h0 (Seeds.swap_last h66))
    (fun h43 => ctx.cL1101 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h82) (Seeds.swap_last h31) (Seeds.swap_last h43) h0)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.six5 (r126 m) h130 h66 h46 (Seeds.swap_last h98) (Seeds.swap_last h14) h0)
    (fun h47 => ctx.cL539 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_last h66) (Seeds.swap_first h47) (Seeds.swap_first h82) (Seeds.swap_last h0))

theorem t10422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL715 (r314 m) (Seeds.swap_last h31) h98 h66 h28 (Seeds.swap_last h0) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL92 (r314 m) (Seeds.swap_last h31) h98 h66 h28 h14 (Seeds.swap_first h81) h7)
    (fun h82 => t10421 ctx m h0 h7 h14 h28 h31 h66 h82 h98 h130)
    (fun h83 => ctx.cL412 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h83) (Seeds.swap_last h31) h0 h28 (Seeds.swap_first h130))

theorem t10423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t10420 ctx m h0 h7 h14 h28 h31 h66 h98 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t10422 ctx m h0 h7 h14 h28 h31 h66 h98 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) : False :=
  t10423 ctx m h0 h7 h14 h28 h31 h66 h98

theorem t10424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h99 : W99 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h181 => Seeds.five2 (r2210 m) h99 (Seeds.swap_first h31) h66 (Seeds.swap_first h181))
    (fun h182 => ctx.cL1200 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h28 (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.five36 (r3896 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h99) (Seeds.swap_first h0) (Seeds.swap_last h28))
    (fun h185 => Seeds.five21 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h185) h127 h14)

theorem t10425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h99 : W99 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t10424 ctx m h0 h7 h14 h28 h31 h61 h66 h99 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL1162 m h0 h7 h14 h31 h99 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t10426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h99 : W99 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t10425 ctx m h0 h7 h14 h28 h31 h61 h66 h99)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1131 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h7 h63 h28)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L1118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h99 : W99 m) : False :=
  t10426 ctx m h0 h7 h14 h28 h31 h66 h99

theorem t10427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1213 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h28 h0 (Seeds.swap_last h66))
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL1085 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_last h66) (Seeds.swap_last h141) h0)
    (fun h47 => ctx.cL290 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h31) (Seeds.swap_last h141) h7 h28)

theorem L1223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h141 : W141 m) : False :=
  t10427 ctx m h0 h7 h14 h28 h31 h66 h141

theorem t10428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL722 (r26 m) (Seeds.swap_last h0) h31 h28 h7 (Seeds.swap_first h47) h97 h160)
    (fun h98 => L1104 ctx m h0 h7 h14 h28 h31 h66 h98)
    (fun h99 => L1118 ctx m h0 h7 h14 h28 h31 h66 h99)
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL329 (r4038 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h28)))

theorem t10429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1213 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h28 h0 (Seeds.swap_last h66))
    (fun h43 => ctx.cL11 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) h66 (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL1237 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h46) h28 (Seeds.swap_first h160))
    (fun h47 => t10428 ctx m h0 h7 h14 h28 h31 h47 h66 h160)

theorem L1216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h66 : W66 m) (h160 : W160 m) : False :=
  t10429 ctx m h0 h7 h14 h28 h31 h66 h160

theorem t10430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL717 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_last h122) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL1156 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h14) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => ctx.cL750 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) h161 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last h34))

theorem L1170 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h122 : W122 m) (h129 : W129 m) : False :=
  t10430 ctx m h0 h7 h14 h29 h34 h122 h129

theorem t10431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h122 : W122 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL772 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) h29 h122)
    (fun h67 => ctx.cL84 m h0 h7 h14 h29 h34 h67 h130)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL1137 m h0 h7 h14 h29 h34 h69)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL164 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122))

theorem L1171 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h122 : W122 m) (h130 : W130 m) : False :=
  t10431 ctx m h0 h7 h14 h29 h34 h122 h130

theorem t10432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h79 : W79 m) (h98 : W98 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1147 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) h42 (Seeds.swap_first h29) (Seeds.swap_last h14))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => L1104 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h63 h79 h42 (Seeds.swap_last h98))
    (fun h64 => ctx.cL1064 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h64) h42 (Seeds.swap_first h29) (Seeds.swap_last h14))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h79 : W79 m) (h98 : W98 m) : False :=
  t10432 ctx m h0 h7 h14 h29 h42 h79 h98

theorem t10433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => ctx.cL1235 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h29) (Seeds.swap_last h79) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1236 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h42 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L1158 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h79 : W79 m) (h141 : W141 m) : False :=
  t10433 ctx m h0 h7 h14 h29 h42 h79 h141

theorem t10434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h81 : W81 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1068 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 h0 (Seeds.swap_first h127) (Seeds.swap_first h47))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL783 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h7 (Seeds.swap_last h31) (Seeds.swap_first h47) (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h81 : W81 m) : False :=
  t10434 ctx m h0 h7 h14 h31 h47 h66 h81

theorem t10435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1213 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h81 h66 h31)
    (fun h62 => ctx.cL20 (r158 m) h66 h62 (Seeds.swap_first h185))
    (fun h63 => ctx.cL1085 (r1478 m) (Seeds.swap_first h66) h63 h0 (Seeds.swap_last h14) (Seeds.swap_first h185) (Seeds.swap_last h31))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => L1233 ctx (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h66 h31 (Seeds.swap_last h98))

theorem t10436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => t10435 ctx m h0 h7 h14 h31 h66 h81 h98 h185)
    (fun h99 => Seeds.five2 (r266 m) h66 h31 h99 h81)
    (fun h100 => ctx.cL232 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h0 (Seeds.swap_first h100) (Seeds.swap_first h185))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem L1169 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h185 : W185 m) : False :=
  t10436 ctx m h0 h7 h14 h31 h66 h81 h185

theorem t10437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL1061 (r26 m) (Seeds.swap_last h0) h31 h26 h14 h7 h66 h82)
    (fun h27 => ctx.cL748 m h0 h7 h14 h27 h66 h82)
    (fun h28 => L1104 ctx m h0 h7 h14 h28 h31 h66 h98)
    (fun h29 => L1104 ctx (r314 m) (Seeds.swap_last h31) h98 h66 h29 (Seeds.swap_last h0) h14 h7)

theorem L1091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) : False :=
  t10437 ctx m h0 h7 h14 h31 h66 h82 h98

theorem t10438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h42 : W42 m) (h69 : W69 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL867 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h126) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h127 => ctx.cL1198 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h127) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1125 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h42 : W42 m) (h69 : W69 m) (h141 : W141 m) : False :=
  t10438 ctx m h0 h7 h14 h34 h42 h69 h141

theorem t10439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h67 : W67 m) (h82 : W82 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL412 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h67) (Seeds.swap_first h47) (Seeds.swap_first h140) (Seeds.swap_last h156) h7)
    (fun h157 => Seeds.unit66 (r37 m) (Seeds.swap_first h82) h120 h157 (Seeds.swap_first h47))
    (fun h158 => ctx.cL428 m h0 h7 h14 h47 h120 h158)
    (fun h159 => ctx.cL329 (r1592 m) (Seeds.swap_first h120) h129 h140 h159)
    (fun h160 => ctx.cL936 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h47))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t10440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h82 : W82 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch11 m
    (fun h66 => ctx.cL733 (r126 m) h7 h0 (Seeds.swap_last h14) h66 h47 h140)
    (fun h67 => t10439 ctx m h0 h7 h14 h47 h67 h82 h120 h129 h140)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL1120 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h140) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t10441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL771 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h47 (Seeds.swap_last (Seeds.swap_first h120)) h129)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL52 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h129) (Seeds.swap_last h7) (Seeds.swap_first h0))
    (fun h82 => t10440 ctx m h0 h7 h14 h47 h82 h120 h129 h140)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L1098 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  t10441 ctx m h0 h7 h14 h47 h120 h129 h140

theorem t10442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h70 : W70 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cK74 (r416 m) (Seeds.swap_last h62) h96 (Seeds.swap_first h81) h70 (Seeds.swap_last h184))
    (fun h82 => ctx.cL764 (r168 m) (Seeds.swap_last h7) h62 h82 (Seeds.swap_last h14) (Seeds.swap_first h122) h129)
    (fun h83 => ctx.cL1212 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h138)))

theorem t10443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL546 (r302 m) h96 (Seeds.swap_last h62) h29 h66 (Seeds.swap_last h0) (Seeds.swap_first h138))
    (fun h67 => ctx.cL687 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h67 h129)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t10442 ctx m h0 h7 h14 h62 h70 h96 h122 h129 h138 h184)
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t10444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => t10443 ctx m h0 h7 h14 h29 h62 h96 h122 h129 h138 h184)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => ctx.cL551 m h0 h7 h14 h29 h101 h138)

theorem t10445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL1139 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) h158 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h7 h14)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t10444 ctx m h0 h7 h14 h29 h62 h122 h129 h138 h158 h184)

theorem t10446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t10445 ctx m h0 h7 h14 h62 h122 h129 h138 h158 h184)
    (fun h159 => ctx.cL3 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h0) (Seeds.swap_first h159))
    (fun h160 => ctx.cL246 (r902 m) h138 h122 h129 (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h160))
    (fun h161 => ctx.cL337 m h0 h7 h14 h122 h138 h161 h184)

theorem t10447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t10446 ctx m h0 h7 h14 h62 h122 h129 h138 h184)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L1136 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h184 : W184 m) : False :=
  t10447 ctx m h0 h7 h14 h122 h129 h138 h184

theorem t10448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h66 : W66 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1102 (r62 m) h42 h26 h7 h34 h15 (Seeds.swap_last h0))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL513 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) h26 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h61))
    (fun h45 => ctx.cL1062 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL637 (r722 m) (Seeds.swap_first h0) h15 h34 (Seeds.swap_last (Seeds.swap_first h47)) h61)

theorem t10449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h100 : W100 m) : False :=
  branch11 m
    (fun h66 => t10448 ctx m h0 h7 h15 h26 h34 h61 h66)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem L1143 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h100 : W100 m) : False :=
  t10449 ctx m h0 h7 h15 h26 h34 h61 h100

theorem t10450 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h98 : W98 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => ctx.cL1083 (r1166 m) (Seeds.swap_last h157) (Seeds.swap_last h140) (Seeds.swap_first h42) (Seeds.swap_first h125) (Seeds.swap_first h7))
    (fun h141 => ctx.cL1110 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_first h141) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h142 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL820 (r60 m) h42 h7 (Seeds.swap_last h98) h143 (Seeds.swap_first h125))

theorem t10451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h98 : W98 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1204 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_last h120) (Seeds.swap_first h42) h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL716 m h0 h7 h15 h27 h42 h124)
    (fun h125 => t10450 ctx m h7 h15 h27 h42 h98 h125 h157)

theorem L1218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h98 : W98 m) (h157 : W157 m) : False :=
  t10451 ctx m h0 h7 h15 h27 h42 h98 h157

theorem t10452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.six7 (r1934 m) (Seeds.swap_first h121) (Seeds.swap_last h42) h0 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h66)) h63)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => ctx.cL617 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h121) (Seeds.swap_first h65))

theorem t10453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => t10452 ctx m h0 h7 h15 h28 h35 h42 h66 h121)
    (fun h43 => Seeds.unit100 (r3230 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h43) h129)
    (fun h44 => ctx.cL1094 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h7) h44)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit83 (r626 m) h46 h121 h0 h66 (Seeds.swap_first h15) h35)
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t10454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h121 : W121 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.six7 (r1934 m) (Seeds.swap_first h121) (Seeds.swap_last h42) h0 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h66)) h63)
    (fun h43 => ctx.cL1221 (r4118 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h15) (Seeds.swap_last h121))
    (fun h44 => ctx.cL1094 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h7) h44)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit83 (r626 m) h46 h121 h0 h66 (Seeds.swap_first h15) h35)
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t10455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h121 : W121 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL185 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_last h121) (Seeds.swap_last h83) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h140 => t10454 ctx m h0 h7 h15 h28 h35 h63 h66 h83 h121 h140 h161)
    (fun h141 => ctx.cL1212 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 h141 (Seeds.swap_first h0) (Seeds.swap_first h7) h121)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL690 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h130 (Seeds.swap_last h35) h143 (Seeds.swap_first h66))

theorem t10456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL734 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h130 h158 (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h159 => ctx.cL448 (r3984 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) (Seeds.swap_last h66) (Seeds.swap_first h83))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t10455 ctx m h0 h7 h15 h28 h35 h63 h66 h83 h121 h130 h161)

theorem t10457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL143 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_last h63) (Seeds.swap_first h28) (Seeds.swap_first h15) (Seeds.swap_first h35))
    (fun h80 => ctx.cL859 m h0 h7 h28 h35 h80 h130)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => t10456 ctx m h0 h7 h15 h28 h35 h63 h66 h83 h121 h130)

theorem t10458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t10457 ctx m h0 h7 h15 h28 h35 h63 h66 h121 h130)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => ctx.cL200 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h130 (Seeds.swap_last h35) (Seeds.swap_first h7) (Seeds.swap_last h65))

theorem t10459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => t10453 ctx m h0 h7 h15 h28 h35 h66 h121 h129)
    (fun h130 => t10458 ctx m h0 h7 h15 h28 h35 h66 h121 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h121 : W121 m) : False :=
  t10459 ctx m h0 h7 h15 h28 h35 h66 h121

theorem t10460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => ctx.cL469 (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h120) h143 h15 (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL6 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL617 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h46) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h47 => ctx.cL867 m h0 h7 h15 h28 h47 h65 h120)

theorem t10461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.six7 (r272 m) (Seeds.swap_first h46) (Seeds.swap_first h120) (Seeds.swap_first h15) (Seeds.swap_last h0) (Seeds.swap_last h7) h66 h80)
    (fun h67 => ctx.cL650 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h46) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h28))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL246 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h65)) h69 (Seeds.swap_last h143))
    (fun h70 => ctx.cL6 (r1970 m) (Seeds.swap_last h70) (Seeds.swap_last h181) (Seeds.swap_last h97) (Seeds.swap_first h46))
    (fun h71 => Seeds.unit60 (r1393 m) h143 (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t10462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL93 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143))
    (fun h181 => t10461 ctx m h0 h7 h15 h28 h46 h65 h80 h97 h120 h143 h181)
    (fun h182 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL1036 m h0 h7 h28 h120 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t10463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => ctx.cL123 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h80) h42 (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_first h15) (Seeds.swap_last h143))
    (fun h43 => L1066 ctx (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) h43)
    (fun h44 => ctx.cL6 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t10462 ctx m h0 h7 h15 h28 h46 h65 h80 h97 h120 h143)
    (fun h47 => ctx.cL867 m h0 h7 h15 h28 h47 h65 h120)

theorem t10464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1071 (r126 m) h7 h0 (Seeds.swap_first h65) h96 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143))
    (fun h97 => t10463 ctx m h0 h7 h15 h28 h65 h80 h97 h120 h143)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL448 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143))
    (fun h101 => ctx.cL1021 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h65)) h28 h101)

theorem t10465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h82 : W82 m) (h120 : W120 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL420 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h67 => ctx.cL1058 (r1742 m) h180 (Seeds.swap_first h120) (Seeds.swap_first h67) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h68 => ctx.cL963 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit60 (r1393 m) h143 (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t10466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h82 : W82 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t10465 ctx m h0 h7 h15 h28 h65 h82 h120 h143 h180)
    (fun h181 => ctx.cL854 (r1884 m) (Seeds.swap_last h181) (Seeds.swap_last h82) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h0)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL1036 m h0 h7 h28 h120 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t10467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t10460 ctx m h0 h7 h15 h28 h65 h79 h120 h143)
    (fun h80 => t10464 ctx m h0 h7 h15 h28 h65 h80 h120 h143)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t10466 ctx m h0 h7 h15 h28 h65 h82 h120 h143)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem L1079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  t10467 ctx m h0 h7 h15 h28 h65 h120 h143

theorem t10468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1016 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cL359 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h69) (Seeds.swap_first h0) h26)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t10469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h101 : W101 m) : False :=
  branch26 m
    (fun h156 => t10468 ctx m h0 h16 h26 h35 h65 h69 h101 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL753 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h101 (Seeds.swap_last h158) (Seeds.swap_first h69))
    (fun h159 => ctx.cL650 (r24 m) (Seeds.swap_last h0) h26 h16 (Seeds.swap_first h69) h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem t10470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1212 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h69) (Seeds.swap_last h26) h65 (Seeds.swap_last h0))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1095 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last h98) h16 (Seeds.swap_first h69))
    (fun h99 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t10469 ctx m h0 h16 h26 h35 h45 h65 h69 h101)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1103 ctx, L1184 ctx, L1187 ctx, L1214 ctx, L1226 ctx, L1215 ctx, L1104 ctx, L1118 ctx, L1223 ctx, L1216 ctx, L1170 ctx, L1171 ctx, L1233 ctx, L1158 ctx, L1189 ctx, L1169 ctx, L1091 ctx, L1125 ctx, L1098 ctx, L1136 ctx, L1143 ctx, L1218 ctx, L1066 ctx, L1079 ctx, t10470 ctx⟩

end SevenDirections.Checked.B134
