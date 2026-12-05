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
import FourLabels42
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 138. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B137

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL9 : ∀ m : Model G, W0 m → W8 m → W128 m → W185 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL253 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W125 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL552 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W180 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL532 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W83 m → W125 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL326 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W101 m → W120 m → False
  cL390 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W182 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL458 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W63 m → W120 m → W160 m → False
  cL746 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL833 : ∀ m : Model G, W0 m → W7 m → W29 m → W122 m → W128 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL839 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W65 m → W124 m → False
  cL852 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W101 m → W125 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1193 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W180 m → False
  cL1200 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W138 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1081 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1179 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W160 m → False
  cL1205 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W121 m → False
  cL1133 : ∀ m : Model G, W0 m → W7 m → W34 m → W45 m → W142 m → False
  cL1123 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W185 m → False
  cL1211 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W161 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1068 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W141 m → False
  cL1188 : ∀ m : Model G, W0 m → W8 m → W34 m → W98 m → W141 m → False
  cL1178 : ∀ m : Model G, W0 m → W8 m → W46 m → W63 m → W82 m → False
  cL1111 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W81 m → W127 m → False
  cL1147 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W61 m → False
  cL1204 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W79 m → False
  cL1060 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W98 m → False
  cL1120 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W157 m → False
  cL1212 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → False
  cL1062 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W100 m → False
  cL1162 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W99 m → W130 m → False
  cL1197 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W125 m → W139 m → False
  cL1101 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W61 m → False
  cL1165 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W61 m → False
  cL1064 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W61 m → False
  cL1127 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → False
  cL1220 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W80 m → W183 m → False
  cL1069 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W138 m → False
  cL1157 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W125 m → W143 m → False
  cL1208 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W79 m → W124 m → False
  cL1085 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W65 m → W126 m → False
  cL1199 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W101 m → W126 m → False
  cL1126 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W126 m → W161 m → False
  cL1202 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W141 m → W160 m → False
  cL1124 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W47 m → W126 m → False
  cL1221 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W81 m → W123 m → False
  cL1076 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W61 m → W125 m → False
  cL1196 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W69 m → W130 m → False
  cL1156 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W129 m → W141 m → False
  cL1114 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W101 m → W125 m → False
  cL1190 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → W139 m → False
  cL1097 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W61 m → W70 m → False
  cL1203 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W61 m → W129 m → False
  cL1186 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W61 m → W159 m → False
  cL1192 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W83 m → False
  cL1183 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W139 m → False
  cL1182 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W142 m → False
  cL1088 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W156 m → False
  cL1164 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W183 m → False
  cL1092 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W65 m → W83 m → False
  cL1168 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W181 m → False
  cL1163 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W70 m → W120 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1176 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W160 m → False
  cL1166 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W101 m → W125 m → False
  cL1194 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W139 m → False
  cL1159 : ∀ m : Model G, W0 m → W7 m → W26 m → W130 m → W140 m → W185 m → False
  cL1195 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W83 m → W180 m → False
  cL1217 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W71 m → W159 m → False
  cL1175 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W82 m → W120 m → False
  cL1207 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W120 m → W158 m → False
  cL1172 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W83 m → False
  cL1209 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W43 m → W126 m → False
  cL1185 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W122 m → W142 m → False
  cL1210 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W124 m → W183 m → False
  cL1160 : ∀ m : Model G, W0 m → W7 m → W29 m → W130 m → W141 m → W160 m → False
  cL1219 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W83 m → W127 m → False
  cL1144 : ∀ m : Model G, W0 m → W7 m → W43 m → W126 m → W139 m → W180 m → False
  cL1090 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W66 m → False
  cL1121 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W125 m → False
  cL1213 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W79 m → False
  cL1113 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W126 m → W141 m → False
  cL1108 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W61 m → W66 m → False
  cL1103 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W65 m → W141 m → False
  cL1184 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W79 m → W100 m → False
  cL1187 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W125 m → W130 m → False
  cL1214 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W67 m → W79 m → False
  cL1215 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W46 m → W120 m → False
  cL1104 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W98 m → False
  cL1118 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W99 m → False
  cL1223 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W141 m → False
  cL1216 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W160 m → False
  cL1170 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W122 m → W129 m → False
  cL1171 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W122 m → W130 m → False
  cL1158 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W42 m → W79 m → W141 m → False
  cL1189 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W47 m → W66 m → W81 m → False
  cL1169 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W81 m → W185 m → False
  cL1091 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W82 m → W98 m → False
  cL1125 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → W141 m → False
  cL1218 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W98 m → W157 m → False
  cL1201 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W184 m → False
  cL1167 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W79 m → W141 m → False
  cL1180 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W61 m → W69 m → False
  cL1149 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W61 m → W120 m → False
  cL1206 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W127 m → W139 m → False
  cL1181 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W125 m → W126 m → False
  cL1173 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W100 m → W141 m → False
  cL1191 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W61 m → W83 m → W125 m → False
  cL1161 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W131 m → W140 m → W185 m → False
  cL1177 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W65 m → W67 m → W120 m → False
  cL1174 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W80 m → W120 m → False
  cL1109 : ∀ m : Model G, W0 m → W7 m → W31 m → W121 m → W130 m → W141 m → W158 m → False
  cL1105 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W79 m → W98 m → False
  ct10532 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W104 m → W120 m → False
  ct10599 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W79 m → W100 m → W120 m → False
  ct10613 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W81 m → W100 m → W120 m → False
  ct10618 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W45 m → W61 m → W69 m → W83 m → W100 m → W120 m → W130 m → W140 m → W183 m → False
  ct10621 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W45 m → W61 m → W69 m → W83 m → W100 m → W120 m → W130 m → W141 m → W183 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct10676 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W100 m → W120 m → False
  ct10702 : ∀ m : Model G, W0 m → W7 m → W26 m → W31 m → W61 m → W66 m → W101 m → W120 m → False
  ct10704 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W61 m → W69 m → W82 m → W104 m → W120 m → W139 m → False
  ct10707 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W42 m → W61 m → W69 m → W101 m → W106 m → W120 m → W130 m → W160 m → False
  ct10708 : ∀ m : Model G, W0 m → W26 m → W31 m → W42 m → W101 m → W107 m → W160 m → False

theorem t10622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r897 m) (Seeds.swap_last h120) h139 h130 (Seeds.swap_first h183))
    (fun h140 => ctx.ct10618 m h0 h7 h14 h26 h31 h45 h61 h69 h83 h100 h120 h130 h140 h183)
    (fun h141 => ctx.ct10621 m h0 h7 h14 h26 h31 h45 h61 h69 h83 h100 h120 h130 h141 h183)
    (fun h142 => ctx.cL1 (r1953 m) h130 h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t10623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h74 : W74 m) (h83 : W83 m) (h100 : W100 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1069 (r2193 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h74) h100 h183 h90)
    (fun h91 => ctx.cL1 (r509 m) (Seeds.swap_last h14) h91)
    (fun h92 => ctx.cL1 (r635 m) h74 h92)
    (fun h93 => ctx.cL1156 (r3858 m) (Seeds.swap_first h93) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h69) (Seeds.swap_first h34) h74 h0)
    (fun h94 => ctx.cL390 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h94) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h74))
    (fun h95 => ctx.cL1157 (r2193 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h74) h100 h83 h95)

theorem t10624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h22 : W22 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h76 : W76 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1158 (r258 m) h37 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h76) h61 h7 h120)
    (fun h38 => ctx.cL1159 (r4327 m) (Seeds.swap_first h38) (Seeds.swap_first h22) (Seeds.swap_first h76) h34 h14 h130)
    (fun h39 => ctx.cL1160 (r3601 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h69) h22 h39 h76)
    (fun h40 => ctx.cL1 (r1321 m) h22 h40)
    (fun h41 => ctx.cL1161 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h41) h22 h76)

theorem t10625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h76 : W76 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1147 (r127 m) h7 h0 (Seeds.swap_last h20) h61 h76 h26)
    (fun h21 => ctx.cL1064 (r127 m) h7 h0 (Seeds.swap_first h21) h61 h76 h26)
    (fun h22 => t10624 ctx m h0 h7 h14 h22 h26 h34 h61 h69 h76 h120 h130)
    (fun h23 => ctx.cL1 (r2041 m) h23 h76)

theorem t10626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h77 : W77 m) (h120 : W120 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1162 (r370 m) h26 h48 (Seeds.swap_last h7) (Seeds.swap_last h61) h77 (Seeds.swap_last h120))
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL547 (r1 m) h0 h7 h26 h50 h77)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL1163 (r127 m) h7 h0 h61 h77 h52 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h53 => ctx.cL280 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h53 h77)

theorem t10627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch12 m
    (fun h72 => ctx.cL253 (r2193 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h72 h100 h183 h83)
    (fun h73 => ctx.cL1 (r275 m) h61 h73)
    (fun h74 => t10623 ctx m h0 h14 h34 h61 h69 h74 h83 h100 h130 h183)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => t10625 ctx m h0 h7 h14 h26 h34 h61 h69 h76 h120 h130)
    (fun h77 => t10626 ctx m h0 h7 h26 h45 h61 h77 h120)

theorem t10628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t10622 ctx m h0 h7 h14 h26 h31 h45 h61 h69 h83 h100 h120 h130 h183)
    (fun h32 => ctx.cL329 (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h156 h32)
    (fun h33 => ctx.cL20 (r2653 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => t10627 ctx m h0 h7 h14 h26 h34 h45 h61 h69 h83 h100 h120 h130 h183)
    (fun h35 => ctx.cL1 (r2643 m) h35 h100)

theorem t10629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL0 (r1023 m) h156 h120 (Seeds.swap_first h180))
    (fun h181 => ctx.cL1088 (r126 m) h7 h0 h61 h83 h26 h181)
    (fun h182 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h183 => t10628 ctx m h0 h7 h14 h26 h45 h61 h69 h83 h100 h120 h130 h156 h183)
    (fun h184 => ctx.cL20 (r4131 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h61))
    (fun h185 => ctx.cL1 (r3411 m) (Seeds.swap_last h83) h185)

theorem t10630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t10629 ctx m h0 h7 h14 h26 h45 h61 h69 h83 h100 h120 h130 h156)
    (fun h157 => ctx.cL1 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h157))
    (fun h158 => ctx.cL0 (r1593 m) (Seeds.swap_first h120) h130 h158)
    (fun h159 => ctx.cL1164 (r126 m) h7 h0 h61 h83 h26 (Seeds.swap_first h159))
    (fun h160 => ctx.cL1 (r2713 m) (Seeds.swap_last h100) (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r1593 m) (Seeds.swap_first h120) h130 h161)

theorem t10631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1144 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h83 (Seeds.swap_last h0) h14 (Seeds.swap_last h127))
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => ctx.cL1 (r1753 m) (Seeds.swap_last h69) (Seeds.swap_last h129))
    (fun h130 => t10630 ctx m h0 h7 h14 h26 h45 h61 h69 h83 h100 h120 h130)
    (fun h131 => ctx.cL20 (r3 m) h0 h14 h131)

theorem t10632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => ctx.cL715 (r158 m) h66 h61 h0 (Seeds.swap_first h83) (Seeds.swap_last h14) (Seeds.swap_last h26))
    (fun h67 => ctx.cL1 (r273 m) h61 h67)
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => t10631 ctx m h0 h7 h14 h26 h45 h61 h69 h83 h100 h120)
    (fun h70 => ctx.cL1147 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h70 h26)
    (fun h71 => ctx.cL20 (r2193 m) (Seeds.swap_first h61) h71 h83)

theorem t10633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1108 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h83 h26 h42)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1 (r483 m) h14 h44)
    (fun h45 => t10632 ctx m h0 h7 h14 h26 h45 h61 h83 h100 h120)
    (fun h46 => ctx.cL1147 m h0 h7 h14 h26 h46 h61)
    (fun h47 => ctx.cL1 (r3361 m) h47 h83)

theorem t10634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h53 : W53 m) (h100 : W100 m) (h104 : W104 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL542 (r339 m) (Seeds.swap_last h37) h104 (Seeds.swap_last h26) (Seeds.swap_last h32) h100 h45)
    (fun h38 => ctx.cL0 (r2891 m) (Seeds.swap_first h26) h53 h38)
    (fun h39 => ctx.cL1170 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h53 (Seeds.swap_last h100) (Seeds.swap_last h104) h32 h39)
    (fun h40 => ctx.cL1171 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h53 (Seeds.swap_last h100) (Seeds.swap_last h104) h32 h40)
    (fun h41 => ctx.cL20 (r2891 m) (Seeds.swap_first h26) h53 h41)

theorem t10635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h61 : W61 m) (h100 : W100 m) (h104 : W104 m) (h120 : W120 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1121 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h104) (Seeds.swap_last h7) h48 (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h104))
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL1122 (r1 m) h0 h7 h52 h104 h120)
    (fun h53 => t10634 ctx m h0 h26 h32 h45 h53 h100 h104)

theorem t10636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h48 : W48 m) (h66 : W66 m) (h100 : W100 m) (h106 : W106 m) (h127 : W127 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL1092 (r69 m) h48 h26 h37 h32 (Seeds.swap_first h106) h100)
    (fun h38 => ctx.cL833 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h100) h32 h38)
    (fun h39 => ctx.cL1172 (r69 m) h48 h26 h39 h32 (Seeds.swap_first h106) h100)
    (fun h40 => ctx.cL68 (r1519 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h0 (Seeds.swap_first h127) (Seeds.swap_last h32) h40)
    (fun h41 => ctx.cL1 (r2763 m) h41 h106)

theorem t10637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h106 : W106 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch8 m
    (fun h48 => t10636 ctx m h0 h17 h26 h32 h45 h48 h66 h100 h106 h127)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL326 (r127 m) h7 h0 h61 h50 h106 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL360 (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last h52) (Seeds.swap_last h106) h32)
    (fun h53 => ctx.cL1068 (r2218 m) (Seeds.swap_last (Seeds.swap_first h61)) h106 (Seeds.swap_last h0) (Seeds.swap_first h120) h53)

theorem t10638 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h107 : W107 m) (h180 : W180 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL1173 (r525 m) h91 (Seeds.swap_last h66) (Seeds.swap_first h83) (Seeds.swap_first h100) h61 (Seeds.swap_first h107) (Seeds.swap_last h180))
    (fun h92 => ctx.cL1174 (r273 m) h61 h66 h100 h107 h83 h92 (Seeds.swap_first h180))
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1175 (r273 m) h61 h66 h100 h107 h94 (Seeds.swap_first h180))
    (fun h95 => ctx.cL18 (r4091 m) (Seeds.swap_first h83) h95 h107)

theorem t10639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r299 m) (Seeds.swap_last h61) h102)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => t10635 ctx m h0 h7 h26 h32 h45 h61 h100 h104 h120)
    (fun h105 => ctx.cL253 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h105) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h106 => t10637 ctx m h0 h7 h17 h26 h32 h45 h61 h66 h100 h106 h120 h127)
    (fun h107 => t10638 ctx m h17 h61 h66 h83 h100 h107 h180)

theorem t10640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h37 : W37 m) (h61 : W61 m) (h66 : W66 m) (h104 : W104 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1060 (r1 m) h0 h7 h20 h26 h61 h104)
    (fun h21 => ctx.cL70 (r262 m) h37 (Seeds.swap_last h32) h66 h21 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h22 => ctx.cL1176 (r338 m) (Seeds.swap_last h37) h104 (Seeds.swap_last h26) (Seeds.swap_first h22) h7 h120)
    (fun h23 => ctx.cL715 (r28 m) (Seeds.swap_last h0) h37 h26 h23 h7 h104)

theorem t10641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h104 : W104 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => t10640 ctx m h0 h7 h26 h32 h37 h61 h66 h104 h120 h127)
    (fun h38 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h39 => ctx.cL18 (r3735 m) (Seeds.swap_first h46) (Seeds.swap_first h100) h39)
    (fun h40 => ctx.cL68 (r1519 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h0 (Seeds.swap_first h127) (Seeds.swap_last h32) h40)
    (fun h41 => ctx.cL1147 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h104 (Seeds.swap_last h0) h41 (Seeds.swap_last h7))

theorem t10642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h61 : W61 m) (h87 : W87 m) (h100 : W100 m) (h106 : W106 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1178 (r45 m) h36 h26 h46 h106 h100)
    (fun h37 => ctx.cL1179 (r2259 m) (Seeds.swap_last (Seeds.swap_first h37)) h106 (Seeds.swap_last h26) h100 h46)
    (fun h38 => ctx.cL1180 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h106 (Seeds.swap_last h0) (Seeds.swap_last h38) (Seeds.swap_last h7) (Seeds.swap_first h87))
    (fun h39 => ctx.cL18 (r3735 m) (Seeds.swap_first h46) (Seeds.swap_first h100) h39)
    (fun h40 => ctx.cL9 (r4693 m) (Seeds.swap_first h106) (Seeds.swap_last (Seeds.swap_first h40)) h100 h46)
    (fun h41 => ctx.cL1 (r2763 m) h41 h106)

theorem t10643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h106 : W106 m) (h180 : W180 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1177 (r273 m) h61 h66 h100 h106 h83 h85 (Seeds.swap_first h180))
    (fun h86 => ctx.cL0 (r2219 m) (Seeds.swap_last (Seeds.swap_first h61)) h106 (Seeds.swap_last h86))
    (fun h87 => t10642 ctx m h0 h7 h26 h46 h61 h87 h100 h106)
    (fun h88 => ctx.cL20 (r2219 m) (Seeds.swap_last (Seeds.swap_first h61)) h106 h88)
    (fun h89 => ctx.cL35 (r4089 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) h89 (Seeds.swap_last h106))

theorem t10644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r299 m) (Seeds.swap_last h61) h102)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => t10641 ctx m h0 h7 h17 h26 h32 h46 h61 h66 h100 h104 h120 h127)
    (fun h105 => ctx.cL253 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h105) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h106 => t10643 ctx m h0 h7 h26 h46 h61 h66 h83 h100 h106 h180)
    (fun h107 => t10638 ctx m h17 h61 h66 h83 h100 h107 h180)

theorem t10645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1105 (r62 m) h42 h26 h7 h32 (Seeds.swap_first h17) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h66))
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => t10639 ctx m h0 h7 h17 h26 h32 h45 h61 h66 h83 h100 h120 h127 h180)
    (fun h46 => t10644 ctx m h0 h7 h17 h26 h32 h46 h61 h66 h83 h100 h120 h127 h180)
    (fun h47 => ctx.cL0 (r2889 m) (Seeds.swap_first h26) h47 h32)

theorem t10646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t10645 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h127 h180)
    (fun h181 => ctx.cL1 (r1881 m) (Seeds.swap_last h141) (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r4161 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h120))
    (fun h183 => ctx.cL20 (r3201 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h183) h127)
    (fun h184 => ctx.cL1081 (r873 m) h120 h127 h141 h161 h184)
    (fun h185 => ctx.cL1 (r3441 m) (Seeds.swap_last h161) (Seeds.swap_last h185))

theorem t10647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1041 m) (Seeds.swap_last h127) (Seeds.swap_last h156))
    (fun h157 => ctx.cL20 (r3061 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3781 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r2361 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 h141)
    (fun h160 => ctx.cL20 (r3997 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t10646 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h127 h141 h161)

theorem t10648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1168 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h32) h17 (Seeds.swap_first h139))
    (fun h140 => ctx.cL1169 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h7) h17 (Seeds.swap_first h140))
    (fun h141 => t10647 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h127 h141)
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => ctx.cL1 (r3409 m) (Seeds.swap_last h83) (Seeds.swap_last h143))

theorem t10649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => t10648 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h127)
    (fun h67 => ctx.cL1 (r273 m) h61 h67)
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => ctx.cL1181 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h32) h83 (Seeds.swap_last h7))
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL20 (r2193 m) (Seeds.swap_first h61) h71 h83)

theorem t10650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1167 (r126 m) h7 h0 h17 h61 h83 h31 h127)
    (fun h32 => t10649 ctx m h0 h7 h17 h26 h32 h61 h83 h100 h120 h127)
    (fun h33 => ctx.cL1 (r1033 m) (Seeds.swap_last h33) (Seeds.swap_last h127))
    (fun h34 => ctx.cL552 (r1248 m) (Seeds.swap_last h34) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_first h61))
    (fun h35 => ctx.cL1 (r2643 m) h35 h100)

theorem t10651 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h48 : W48 m) (h83 : W83 m) (h100 : W100 m) (h106 : W106 m) (h141 : W141 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r113 m) (Seeds.swap_last h48) (Seeds.swap_last h54))
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL1185 (r3651 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h45) (Seeds.swap_last h56) (Seeds.swap_last h26) h106)
    (fun h57 => ctx.cL552 (r3199 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h48) (Seeds.swap_first h57))
    (fun h58 => ctx.cL573 (r1157 m) (Seeds.swap_last h45) (Seeds.swap_last h58) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h106)))
    (fun h59 => ctx.cL18 (r2656 m) h100 h106 h59)

theorem t10652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h106 : W106 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch8 m
    (fun h48 => t10651 ctx m h7 h26 h32 h45 h48 h83 h100 h106 h141)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL326 (r127 m) h7 h0 h61 h50 h106 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL360 (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last h52) (Seeds.swap_last h106) h32)
    (fun h53 => ctx.cL1068 (r2218 m) (Seeds.swap_last (Seeds.swap_first h61)) h106 (Seeds.swap_last h0) (Seeds.swap_first h120) h53)

theorem t10653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r299 m) (Seeds.swap_last h61) h102)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => t10635 ctx m h0 h7 h26 h32 h45 h61 h100 h104 h120)
    (fun h105 => ctx.cL253 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h105) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h106 => t10652 ctx m h0 h7 h26 h32 h45 h61 h83 h100 h106 h120 h141)
    (fun h107 => t10638 ctx m h17 h61 h66 h83 h100 h107 h180)

theorem t10654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h61 : W61 m) (h100 : W100 m) (h104 : W104 m) (h165 : W165 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL0 (r261 m) h37 (Seeds.swap_last h26) h165)
    (fun h38 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h39 => ctx.cL18 (r3735 m) (Seeds.swap_first h46) (Seeds.swap_first h100) h39)
    (fun h40 => ctx.cL1186 (r1 m) h0 h7 h26 h40 h61 h165)
    (fun h41 => ctx.cL1147 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h104 (Seeds.swap_last h0) h41 (Seeds.swap_last h7))

theorem t10655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h61 : W61 m) (h100 : W100 m) (h104 : W104 m) (h120 : W120 m) (h131 : W131 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch27 m
    (fun h162 => ctx.cL18 (r3795 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h100)) h162)
    (fun h163 => ctx.cL927 (r1839 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) h180 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h163))
    (fun h164 => ctx.cL20 (r413 m) (Seeds.swap_last h26) (Seeds.swap_last h104) (Seeds.swap_last h164))
    (fun h165 => t10654 ctx m h0 h7 h26 h46 h61 h100 h104 h165)
    (fun h166 => ctx.cL1187 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h104) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h120) (Seeds.swap_last h166))
    (fun h167 => ctx.cL0 (r413 m) (Seeds.swap_last h26) (Seeds.swap_last h104) (Seeds.swap_last h167))

theorem t10656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r299 m) (Seeds.swap_last h61) h102)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => t10655 ctx m h0 h7 h26 h46 h61 h100 h104 h120 h131 h141 h180)
    (fun h105 => ctx.cL253 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h105) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h106 => t10643 ctx m h0 h7 h26 h46 h61 h66 h83 h100 h106 h180)
    (fun h107 => t10638 ctx m h17 h61 h66 h83 h100 h107 h180)

theorem t10657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1105 (r62 m) h42 h26 h7 h32 (Seeds.swap_first h17) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h66))
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => t10653 ctx m h0 h7 h17 h26 h32 h45 h61 h66 h83 h100 h120 h141 h180)
    (fun h46 => t10656 ctx m h0 h7 h17 h26 h46 h61 h66 h83 h100 h120 h131 h141 h180)
    (fun h47 => ctx.cL0 (r2889 m) (Seeds.swap_first h26) h47 h32)

theorem t10658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t10657 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h131 h141 h180)
    (fun h181 => ctx.cL1 (r1881 m) (Seeds.swap_last h141) (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r4161 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h120))
    (fun h183 => ctx.cL1188 (r168 m) (Seeds.swap_last h7) h61 h17 h32 (Seeds.swap_first h183))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3441 m) (Seeds.swap_last h161) (Seeds.swap_last h185))

theorem t10659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r3973 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26))
    (fun h157 => ctx.cL20 (r3061 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3781 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r2673 m) h131 (Seeds.swap_last h159) (Seeds.swap_last h141))
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => t10658 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h131 h141 h161)

theorem t10660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1168 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h32) h17 (Seeds.swap_first h139))
    (fun h140 => ctx.cL1169 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h7) h17 (Seeds.swap_first h140))
    (fun h141 => t10659 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h131 h141)
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => ctx.cL1 (r3409 m) (Seeds.swap_last h83) (Seeds.swap_last h143))

theorem t10661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1184 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h61 h7 (Seeds.swap_first h83))
    (fun h32 => t10660 ctx m h0 h7 h17 h26 h32 h61 h66 h83 h100 h120 h131)
    (fun h33 => ctx.cL1081 (r973 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last (Seeds.swap_first h17)) h66)
    (fun h34 => ctx.cL1189 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h34) (Seeds.swap_last h7) h17)
    (fun h35 => ctx.cL1 (r2643 m) h35 h100)

theorem t10662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h31 : W31 m) (h69 : W69 m) (h74 : W74 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h21 => ctx.cL1190 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h31 h74 h69)
    (fun h22 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h23 => ctx.cL1172 (r253 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h74) (Seeds.swap_first h17) h23)

theorem t10663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h76 : W76 m) (h120 : W120 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1191 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h50) (Seeds.swap_last h0) h76 (Seeds.swap_last h120))
    (fun h51 => ctx.cL1126 (r2890 m) (Seeds.swap_first h26) (Seeds.swap_first h51) (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_last h0) (Seeds.swap_first h76))
    (fun h52 => ctx.cL1192 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) h52 (Seeds.swap_last h0) h76)
    (fun h53 => ctx.cL1163 (r1 m) h0 h7 h26 h53 h76 h120)

theorem t10664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h77 : W77 m) (h100 : W100 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1193 (r1 m) h0 h7 h26 h77 h186)
    (fun h187 => ctx.cL1194 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) h77 (Seeds.swap_last h120) (Seeds.swap_first h187))
    (fun h188 => ctx.cL1147 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_first h61) (Seeds.swap_last h77) h183 h188 h100)
    (fun h189 => ctx.cL1 (r2585 m) h183 h189)
    (fun h190 => ctx.cL1 (r2811 m) (Seeds.swap_last h77) h190)
    (fun h191 => ctx.cL973 (r871 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h26) h191 (Seeds.swap_last h77))

theorem t10665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h183 : W183 m) : False :=
  branch12 m
    (fun h72 => ctx.cL253 (r2193 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h72 h100 h183 h83)
    (fun h73 => ctx.cL1 (r275 m) h61 h73)
    (fun h74 => t10662 ctx m h0 h7 h17 h31 h69 h74)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => t10663 ctx m h0 h7 h26 h42 h61 h76 h120)
    (fun h77 => t10664 ctx m h0 h7 h26 h61 h69 h77 h100 h120 h183)

theorem t10666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h74 : W74 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h21 => ctx.cL1195 (r2695 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h74) (Seeds.swap_first h21))
    (fun h22 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h23 => ctx.cL1149 (r127 m) h7 h0 h23 h61 h74 h26 (Seeds.swap_last (Seeds.swap_first h120)))

theorem t10667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h76 : W76 m) (h100 : W100 m) (h131 : W131 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1196 (r29 m) (Seeds.swap_last h0) h37 h34 h76 (Seeds.swap_first h69) h131)
    (fun h38 => ctx.cL1097 (r1 m) h0 h7 h26 h38 h61 h76)
    (fun h39 => ctx.cL1197 (r979 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h131 (Seeds.swap_last (Seeds.swap_first h76)) (Seeds.swap_first h69))
    (fun h40 => ctx.cL20 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h40 h76)
    (fun h41 => ctx.cL1198 (r63 m) h42 h26 h34 h41 (Seeds.swap_first h100))

theorem t10668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h183 : W183 m) : False :=
  branch12 m
    (fun h72 => ctx.cL253 (r2193 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h72 h100 h183 h83)
    (fun h73 => ctx.cL1 (r275 m) h61 h73)
    (fun h74 => t10666 ctx m h0 h7 h26 h34 h61 h69 h74 h120 h131)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => t10667 ctx m h0 h7 h26 h34 h42 h61 h69 h76 h100 h131)
    (fun h77 => t10664 ctx m h0 h7 h26 h61 h69 h77 h100 h120 h183)

theorem t10669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => t10665 ctx m h0 h7 h17 h26 h31 h42 h61 h69 h83 h100 h120 h183)
    (fun h32 => ctx.cL20 (r3061 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => ctx.cL20 (r1921 m) h17 (Seeds.swap_last h69) (Seeds.swap_last h33))
    (fun h34 => t10668 ctx m h0 h7 h26 h34 h42 h61 h69 h83 h100 h120 h131 h183)
    (fun h35 => ctx.cL1 (r2643 m) h35 h100)

theorem t10670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1755 m) (Seeds.swap_last h69) (Seeds.swap_last h180))
    (fun h181 => ctx.cL0 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_first h181))
    (fun h182 => ctx.cL20 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => t10669 ctx m h0 h7 h17 h26 h42 h61 h69 h83 h100 h120 h131 h157 h183)
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3411 m) (Seeds.swap_last h83) h185)

theorem t10671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2713 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h157 => t10670 ctx m h0 h7 h17 h26 h42 h61 h69 h83 h100 h120 h131 h157)
    (fun h158 => ctx.cL1199 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h158) (Seeds.swap_last h7))
    (fun h159 => ctx.cL1200 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) h17 h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL1201 (r126 m) h7 h0 h17 h61 h83 h42 h161)

theorem t10672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => t10671 ctx m h0 h7 h17 h26 h42 h61 h69 h83 h100 h120 h131)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL0 (r1449 m) (Seeds.swap_first h7) h17 h44)
    (fun h45 => ctx.cL1202 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h26) h17 (Seeds.swap_first h45))
    (fun h46 => ctx.cL1126 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h7) (Seeds.swap_first h46))
    (fun h47 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t10673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t10661 ctx m h0 h7 h17 h26 h61 h66 h83 h100 h120 h131)
    (fun h67 => ctx.cL1 (r273 m) h61 h67)
    (fun h68 => ctx.cL20 (r4015 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => t10672 ctx m h0 h7 h17 h26 h61 h69 h83 h100 h120 h131)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL20 (r2193 m) (Seeds.swap_first h61) h71 h83)

theorem t10674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => t10650 ctx m h0 h7 h17 h26 h61 h83 h100 h120 h127)
    (fun h128 => ctx.cL1182 (r126 m) h7 h0 h61 h83 h26 h128)
    (fun h129 => ctx.cL1183 (r126 m) h7 h0 h61 h83 h26 h129)
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => t10673 ctx m h0 h7 h17 h26 h61 h83 h100 h120 h131)

theorem t10675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => t10633 ctx m h0 h7 h14 h26 h61 h83 h100 h120)
    (fun h15 => ctx.cL1165 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h83 h26)
    (fun h16 => ctx.cL1166 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) h83 h16 (Seeds.swap_first h120))
    (fun h17 => t10674 ctx m h0 h7 h17 h26 h61 h83 h100 h120)

theorem t10676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.ct10599 m h0 h7 h26 h61 h79 h100 h120)
    (fun h80 => ctx.cL0 (r2217 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 (Seeds.swap_last h80))
    (fun h81 => ctx.ct10613 m h0 h7 h26 h61 h81 h100 h120)
    (fun h82 => ctx.cL20 (r2217 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => t10675 ctx m h0 h7 h26 h61 h83 h100 h120)

theorem t10677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h38 : W38 m) (h54 : W54 m) (h66 : W66 m) (h101 : W101 m) (h106 : W106 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r317 m) (Seeds.swap_last h31) h108)
    (fun h109 => ctx.cL1204 (r546 m) h109 (Seeds.swap_last h31) (Seeds.swap_last h66) h54 h15 (Seeds.swap_last h0))
    (fun h110 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h111 => ctx.cL1205 (r2237 m) (Seeds.swap_last (Seeds.swap_first h31)) h111 (Seeds.swap_last h26) h106 h54)
    (fun h112 => ctx.cL1 (r2777 m) h106 h112)
    (fun h113 => ctx.cL20 (r4697 m) (Seeds.swap_first h106) (Seeds.swap_last (Seeds.swap_first h113)) (Seeds.swap_last h101))

theorem t10678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h38 : W38 m) (h44 : W44 m) (h66 : W66 m) (h101 : W101 m) (h106 : W106 m) (h157 : W157 m) : False :=
  branch9 m
    (fun h54 => t10677 ctx m h0 h15 h26 h31 h38 h54 h66 h101 h106)
    (fun h55 => ctx.cL1 (r497 m) h44 h55)
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL1206 (r3617 m) (Seeds.swap_first h44) (Seeds.swap_first h57) (Seeds.swap_last h31) (Seeds.swap_first h101) (Seeds.swap_last h157) h26 h38)
    (fun h58 => ctx.cL1207 (r3675 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h101) (Seeds.swap_last h31) (Seeds.swap_last h58) h26 h38)
    (fun h59 => ctx.cL1083 (r27 m) (Seeds.swap_last h0) h31 h38 h15 h59)

theorem t10679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h40 : W40 m) (h44 : W44 m) (h101 : W101 m) (h106 : W106 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r317 m) (Seeds.swap_last h31) h108)
    (fun h109 => ctx.cL1208 (r27 m) (Seeds.swap_last h0) h31 h40 h15 h109 h131)
    (fun h110 => ctx.cL458 (r3675 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h101) (Seeds.swap_last h31) (Seeds.swap_last h110) (Seeds.swap_last (Seeds.swap_first h157)) h26 h40)
    (fun h111 => ctx.cL1209 (r2237 m) (Seeds.swap_last (Seeds.swap_first h31)) h111 (Seeds.swap_last h40) (Seeds.swap_last h26) h106 h44)
    (fun h112 => ctx.cL1 (r2777 m) h106 h112)
    (fun h113 => ctx.cL20 (r4697 m) (Seeds.swap_first h106) (Seeds.swap_last (Seeds.swap_first h113)) (Seeds.swap_last h101))

theorem t10680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h106 : W106 m) (h120 : W120 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t10678 ctx m h0 h15 h26 h31 h38 h44 h66 h101 h106 h157)
    (fun h39 => ctx.cL1076 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h106 (Seeds.swap_first h39) (Seeds.swap_last h7) (Seeds.swap_first h120))
    (fun h40 => t10679 ctx m h0 h15 h26 h31 h40 h44 h101 h106 h131 h157)
    (fun h41 => ctx.cL1 (r2763 m) h41 h106)

theorem t10681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h107 : W107 m) (h120 : W120 m) (h180 : W180 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL1 (r275 m) h61 h73)
    (fun h74 => ctx.cL326 (r1 m) h0 h7 h26 h74 h107 h120)
    (fun h75 => ctx.cL1210 (r3375 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h180) h107 (Seeds.swap_last h66) (Seeds.swap_first h75))
    (fun h76 => ctx.cL36 (r1481 m) (Seeds.swap_first h66) h76 (Seeds.swap_first h101) (Seeds.swap_first h107))
    (fun h77 => ctx.cL1211 (r2961 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 h107 (Seeds.swap_last h66) h77)

theorem t10682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r299 m) (Seeds.swap_last h61) h102)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.ct10532 m h0 h7 h15 h26 h61 h104 h120)
    (fun h105 => ctx.cL253 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h105) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h106 => t10680 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h101 h106 h120 h131 h157)
    (fun h107 => t10681 ctx m h0 h7 h26 h61 h66 h79 h101 h107 h120 h180)

theorem t10683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => t10682 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h79 h101 h120 h131 h157 h180)
    (fun h181 => ctx.cL0 (r1143 m) h157 (Seeds.swap_last h120) (Seeds.swap_first h181))
    (fun h182 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h183 => ctx.cL0 (r399 m) h79 (Seeds.swap_last h61) (Seeds.swap_first h183))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t10684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1203 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_last h0) (Seeds.swap_first h156))
    (fun h157 => t10683 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h79 h101 h120 h131 h142 h157)
    (fun h158 => ctx.cL0 (r1617 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h158))
    (fun h159 => ctx.cL0 (r255 m) h31 (Seeds.swap_last h26) h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL20 (r255 m) h31 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t10685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL329 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h44)
    (fun h140 => ctx.cL20 (r3799 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1837 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t10684 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h79 h101 h120 h131 h142)
    (fun h143 => ctx.cL20 (r4111 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t10686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL280 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h61 h127)
    (fun h128 => ctx.cL20 (r157 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL20 (r1633 m) (Seeds.swap_last (Seeds.swap_first h15)) h129 h31)
    (fun h130 => ctx.cL746 (r253 m) h31 (Seeds.swap_last h0) h66 h15 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => t10685 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h79 h101 h120 h131)

theorem t10687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => t10686 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h79 h101 h120)
    (fun h80 => ctx.cL1 (r553 m) (Seeds.swap_last h44) (Seeds.swap_last h80))
    (fun h81 => ctx.cL1133 (r722 m) (Seeds.swap_first h0) h15 h26 h44 h81)
    (fun h82 => ctx.cL0 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last h44))
    (fun h83 => ctx.cL1 (r3369 m) h83 h101)

theorem t10688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1091 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_last h0) h15 h66)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => t10687 ctx m h0 h7 h15 h26 h31 h44 h61 h66 h101 h120)
    (fun h45 => ctx.cL1062 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h46 => ctx.cL1212 (r26 m) (Seeds.swap_last h0) h31 h26 h15 h7 h46)
    (fun h47 => ctx.cL1 (r3363 m) h47 h101)

theorem t10689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h80 : W80 m) (h93 : W93 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch25 m
    (fun h150 => ctx.cL478 (r3862 m) (Seeds.swap_first h93) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h150) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h151 => ctx.cL1 (r1229 m) (Seeds.swap_last h16) h151)
    (fun h152 => ctx.cL481 (r3862 m) (Seeds.swap_first h93) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h152)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h153 => ctx.cL1 (r1955 m) h130 h153)
    (fun h154 => ctx.cL839 (r3871 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h154) (Seeds.swap_first h93) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h155 => ctx.cL309 (r3937 m) (Seeds.swap_last (Seeds.swap_first h93)) (Seeds.swap_last h155) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h45) (Seeds.swap_first h7))

theorem t10690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h20 : W20 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h48 : W48 m) (h61 : W61 m) (h94 : W94 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL1217 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h20 h16 h130 h94)
    (fun h40 => ctx.cL1218 (r830 m) (Seeds.swap_last (Seeds.swap_first h48)) h40 h20 h26 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h120) (Seeds.swap_last h61))
    (fun h41 => ctx.cL1219 (r1097 m) h45 (Seeds.swap_first h48) h156 h31 (Seeds.swap_last (Seeds.swap_first h41)) h101)

theorem t10691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h20 : W20 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h80 : W80 m) (h94 : W94 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch8 m
    (fun h48 => t10690 ctx m h0 h16 h20 h26 h31 h45 h48 h61 h94 h101 h120 h130 h156)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1 (r603 m) h20 h50)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL1109 (r4323 m) (Seeds.swap_first h20) (Seeds.swap_first h52) (Seeds.swap_first h94) h7 h16 h45 h80)
    (fun h53 => ctx.cL311 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) h53 (Seeds.swap_last h20) (Seeds.swap_first h120))

theorem t10692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h26 : W26 m) (h31 : W31 m) (h39 : W39 m) (h61 : W61 m) (h94 : W94 m) (h120 : W120 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r875 m) h120 h132)
    (fun h133 => ctx.cL1 (r1057 m) (Seeds.swap_last h39) (Seeds.swap_last h133))
    (fun h134 => ctx.cL1111 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h16) h134 h31 h94)
    (fun h135 => ctx.cL0 (r1657 m) (Seeds.swap_last (Seeds.swap_first h21)) h135 (Seeds.swap_last h39))
    (fun h136 => ctx.cL1085 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h26 h7 h136 h61)
    (fun h137 => ctx.cL1220 (r979 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h31) h137 h16 (Seeds.swap_first h94))

theorem t10693 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h94 : W94 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL1101 (r1 m) h0 h7 h21 h26 h38 h61)
    (fun h39 => t10692 ctx m h0 h7 h16 h21 h26 h31 h39 h61 h94 h120)
    (fun h40 => ctx.cL1113 (r725 m) (Seeds.swap_first h0) h21 h16 h40 h31 h66 h94)
    (fun h41 => ctx.cL1114 (r253 m) h31 (Seeds.swap_last h0) h41 h21 h94 (Seeds.swap_last (Seeds.swap_first h130)))

theorem t10694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h94 : W94 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t10691 ctx m h0 h7 h16 h20 h26 h31 h45 h61 h80 h94 h101 h120 h130 h156)
    (fun h21 => t10693 ctx m h0 h7 h16 h21 h26 h31 h61 h66 h94 h120 h130)
    (fun h22 => ctx.cL20 (r4579 m) (Seeds.swap_first h94) (Seeds.swap_last (Seeds.swap_first h22)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h23 => ctx.cL1 (r2045 m) h23 h94)

theorem t10695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h95 : W95 m) (h101 : W101 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1221 (r810 m) (Seeds.swap_first h54) h16 h31 (Seeds.swap_first h0) (Seeds.swap_first h130) h95)
    (fun h55 => ctx.cL1222 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h101 h156 h31 h55)
    (fun h56 => ctx.cL852 (r27 m) (Seeds.swap_last h0) h31 h16 h56 h95 h130)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL0 (r1205 m) h16 (Seeds.swap_last h58) h95)
    (fun h59 => ctx.cL1 (r4201 m) h59 h95)

theorem t10696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL68 (r3391 m) h143 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h92))
    (fun h93 => t10689 ctx m h0 h7 h16 h31 h45 h80 h93 h130 h143)
    (fun h94 => t10694 ctx m h0 h7 h16 h26 h31 h45 h61 h66 h80 h94 h101 h120 h130 h156)
    (fun h95 => t10695 ctx m h0 h16 h26 h31 h45 h95 h101 h130 h156)

theorem t10697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t10696 ctx m h0 h7 h16 h26 h31 h45 h61 h66 h80 h101 h120 h130 h143 h156)
    (fun h157 => ctx.cL1 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h157))
    (fun h158 => ctx.cL0 (r1593 m) (Seeds.swap_first h120) h130 h158)
    (fun h159 => ctx.cL0 (r255 m) h31 (Seeds.swap_last h26) h159)
    (fun h160 => ctx.cL1223 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h61 h160)
    (fun h161 => ctx.cL20 (r1593 m) (Seeds.swap_first h120) h130 h161)

theorem t10698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1216 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h61 h141)
    (fun h142 => ctx.cL1 (r1953 m) h130 h142)
    (fun h143 => t10697 ctx m h0 h7 h16 h26 h31 h45 h61 h66 h80 h101 h120 h130 h143)

theorem t10699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r873 m) h120 h126)
    (fun h127 => ctx.cL1215 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h45 h127)
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => ctx.cL329 (r27 m) (Seeds.swap_last h0) h31 h16 (Seeds.swap_first h129))
    (fun h130 => t10698 ctx m h0 h7 h16 h26 h31 h45 h61 h66 h80 h101 h120 h130)
    (fun h131 => ctx.cL525 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h31 h16 h131)

theorem t10700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL1104 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h61 h79)
    (fun h80 => t10699 ctx m h0 h7 h16 h26 h31 h45 h61 h66 h80 h101 h120)
    (fun h81 => ctx.cL20 (r1203 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => ctx.cL1118 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h61 h82)
    (fun h83 => ctx.cL1 (r3369 m) h83 h101)

theorem t10701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1213 (r62 m) h42 h26 h7 h31 h16 (Seeds.swap_last h0) (Seeds.swap_last h61))
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1214 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h16 h44 h7)
    (fun h45 => t10700 ctx m h0 h7 h16 h26 h31 h45 h61 h66 h101 h120)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => ctx.cL1 (r3363 m) h47 h101)

theorem t10702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL1090 m h0 h7 h14 h26 h31 h61 h66)
    (fun h15 => t10688 ctx m h0 h7 h15 h26 h31 h61 h66 h101 h120)
    (fun h16 => t10701 ctx m h0 h7 h16 h26 h31 h61 h66 h101 h120)
    (fun h17 => ctx.cL1103 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h66 h61 (Seeds.swap_first h17) h120)

theorem t10703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h104 : W104 m) (h120 : W120 m) (h146 : W146 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1121 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h104 (Seeds.swap_last h0) h72 (Seeds.swap_last h7) (Seeds.swap_first h120))
    (fun h73 => ctx.cL1 (r275 m) h61 h73)
    (fun h74 => ctx.cL1 (r657 m) (Seeds.swap_last h74) h104)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL1122 (r127 m) h7 h0 h76 (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h77 => ctx.cL1123 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h77 (Seeds.swap_first h120) (Seeds.swap_last h146))

theorem t10704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h104 : W104 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r899 m) (Seeds.swap_last h120) h144)
    (fun h145 => ctx.cL1 (r1121 m) h139 h145)
    (fun h146 => t10703 ctx m h0 h7 h26 h61 h69 h104 h120 h146)
    (fun h147 => ctx.cL1120 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h104) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_first h147))
    (fun h148 => ctx.cL18 (r1492 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h148) (Seeds.swap_last h104))
    (fun h149 => ctx.cL753 (r85 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) h149)

theorem t10705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h38 : W38 m) (h61 : W61 m) (h69 : W69 m) (h106 : W106 m) (h130 : W130 m) : False :=
  branch12 m
    (fun h72 => ctx.cL673 (r27 m) (Seeds.swap_last h0) h31 h38 h14 h72 h130)
    (fun h73 => ctx.cL1 (r275 m) h61 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL1097 (r1 m) h0 h7 h26 h38 h61 h76)
    (fun h77 => ctx.cL1 (r2769 m) h77 h106)

theorem t10706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h51 : W51 m) (h61 : W61 m) (h69 : W69 m) (h101 : W101 m) (h106 : W106 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1125 (r47 m) h36 h31 h26 h51 (Seeds.swap_last h42) h106 h160)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t10705 ctx m h0 h7 h14 h26 h31 h38 h61 h69 h106 h130)
    (fun h39 => ctx.cL20 (r2773 m) h106 (Seeds.swap_last (Seeds.swap_first h39)) (Seeds.swap_last (Seeds.swap_first h51)))
    (fun h40 => ctx.cL1127 (r63 m) h42 h26 h51 h31 h40 h101)
    (fun h41 => ctx.cL1 (r2763 m) h41 h106)

theorem t10707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h101 : W101 m) (h106 : W106 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL326 (r127 m) h7 h0 h61 h50 h106 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h51 => t10706 ctx m h0 h7 h14 h26 h31 h42 h51 h61 h69 h101 h106 h130 h160)
    (fun h52 => ctx.cL532 (r63 m) h42 h26 h52 h101 h106 (Seeds.swap_first h160))
    (fun h53 => ctx.cL1068 (r2218 m) (Seeds.swap_last (Seeds.swap_first h61)) h106 (Seeds.swap_last h0) (Seeds.swap_first h120) h53)

theorem t10708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h101 : W101 m) (h107 : W107 m) (h160 : W160 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL0 (r2933 m) (Seeds.swap_last (Seeds.swap_first h26)) h107 (Seeds.swap_last h38))
    (fun h39 => ctx.cL1124 (r2177 m) (Seeds.swap_first h31) (Seeds.swap_first h39) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h107)) (Seeds.swap_last h42))
    (fun h40 => ctx.cL20 (r2933 m) (Seeds.swap_last (Seeds.swap_first h26)) h107 h40)
    (fun h41 => ctx.cL258 (r63 m) h42 h26 h31 h41 h107 (Seeds.swap_first h160))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t10676 ctx, t10702 ctx, t10704 ctx, t10707 ctx, t10708 ctx⟩

end SevenDirections.Checked.B137
