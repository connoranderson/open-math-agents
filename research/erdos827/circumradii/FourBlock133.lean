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

/-! Conditional deductions for the seven-point chord proof, block 134. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B133

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL257 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W125 m → W141 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL504 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W79 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL551 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W101 m → W138 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL370 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W121 m → False
  cL636 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W127 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL403 : ∀ m : Model G, W0 m → W8 m → W32 m → W65 m → W101 m → W126 m → False
  cL515 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W156 m → False
  cL436 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W157 m → False
  cL692 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W121 m → W141 m → False
  cL521 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W46 m → W139 m → False
  cL635 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W96 m → W129 m → False
  cL509 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W120 m → W143 m → False
  cL512 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W69 m → W100 m → W121 m → False
  cL640 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W120 m → W128 m → W143 m → False
  cL691 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W46 m → W66 m → W83 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL821 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W142 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL954 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W180 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL817 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W71 m → W127 m → False
  cL809 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W126 m → W184 m → False
  cL843 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W139 m → W160 m → False
  cL925 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W67 m → W79 m → False
  cL928 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W121 m → W142 m → False
  cL772 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W161 m → False
  cL1035 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W101 m → W156 m → False
  cL1004 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W138 m → W158 m → False
  cL1033 : ∀ m : Model G, W0 m → W7 m → W28 m → W98 m → W125 m → W141 m → False
  cL1036 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W143 m → W184 m → False
  cL1052 : ∀ m : Model G, W0 m → W7 m → W122 m → W127 m → W142 m → W180 m → False
  cL903 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W69 m → W127 m → False
  cL941 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W130 m → W139 m → W159 m → False
  cL854 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W43 m → W101 m → False
  cL975 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W31 m → W64 m → W143 m → False
  cL902 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W122 m → W129 m → W142 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1089 : ∀ m : Model G, W0 m → W7 m → W26 m → W99 m → W130 m → False
  cL1188 : ∀ m : Model G, W0 m → W8 m → W34 m → W98 m → W141 m → False
  cL1145 : ∀ m : Model G, W0 m → W8 m → W44 m → W99 m → W121 m → False
  cL1147 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W61 m → False
  cL1204 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W79 m → False
  cL1060 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W98 m → False
  cL1137 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W69 m → False
  cL1236 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W121 m → False
  cL1064 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W61 m → False
  cL1078 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W131 m → False
  cL1085 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W65 m → W126 m → False
  cL1140 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W139 m → W182 m → False
  cL1088 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W156 m → False
  cL1168 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W181 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1131 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W81 m → W100 m → False
  cL1232 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W98 m → W157 m → False
  cL1207 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W120 m → W158 m → False
  ct10333 : ∀ m : Model G, W0 m → W7 m → W29 m → W61 m → W97 m → W120 m → W131 m → W139 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1071 : ∀ m : Model G, W0 m → W7 m → W29 m → W97 m → W120 m → W131 m → False
  cL1160 : ∀ m : Model G, W0 m → W7 m → W29 m → W130 m → W141 m → W160 m → False
  cL1219 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W83 m → W127 m → False
  cL1144 : ∀ m : Model G, W0 m → W7 m → W43 m → W126 m → W139 m → W180 m → False
  cL1129 : ∀ m : Model G, W0 m → W7 m → W121 m → W138 m → W160 m → W182 m → False
  cL1074 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W100 m → W120 m → False
  cL1138 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W98 m → False
  cL1139 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W100 m → False
  cL1090 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W66 m → False
  cL1119 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W79 m → False
  cL1061 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W99 m → False
  cL1121 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W125 m → False
  cL1224 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W61 m → W127 m → False
  cL1213 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W79 m → False
  cL1113 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W126 m → W141 m → False
  cL1128 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W66 m → W141 m → False
  cL1231 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W45 m → W156 m → False
  cL1108 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W61 m → W66 m → False
  cL1225 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W61 m → W140 m → False

theorem t10334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => ctx.cL635 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_last h131) (Seeds.swap_first h0) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h70 => ctx.cL636 (r126 m) h7 h0 h61 h70 (Seeds.swap_first h29) h141)
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.ct10333 m h0 h7 h29 h61 h97 h120 h131 h139)
    (fun h140 => ctx.cL270 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h97) h120 (Seeds.swap_last h7) (Seeds.swap_last h140))
    (fun h141 => t10334 ctx m h0 h7 h29 h61 h97 h120 h131 h141)
    (fun h142 => ctx.cL640 (r126 m) h7 h0 h61 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h142 (Seeds.swap_last h131))
    (fun h143 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t10336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL521 (r2366 m) (Seeds.swap_last (Seeds.swap_first h156)) h131 (Seeds.swap_first h31) h120 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h15))
    (fun h32 => ctx.cL975 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) h120 (Seeds.swap_last (Seeds.swap_first h32)) h131 (Seeds.swap_first h97) h7)
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL854 (r1044 m) (Seeds.swap_last h156) (Seeds.swap_last h34) h131 (Seeds.swap_last h29) h120 (Seeds.swap_last (Seeds.swap_first h0)) h7)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t10337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL573 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h67 => ctx.cL229 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) (Seeds.swap_last h29) h158 h67)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => t10336 ctx m h0 h7 h15 h29 h63 h97 h120 h131 h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => t10337 ctx m h0 h15 h29 h63 h97 h120 h131 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL1036 (r126 m) h7 h0 h63 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h131) h161)

theorem t10339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h42 : W42 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL573 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h67 => Seeds.unit66 (r1615 m) (Seeds.swap_first h67) (Seeds.swap_first h42) (Seeds.swap_last h158) (Seeds.swap_last h131))
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h42 : W42 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit52 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_first h97) (Seeds.swap_first h42))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => t10339 ctx m h0 h42 h63 h97 h120 h131 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL1036 (r126 m) h7 h0 h63 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h131) h161)

theorem t10341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h44 : W44 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL809 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h143 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t10342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => t10340 ctx m h0 h7 h29 h42 h63 h97 h120 h131)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => t10341 ctx m h0 h7 h16 h29 h44 h120 h131)
    (fun h45 => ctx.cL1058 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_first h131) h7 (Seeds.swap_last h97))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t10343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => t10338 ctx m h0 h7 h15 h29 h63 h97 h120 h131)
    (fun h16 => t10342 ctx m h0 h7 h16 h29 h63 h97 h120 h131)
    (fun h17 => ctx.cL327 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h63)) h120 h131 (Seeds.swap_last h7) h17)

theorem t10344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h16 => ctx.cL941 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h17 => ctx.cL509 (r126 m) h7 h0 h17 h64 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h131))

theorem t10345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => t10344 ctx m h0 h7 h29 h64 h69 h97 h120 h131 h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => ctx.cL772 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last h131) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit66 (r483 m) h64 (Seeds.swap_first h161) (Seeds.swap_first h131) h69)

theorem t10346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h64 : W64 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r1814 m) h64 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => ctx.cL512 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0 h67 (Seeds.swap_last h131) (Seeds.swap_first h29))
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => t10345 ctx m h0 h7 h29 h64 h69 h97 h120 h131)
    (fun h70 => ctx.cL20 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t10335 ctx m h0 h7 h29 h61 h97 h120 h131)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t10343 ctx m h0 h7 h29 h63 h97 h120 h131)
    (fun h64 => t10346 ctx m h0 h7 h29 h64 h97 h120 h131)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) : False :=
  t10347 ctx m h0 h7 h29 h97 h120 h131

theorem t10348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL881 (r126 m) h7 h0 h61 h141 h160)
    (fun h62 => ctx.cK55 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h63 => ctx.cL333 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => ctx.cL753 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last h160))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t10349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL881 (r126 m) h7 h0 h61 h141 h160)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL333 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => ctx.cK74 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h121)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t10350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => t10348 ctx m h0 h7 h29 h120 h130 h141 h160)
    (fun h121 => t10349 ctx m h0 h7 h29 h121 h130 h141 h160)
    (fun h122 => ctx.cL928 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h160)) h130 (Seeds.swap_first h0))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L1160 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) : False :=
  t10350 ctx m h0 h7 h29 h130 h141 h160

theorem t10351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h62 : W62 m) (h70 : W70 m) (h83 : W83 m) (h96 : W96 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => ctx.cL484 (r302 m) h96 (Seeds.swap_last h62) (Seeds.swap_first h70) (Seeds.swap_last h0) h42)
    (fun h43 => ctx.cK74 (r914 m) (Seeds.swap_last h15) h140 (Seeds.swap_first h7) h43 (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t10352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h62 : W62 m) (h70 : W70 m) (h83 : W83 m) (h96 : W96 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1145 (r3648 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h70) (Seeds.swap_first h83) (Seeds.swap_last h138) (Seeds.swap_last h0))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => t10351 ctx m h0 h7 h15 h32 h62 h70 h83 h96 h140)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t10353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h62 : W62 m) (h70 : W70 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => t10352 ctx m h0 h7 h15 h32 h62 h70 h83 h96 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.five0 (r1166 m) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h184 => ctx.cL333 (r2912 m) (Seeds.swap_first h62) h83 (Seeds.swap_last h184) (Seeds.swap_first h15) (Seeds.swap_last h32))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t10354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h62 : W62 m) (h70 : W70 m) (h83 : W83 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => t10353 ctx m h0 h7 h15 h32 h62 h70 h83 h96 h127)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL900 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h127 h70 (Seeds.swap_first h99))
    (fun h100 => ctx.cL903 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_first h70) (Seeds.swap_last h15) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t10355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h70 : W70 m) (h83 : W83 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h62 => t10354 ctx m h0 h7 h15 h32 h62 h70 h83 h127)
    (fun h63 => ctx.cL1222 (r852 m) h15 (Seeds.swap_first h0) h127 h32 h70 h63)
    (fun h64 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h65 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t10356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h70 : W70 m) (h83 : W83 m) (h127 : W127 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t10355 ctx m h0 h7 h15 h32 h70 h83 h127)
    (fun h16 => ctx.cL342 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h83) h7)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L1219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h70 : W70 m) (h83 : W83 m) (h127 : W127 m) : False :=
  t10356 ctx m h0 h7 h32 h70 h83 h127

theorem t10357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h31 : W31 m) (h126 : W126 m) (h139 : W139 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL817 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_first h126) h0 (Seeds.swap_first h139) (Seeds.swap_last h159))
    (fun h71 => ctx.cL925 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h71) (Seeds.swap_first h126) (Seeds.swap_last h0) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h31)))

theorem t10358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h43 : W43 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1160 m) (Seeds.swap_last h139) h156 h180)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL312 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last h126) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h159 => t10357 ctx m h0 h31 h126 h139 h159 h180)
    (fun h160 => ctx.cL20 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h161 => ctx.cL16 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h126))

theorem t10359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1160 m) (Seeds.swap_last h139) h156 h180)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL312 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last h126) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h159 => ctx.cL20 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL306 m h0 h7 h28 h126 h161 h180)

theorem t10360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h43 : W43 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL158 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h126 h139 (Seeds.swap_first h180))
    (fun h28 => t10359 ctx m h0 h7 h28 h35 h43 h126 h139 h180)
    (fun h29 => ctx.cL20 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t10361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t10358 ctx m h0 h7 h31 h43 h126 h139 h180)
    (fun h32 => ctx.cL403 (r876 m) h126 (Seeds.swap_first h0) h139 (Seeds.swap_first h32) h43 (Seeds.swap_last h180))
    (fun h33 => ctx.cL1232 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h126 h43 (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h34 => ctx.cL954 m h0 h7 h34 h126 h180)
    (fun h35 => t10360 ctx m h0 h7 h35 h43 h126 h139 h180)

theorem L1144 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  t10361 ctx m h0 h7 h43 h126 h139 h180

theorem t10362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h121 : W121 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL251 (r926 m) (Seeds.swap_last h138) h128 h121 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h182))
    (fun h129 => ctx.cL121 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h160 h182 (Seeds.swap_first h7))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem L1129 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h121 : W121 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  t10362 ctx m h0 h7 h121 h138 h160 h182

theorem t10363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h66 : W66 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL5 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last h100) (Seeds.swap_first h42) h14)
    (fun h157 => ctx.cL237 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last h120) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h158 => ctx.cL1168 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h8) h29 (Seeds.swap_first h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r2847 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t10364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => t10363 ctx m h0 h8 h14 h29 h42 h66 h100 h120 h143)
    (fun h67 => ctx.cL623 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 (Seeds.swap_last h0) h29 (Seeds.swap_first h120) (Seeds.swap_last h8))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r1387 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => ctx.cL1207 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_last h70) (Seeds.swap_last h8) (Seeds.swap_last h14))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t10365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h81 : W81 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => ctx.cL547 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h0 (Seeds.swap_last h14) h100)
    (fun h61 => t10364 ctx m h0 h8 h14 h29 h42 h61 h81 h100 h120 h143)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit58 (r834 m) h14 h81 (Seeds.swap_first h100) h8 h63)
    (fun h64 => ctx.cL821 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h100) (Seeds.swap_last h14))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t10366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h82 : W82 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => ctx.cL547 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h0 (Seeds.swap_last h14) h100)
    (fun h61 => Seeds.five17 (r726 m) (Seeds.swap_first h0) (Seeds.swap_last h120) h61 h82 h100)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => ctx.cL1052 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h8) h0 h63 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h64 => ctx.cL821 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h100) (Seeds.swap_last h14))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t10367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit60 (r2807 m) h120 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h78)))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t10365 ctx m h0 h8 h14 h29 h42 h81 h100 h120 h143)
    (fun h82 => t10366 ctx m h0 h8 h14 h29 h82 h100 h120)
    (fun h83 => Seeds.unit6 (r3360 m) h83 (Seeds.swap_first h8) (Seeds.swap_first h14))

theorem t10368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t10367 ctx m h0 h8 h14 h29 h42 h100 h120 h143)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL195 (r3390 m) h143 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h14) (Seeds.swap_first h0))
    (fun h46 => ctx.cL14 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t10369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL20 (r3036 m) (Seeds.swap_first h139) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h140 => ctx.cL20 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_first h8))
    (fun h141 => ctx.cL20 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h142 => ctx.cL20 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h143 => t10368 ctx m h0 h8 h14 h29 h100 h120 h143)

theorem L1074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h100 : W100 m) (h120 : W120 m) : False :=
  t10369 ctx m h0 h8 h14 h29 h100 h120

theorem t10370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL597 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h126) (Seeds.swap_last h79) h65)
    (fun h127 => ctx.cL431 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h34 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.five36 (r2942 m) (Seeds.swap_first h65) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t10371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t10370 ctx m h0 h7 h14 h25 h34 h45 h65 h79 h123)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h82 => ctx.cL1137 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h82 h45)
    (fun h83 => ctx.cL902 (r2208 m) (Seeds.swap_last (Seeds.swap_first h25)) h65 h98 (Seeds.swap_last h34) (Seeds.swap_last h7) (Seeds.swap_first h45) h83)

theorem t10372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL515 m h0 h7 h14 h25 h45 h65 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cK74 (r920 m) (Seeds.swap_last h126) h140 h123 h159 (Seeds.swap_first h185))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.six5 (r4046 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t10373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => t10372 ctx m h0 h7 h14 h25 h35 h45 h65 h79 h98 h123 h126 h140 h185)
    (fun h127 => ctx.cL370 (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h185)) h140)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL427 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h79) (Seeds.swap_last h35))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t10374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => ctx.cL1188 (r506 m) (Seeds.swap_last h14) (Seeds.swap_last h79) (Seeds.swap_first h35) h25 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.six52 (r2568 m) (Seeds.swap_first h79) h98 h35 (Seeds.swap_last h14) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h185 => t10373 ctx m h0 h7 h14 h25 h35 h45 h65 h79 h98 h123 h140 h185)

theorem t10375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch23 m
    (fun h138 => ctx.cL333 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h138) (Seeds.swap_first h35) h0)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t10374 ctx m h0 h7 h14 h25 h35 h45 h65 h79 h98 h123 h140)
    (fun h141 => Seeds.six26 (r3128 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h79) (Seeds.swap_last h25) h35 (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t10376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t10375 ctx m h0 h7 h14 h25 h35 h45 h65 h79 h98 h123)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h82 => ctx.cL1137 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h82 h45)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t10377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => t10371 ctx m h0 h7 h14 h25 h34 h45 h65 h98 h123)
    (fun h35 => t10376 ctx m h0 h7 h14 h25 h35 h45 h65 h98 h123)

theorem t10378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => t10377 ctx m h0 h7 h14 h25 h45 h65 h98 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1138 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) : False :=
  t10378 ctx m h0 h7 h14 h25 h45 h65 h98

theorem t10379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h100 : W100 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL551 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h100 (Seeds.swap_first h126))
    (fun h127 => ctx.cL1004 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) h100 (Seeds.swap_last h65))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.five36 (r2942 m) (Seeds.swap_first h65) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t10380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h100 : W100 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => t10379 ctx m h0 h7 h14 h25 h34 h45 h65 h100 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t10381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h100 : W100 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => t10380 ctx m h0 h7 h14 h25 h34 h45 h65 h100)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L1139 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h100 : W100 m) : False :=
  t10381 ctx m h0 h7 h14 h25 h45 h65 h100

theorem t10382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1060 m h0 h7 h14 h26 h61 h98)
    (fun h99 => ctx.cL1083 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) (Seeds.swap_first h82) (Seeds.swap_first h99))
    (fun h100 => ctx.cL439 (r62 m) h42 h26 h7 h31 h14 (Seeds.swap_first h100))
    (fun h101 => ctx.cL715 (r272 m) h61 h66 (Seeds.swap_last h0) h101 (Seeds.swap_last h26) (Seeds.swap_last h14))

theorem t10383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1060 (r26 m) (Seeds.swap_last h0) h31 h26 h14 h66 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL439 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h26 (Seeds.swap_first h81))
    (fun h82 => t10382 ctx m h0 h7 h14 h26 h31 h42 h61 h66 h82)
    (fun h83 => ctx.cL715 (r158 m) h66 h61 h0 (Seeds.swap_first h83) (Seeds.swap_last h14) (Seeds.swap_last h26))

theorem t10384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) : False :=
  branch7 m
    (fun h42 => t10383 ctx m h0 h7 h14 h26 h31 h42 h61 h66)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL1147 (r26 m) (Seeds.swap_last h0) h31 h26 h14 h45 h66)
    (fun h46 => ctx.cL1147 m h0 h7 h14 h26 h46 h61)
    (fun h47 => ctx.cL682 m h0 h7 h14 h26 h31 h47)

theorem L1090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) : False :=
  t10384 ctx m h0 h7 h14 h26 h31 h61 h66

theorem t10385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1236 (r170 m) (Seeds.swap_last h7) h79 h61 h0 h26 (Seeds.swap_first h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1033 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h141 => ctx.cL49 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_first h45) h0 (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t10386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h79 : W79 m) : False :=
  branch20 m
    (fun h120 => t10385 ctx m h0 h7 h14 h26 h31 h45 h61 h79 h120)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL568 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_first h45) h0 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t10387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h79 : W79 m) : False :=
  branch7 m
    (fun h42 => L1090 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h61 h79 h26 h42)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t10386 ctx m h0 h7 h14 h26 h31 h45 h61 h79)
    (fun h46 => ctx.cL1147 m h0 h7 h14 h26 h46 h61)
    (fun h47 => ctx.cL682 m h0 h7 h14 h26 h31 h47)

theorem L1119 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h79 : W79 m) : False :=
  t10387 ctx m h0 h7 h14 h26 h31 h61 h79

theorem t10388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h99 : W99 m) : False :=
  branch11 m
    (fun h66 => L1090 ctx m h0 h7 h14 h26 h31 h61 h66)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL504 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h99 h7)
    (fun h70 => ctx.cL439 (r26 m) (Seeds.swap_last h0) h31 h26 h14 h7 h70)
    (fun h71 => ctx.cL1204 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h71 h31)

theorem L1061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h99 : W99 m) : False :=
  t10388 ctx m h0 h7 h14 h26 h31 h61 h99

theorem t10389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => L1090 ctx m h0 h7 h14 h26 h31 h61 h66)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six5 (r396 m) (Seeds.swap_last (Seeds.swap_first h125)) h26 h69 (Seeds.swap_last h31) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h70 => ctx.cL439 (r26 m) (Seeds.swap_last h0) h31 h26 h14 h7 h70)
    (fun h71 => ctx.cL1204 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h71 h31)

theorem L1121 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h125 : W125 m) : False :=
  t10389 ctx m h0 h7 h14 h26 h31 h61 h125

theorem t10390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => L1121 ctx m h0 h7 h14 h26 h31 h61 h125)

theorem L1224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h127 : W127 m) : False :=
  t10390 ctx m h0 h7 h14 h26 h31 h61 h127

theorem t10391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h79 : W79 m) (h98 : W98 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => L1090 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h61 h79 h26 h42)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL92 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) h42 h63 (Seeds.swap_last h14) (Seeds.swap_first h33) h0)
    (fun h64 => ctx.cL1089 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h64) (Seeds.swap_first h160))
    (fun h65 => ctx.cL124 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_last h7) (Seeds.swap_first h79) (Seeds.swap_last h160) h14)

theorem t10392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h79 : W79 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t10391 ctx m h0 h7 h14 h26 h33 h42 h79 h98 h160)
    (fun h99 => ctx.cL20 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_first h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL1131 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h26 h101 h33)

theorem t10393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h79 : W79 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL436 m h0 h7 h14 h26 h33 h42 h157)
    (fun h158 => ctx.cL1236 (r62 m) h42 h26 h7 h14 (Seeds.swap_last h79) (Seeds.swap_last h158))
    (fun h159 => ctx.cL1078 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_last h79) (Seeds.swap_first h159))
    (fun h160 => t10392 ctx m h0 h7 h14 h26 h33 h42 h79 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem L1213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h79 : W79 m) : False :=
  t10393 ctx m h0 h7 h14 h26 h33 h42 h79

theorem t10394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL843 (r84 m) (Seeds.swap_last h42) h14 h33 h26 (Seeds.swap_last h126) (Seeds.swap_first h125))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL1140 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h33 h14 h126)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL257 m h0 h7 h14 h26 h47 h125 h141)

theorem t10395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h158 => t10394 ctx m h0 h7 h14 h26 h33 h125 h126 h141 h158)
    (fun h159 => Seeds.five2 (r986 m) h126 h33 h159 h141)
    (fun h160 => ctx.cL973 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t10396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL691 (r878 m) h126 h121 h141 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last h33) (Seeds.swap_first h26))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t10395 ctx m h0 h7 h14 h26 h33 h125 h126 h141)

theorem L1113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h126 : W126 m) (h141 : W141 m) : False :=
  t10396 ctx m h0 h7 h14 h26 h33 h126 h141

theorem t10397 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five34 (r998 m) h120 (Seeds.swap_last h34) h141 (Seeds.swap_first h14) (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.five21 (r4094 m) (Seeds.swap_first h83) (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t10398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t10397 ctx m h0 h7 h14 h26 h34 h66 h120 h141)
    (fun h121 => ctx.cL692 m h0 h7 h14 h26 h34 h121 h141)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL753 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_last h125))

theorem L1128 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h141 : W141 m) : False :=
  t10398 ctx m h0 h7 h14 h26 h34 h66 h141

theorem t10399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h101 : W101 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1088 m h0 h7 h26 h35 h61 h156)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL832 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h35 h101)
    (fun h64 => ctx.cL1035 m h0 h7 h26 h64 h101 h156)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t10400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit92 (r601 m) h26 (Seeds.swap_last h156) h120 (Seeds.swap_first h101) h35 h7)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t10399 ctx m h0 h7 h14 h26 h35 h101 h125 h156)

theorem t10401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_first h156))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cK74 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h98) (Seeds.swap_last h26) (Seeds.swap_last h45))
    (fun h99 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t10400 ctx m h0 h7 h14 h26 h35 h101 h156)

theorem L1231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h156 : W156 m) : False :=
  t10401 ctx m h0 h7 h14 h26 h35 h45 h156

theorem t10402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h66 : W66 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1060 m h0 h7 h14 h26 h61 h98)
    (fun h99 => ctx.cL1064 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h99 (Seeds.swap_last h0) h35 (Seeds.swap_last h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL715 (r272 m) h61 h66 (Seeds.swap_last h0) h101 (Seeds.swap_last h26) (Seeds.swap_last h14))

theorem L1108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h66 : W66 m) : False :=
  t10402 ctx m h0 h7 h14 h26 h35 h61 h66

theorem t10403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h101 : W101 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L1090 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h61 h79 h26 h42)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1085 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 h0 h140 h26)
    (fun h82 => ctx.cL290 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h61 h140 h42 h101)
    (fun h83 => L1108 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h61 h83 h26 h42)

theorem t10404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1060 m h0 h7 h14 h26 h61 h98)
    (fun h99 => ctx.cL1089 (r126 m) h7 h0 h61 (Seeds.swap_first h99) h140)
    (fun h100 => ctx.cL715 (r368 m) h26 h42 (Seeds.swap_last h7) h100 (Seeds.swap_last h61) h14)
    (fun h101 => t10403 ctx m h0 h7 h14 h26 h42 h61 h101 h140)

theorem L1225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h140 : W140 m) : False :=
  t10404 ctx m h0 h7 h14 h26 h42 h61 h140

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1071 ctx, L1160 ctx, L1219 ctx, L1144 ctx, L1129 ctx, L1074 ctx, L1138 ctx, L1139 ctx, L1090 ctx, L1119 ctx, L1061 ctx, L1121 ctx, L1224 ctx, L1213 ctx, L1113 ctx, L1128 ctx, L1231 ctx, L1108 ctx, L1225 ctx⟩

end SevenDirections.Checked.B133
