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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 136. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B135

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL167 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W120 m → W143 m → False
  cL239 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W81 m → W98 m → W140 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL406 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W100 m → W125 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W184 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL608 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W180 m → False
  cL489 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W185 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL373 : ∀ m : Model G, W0 m → W7 m → W31 m → W138 m → W160 m → W181 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL457 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W34 m → W71 m → False
  cL627 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W71 m → W124 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL576 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W97 m → False
  cL430 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W98 m → W183 m → False
  cL405 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W82 m → W139 m → False
  cL651 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W99 m → W158 m → False
  cL412 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W100 m → W120 m → False
  cL450 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W121 m → W131 m → False
  cL677 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W63 m → W120 m → W142 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL889 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W140 m → W183 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL736 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W96 m → W120 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL779 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W80 m → W123 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL762 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W142 m → W159 m → False
  cL732 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W100 m → W125 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL955 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W124 m → W158 m → False
  cL1052 : ∀ m : Model G, W0 m → W7 m → W122 m → W127 m → W142 m → W180 m → False
  cL763 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W183 m → False
  cL956 : ∀ m : Model G, W0 m → W8 m → W16 m → W63 m → W101 m → W121 m → False
  cL757 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W139 m → W184 m → False
  cL729 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W120 m → W142 m → False
  cL788 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W139 m → False
  cL981 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W130 m → W141 m → False
  cL865 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W124 m → W139 m → False
  cL837 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W47 m → W129 m → W139 m → False
  cL1016 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W160 m → W182 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1089 : ∀ m : Model G, W0 m → W7 m → W26 m → W99 m → W130 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1068 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W141 m → False
  cL1147 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W61 m → False
  cL1060 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W98 m → False
  cL1212 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → False
  cL1236 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W121 m → False
  cL1064 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W61 m → False
  cL1117 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W100 m → False
  cL1069 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W138 m → False
  cL1228 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W62 m → False
  cL1202 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W141 m → W160 m → False
  cL1076 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W61 m → W125 m → False
  cL1097 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W61 m → W70 m → False
  cL1150 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W61 m → W71 m → False
  cL1088 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W156 m → False
  cL1234 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W69 m → W125 m → False
  cL1238 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W98 m → W120 m → False
  cL1067 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W98 m → W159 m → False
  cL1131 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W81 m → W100 m → False
  cL1237 : ∀ m : Model G, W0 m → W7 m → W26 m → W81 m → W101 m → W180 m → False
  cL1207 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W120 m → W158 m → False
  cL1070 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W83 m → W124 m → False
  cL1087 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W140 m → W181 m → False
  cL1215 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W46 m → W120 m → False
  cL1104 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W66 m → W98 m → False
  cL1066 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W66 m → W121 m → False
  ct10470 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W65 m → W69 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1240 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W69 m → False
  cL1239 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W184 m → False
  cL1230 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W61 m → W125 m → False
  cL1201 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W184 m → False
  cL1167 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W79 m → W141 m → False
  cL1180 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W61 m → W69 m → False
  cL1149 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W61 m → W120 m → False
  cL1116 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W66 m → W80 m → W127 m → False
  cL1148 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W79 m → W141 m → False
  cL1206 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W127 m → W139 m → False
  cL1181 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W125 m → W126 m → False
  cL1072 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W66 m → W129 m → W159 m → False
  cL1173 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W100 m → W141 m → False
  cL1191 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W61 m → W83 m → W125 m → False
  cL1099 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W61 m → W120 m → False
  cL1153 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W61 m → W125 m → W184 m → False
  cL1155 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W80 m → W121 m → W182 m → False
  cL1154 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W80 m → W121 m → W185 m → False
  cL1080 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W121 m → W131 m → W185 m → False
  cL1161 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W131 m → W140 m → W185 m → False
  cL1177 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W65 m → W67 m → W120 m → False
  cL1174 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W80 m → W120 m → False
  cL1075 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W98 m → W120 m → W143 m → False
  cL1109 : ∀ m : Model G, W0 m → W7 m → W31 m → W121 m → W130 m → W141 m → W158 m → False
  cL1105 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W79 m → W98 m → False
  cL1106 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W79 m → W157 m → False
  ct10532 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W104 m → W120 m → False
  ct10534 : ∀ m : Model G, W0 m → W7 m → W26 m → W31 m → W45 m → W61 m → W98 m → W106 m → W120 m → W156 m → False

theorem t10471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h69 : W69 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1202 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h61) h16 (Seeds.swap_first h69))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL321 m h0 h7 h16 h26 h64 h69)
    (fun h65 => ctx.ct10470 m h0 h7 h16 h26 h35 h45 h65 h69)

theorem L1240 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h69 : W69 m) : False :=
  t10471 ctx m h0 h7 h16 h26 h35 h45 h69

theorem t10472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_first h156))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1238 m h0 h7 h26 h35 h98 h120)
    (fun h99 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL597 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h101)) h120 h7)

theorem t10473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => t10472 ctx m h0 h7 h26 h35 h45 h120 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h159 => Seeds.five36 (r3890 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h159) h0 (Seeds.swap_last h26))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem t10474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t10473 ctx m h0 h7 h16 h26 h35 h45 h120 h184)
    (fun h121 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)

theorem L1239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h184 : W184 m) : False :=
  t10474 ctx m h0 h7 h16 h26 h35 h45 h184

theorem t10475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1147 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h98 (Seeds.swap_last h0) h35 (Seeds.swap_last h7))
    (fun h99 => ctx.cL1064 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h99 (Seeds.swap_last h0) h35 (Seeds.swap_last h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL412 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h101 (Seeds.swap_last h7) (Seeds.swap_last h0) h16 (Seeds.swap_first h125))

theorem L1230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h125 : W125 m) : False :=
  t10475 ctx m h0 h7 h16 h26 h35 h61 h125

theorem t10476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h66 : W66 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL430 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h0) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL464 m h0 h7 h16 h26 h44 h184)
    (fun h45 => L1239 ctx m h0 h7 h16 h26 h35 h45 h184)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem L1201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h66 : W66 m) (h184 : W184 m) : False :=
  t10476 ctx m h0 h7 h16 h26 h35 h66 h184

theorem t10477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h79 : W79 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.six4 (r3396 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h26) (Seeds.swap_last h7))
    (fun h67 => ctx.cL619 (r170 m) (Seeds.swap_last h7) h79 h16 h67 (Seeds.swap_first h35) h141)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1234 m h0 h7 h26 h35 h69 h125)
    (fun h70 => ctx.cL141 (r24 m) (Seeds.swap_last h0) h26 h35 h16 (Seeds.swap_first h63) h70)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t10478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h79 : W79 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => L1230 ctx m h0 h7 h16 h26 h35 h61 h125)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t10477 ctx m h0 h7 h16 h26 h35 h63 h79 h125 h141)
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => ctx.cL241 m h0 h7 h16 h26 h65 h79 h141)

theorem t10479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => ctx.cL757 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t10478 ctx m h0 h7 h16 h26 h35 h79 h125 h141)

theorem L1167 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h79 : W79 m) (h141 : W141 m) : False :=
  t10479 ctx m h0 h7 h16 h26 h35 h79 h141

theorem t10480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h61 : W61 m) (h69 : W69 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1131 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) h31 (Seeds.swap_first h69) h16)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit58 (r2982 m) (Seeds.swap_last h7) h16 h69 (Seeds.swap_last h44) h33)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL1097 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_last h0) h35)

theorem L1180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h61 : W61 m) (h69 : W69 m) : False :=
  t10480 ctx m h0 h7 h16 h26 h44 h61 h69

theorem t10481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h61 : W61 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL729 m h0 h7 h16 h26 h61 h120 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1149 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h61 : W61 m) (h120 : W120 m) : False :=
  t10481 ctx m h0 h7 h16 h26 h44 h61 h120

theorem t10482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h66 : W66 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six1 (r422 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h61) h42 h66 (Seeds.swap_last h0))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h64 => Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h65 => ctx.cL239 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_last h66) (Seeds.swap_last h120))

theorem t10483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h80 : W80 m) (h125 : W125 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six26 (r3252 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h80) (Seeds.swap_first h16) (Seeds.swap_last h0))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t10484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h66 : W66 m) (h80 : W80 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t10482 ctx m h0 h7 h16 h26 h42 h66 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t10483 ctx m h0 h7 h16 h26 h80 h125 h127)

theorem t10485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h66 : W66 m) (h80 : W80 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1215 (r26 m) (Seeds.swap_last h0) h31 h26 h16 h7 h45 h127)
    (fun h32 => ctx.cL677 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h45) (Seeds.swap_last h127) (Seeds.swap_last h66) (Seeds.swap_first h0) h26)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL1087 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h66) (Seeds.swap_last h45) (Seeds.swap_first h80))

theorem t10486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h66 : W66 m) (h80 : W80 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => t10484 ctx m h0 h7 h16 h26 h42 h66 h80 h127)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => t10485 ctx m h0 h7 h16 h26 h45 h66 h80 h127)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL650 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_last h66) h26)

theorem L1116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h66 : W66 m) (h80 : W80 m) (h127 : W127 m) : False :=
  t10486 ctx m h0 h7 h16 h26 h66 h80 h127

theorem t10487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h66 : W66 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1122 (r26 m) (Seeds.swap_last h0) h31 h45 h79 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL981 m h0 h7 h16 h31 h45 h130 h141)
    (fun h131 => ctx.cL457 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_last h141) (Seeds.swap_last h31) (Seeds.swap_last h45) (Seeds.swap_last h79))

theorem t10488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => t10487 ctx m h0 h7 h16 h31 h45 h66 h79 h141)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1122 (r170 m) (Seeds.swap_last h7) h79 h69 h31 h141)
    (fun h70 => ctx.cL643 (r1202 m) h16 (Seeds.swap_last h45) h31 h141 (Seeds.swap_last h79) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L1148 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h141 : W141 m) : False :=
  t10488 ctx m h0 h7 h16 h31 h45 h79 h141

theorem t10489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h69 : W69 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL865 m h0 h7 h16 h31 h69 h124 h139)
    (fun h125 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem L1206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h69 : W69 m) (h127 : W127 m) (h139 : W139 m) : False :=
  t10489 ctx m h0 h7 h16 h31 h69 h127 h139

theorem t10490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h45 : W45 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1076 m h0 h7 h16 h45 h61 h125)
    (fun h62 => ctx.cL1228 m h0 h7 h16 h33 h45 h62)
    (fun h63 => ctx.cL1088 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) h125 (Seeds.swap_last h33) h63)
    (fun h64 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem L1181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h45 : W45 m) (h125 : W125 m) (h126 : W126 m) : False :=
  t10490 ctx m h0 h7 h16 h33 h45 h125 h126

theorem t10491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL736 m h0 h7 h16 h27 h96 h120)
    (fun h97 => Seeds.five0 (r1832 m) h129 (Seeds.swap_first h66) (Seeds.swap_first h159) (Seeds.swap_first h97))
    (fun h98 => ctx.cL1089 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 (Seeds.swap_first h141) h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL499 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h159) (Seeds.swap_last h27) (Seeds.swap_last h101))

theorem t10492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL889 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h159) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h27 => t10491 ctx m h0 h7 h16 h27 h35 h66 h120 h129 h141 h159)
    (fun h28 => ctx.cL1021 m h0 h7 h28 h35 h129 h159)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t10493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h159))
    (fun h139 => ctx.cL14 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h139) h129 (Seeds.swap_first h159))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t10492 ctx m h0 h7 h16 h35 h66 h120 h129 h141 h159)
    (fun h142 => ctx.cL762 m h0 h7 h16 h66 h142 h159)
    (fun h143 => ctx.cL14 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h143) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))

theorem t10494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t10493 ctx m h0 h7 h16 h35 h66 h120 h129 h159)
    (fun h121 => ctx.cL623 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h66) (Seeds.swap_last h16))
    (fun h122 => ctx.cL1052 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h129) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h16))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem L1072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h66 : W66 m) (h129 : W129 m) (h159 : W159 m) : False :=
  t10494 ctx m h0 h7 h16 h35 h66 h129 h159

theorem t10495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL246 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_first h100) (Seeds.swap_last h25) (Seeds.swap_first h16))
    (fun h26 => ctx.cL1117 m h0 h7 h16 h26 h45 h100)
    (fun h27 => ctx.cL14 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => ctx.cL617 m h0 h7 h16 h29 h79 h141)

theorem L1173 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h141 : W141 m) : False :=
  t10495 ctx m h0 h7 h16 h45 h79 h100 h141

theorem t10496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1064 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h99) (Seeds.swap_last h7) h83 (Seeds.swap_last h0))
    (fun h100 => L1149 ctx (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem L1191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) : False :=
  t10496 ctx m h0 h7 h26 h32 h61 h83 h125

theorem t10497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1147 m h0 h7 h14 h26 h46 h61)
    (fun h15 => ctx.cL1064 m h0 h7 h15 h26 h46 h61)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL732 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) h35 h17 (Seeds.swap_first h120))

theorem L1099 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h120 : W120 m) : False :=
  t10497 ctx m h0 h7 h26 h35 h46 h61 h120

theorem t10498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1147 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h98 (Seeds.swap_last h0) h35 (Seeds.swap_last h7))
    (fun h99 => ctx.cL1064 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h99 (Seeds.swap_last h0) h35 (Seeds.swap_last h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL729 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h101 (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_first h125) (Seeds.swap_last h184))

theorem L1153 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h125 : W125 m) (h184 : W184 m) : False :=
  t10498 ctx m h0 h7 h26 h35 h61 h125 h184

theorem t10499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL955 (r126 m) h7 h0 h63 h31 h121 (Seeds.swap_last h182))
    (fun h32 => Seeds.six0 (r246 m) (Seeds.swap_last h32) (Seeds.swap_last h80) h131 (Seeds.swap_last (Seeds.swap_first h121)) h7 (Seeds.swap_last h0) h182)
    (fun h33 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h34 => ctx.cL956 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) h182 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h35 => ctx.cL448 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) h182 (Seeds.swap_last h0) h35)

theorem t10500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL373 (r878 m) h126 h121 (Seeds.swap_last h16) (Seeds.swap_last h63) (Seeds.swap_first h80) (Seeds.swap_last h99))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL1018 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h99) (Seeds.swap_first h7))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t10499 ctx m h0 h7 h26 h63 h80 h121 h131 h182)

theorem t10501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL955 (r126 m) h7 h0 h63 h31 h121 (Seeds.swap_last h182))
    (fun h32 => Seeds.six52 (r24 m) h126 h17 h80 h182 (Seeds.swap_last h0) h32 h7)
    (fun h33 => ctx.cL167 (r3900 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h80) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h63) h0)
    (fun h34 => ctx.cL956 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) h182 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h35 => ctx.cL448 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) h182 (Seeds.swap_last h0) h35)

theorem t10502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t10501 ctx m h0 h7 h17 h26 h63 h71 h80 h99 h121 h126 h182)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL1018 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h99) (Seeds.swap_first h7))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL651 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h80 h0 h182 (Seeds.swap_first h121) (Seeds.swap_last h26))
    (fun h67 => Seeds.six21 (r3074 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h67) h161 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => t10502 ctx m h0 h7 h17 h26 h63 h71 h80 h99 h121 h182)

theorem t10504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL704 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h15))
    (fun h16 => t10500 ctx m h0 h7 h16 h26 h63 h80 h99 h121 h182)
    (fun h17 => t10503 ctx m h0 h7 h17 h26 h63 h80 h99 h121 h161 h182)

theorem t10505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => L1240 ctx (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h80))
    (fun h158 => Seeds.five2 (r2424 m) (Seeds.swap_first h121) (Seeds.swap_first h63) h182 h158)
    (fun h159 => ctx.cL900 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h160 => ctx.cL1016 m h0 h7 h26 h63 h121 h160 h182)
    (fun h161 => t10504 ctx m h0 h7 h26 h63 h80 h99 h121 h161 h182)

theorem t10506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h101 : W101 m) (h121 : W121 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.cL947 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h26))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => L1240 ctx (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h80) (Seeds.swap_last h121))
    (fun h46 => ctx.cL973 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h121 h46 h101)
    (fun h47 => ctx.cL225 m h0 h7 h26 h47 h63 h80)

theorem t10507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h101 : W101 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t10506 ctx m h0 h7 h26 h63 h80 h101 h121 h157 h182)
    (fun h158 => Seeds.five2 (r2424 m) (Seeds.swap_first h121) (Seeds.swap_first h63) h182 h158)
    (fun h159 => ctx.cL900 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h160 => ctx.cL1016 m h0 h7 h26 h63 h121 h160 h182)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t10508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL561 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t10505 ctx m h0 h7 h26 h63 h80 h99 h121 h182)
    (fun h100 => Seeds.five2 (r194 m) h80 h7 h63 (Seeds.swap_first h100))
    (fun h101 => t10507 ctx m h0 h7 h26 h63 h80 h101 h121 h182)

theorem L1155 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h182 : W182 m) : False :=
  t10508 ctx m h0 h7 h26 h63 h80 h121 h182

theorem t10509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL561 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit61 (r2798 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h63)) h99 (Seeds.swap_last h80) (Seeds.swap_first h7))
    (fun h100 => Seeds.five2 (r194 m) h80 h7 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem L1154 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h185 : W185 m) : False :=
  t10509 ctx m h0 h7 h26 h63 h80 h121 h185

theorem t10510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL927 m h0 h7 h26 h65 h138)
    (fun h139 => ctx.cL290 (r2312 m) (Seeds.swap_first h121) h131 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185) h139 (Seeds.swap_last h17))
    (fun h140 => Seeds.unit6 (r2678 m) h131 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL763 (r1946 m) (Seeds.swap_last h17) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h7) h121 h26)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r648 m) h65 h131 h143)

theorem t10511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)
    (fun h16 => ctx.cL450 m h0 h7 h16 h26 h65 h121 h131)
    (fun h17 => t10510 ctx m h0 h7 h17 h26 h65 h121 h131 h185)

theorem L1080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h131 : W131 m) (h185 : W185 m) : False :=
  t10511 ctx m h0 h7 h26 h65 h121 h131 h185

theorem t10512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h65 : W65 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cK55 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h15 h131 h66)
    (fun h67 => ctx.cL270 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_first h131) h67 (Seeds.swap_first h185))
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => ctx.cL779 (r2694 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h70 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h120 : W120 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL243 (r26 m) (Seeds.swap_last h0) h31 h15 h65 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h32 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => t10512 ctx m h0 h7 h15 h33 h65 h131 h185)
    (fun h34 => ctx.cL126 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) (Seeds.swap_last h34) (Seeds.swap_last h131))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t10514 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h65 : W65 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL427 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h140)) h42 (Seeds.swap_last h131))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => ctx.cL70 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h185) (Seeds.swap_last h45) (Seeds.swap_first h120))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.five2 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h26) h47 h17)

theorem t10515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h120 : W120 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => t10513 ctx m h0 h7 h15 h26 h65 h120 h131 h185)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t10514 ctx m h7 h17 h26 h65 h120 h131 h140 h185)

theorem t10516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t10515 ctx m h0 h7 h26 h65 h120 h131 h140 h185)
    (fun h121 => Seeds.unit6 (r2678 m) h131 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  t10516 ctx m h0 h7 h26 h65 h131 h140 h185

theorem t10517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch26 m
    (fun h156 => ctx.cL448 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL624 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h34) h17 (Seeds.swap_first h120) (Seeds.swap_last h159))
    (fun h160 => ctx.cL452 (r782 m) (Seeds.swap_first h42) h28 h7 h34 (Seeds.swap_first h160) (Seeds.swap_last h120))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t10518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL608 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h67) h0 h28 h120)
    (fun h15 => ctx.cL764 (r782 m) (Seeds.swap_first h42) h28 h7 h15 h101 (Seeds.swap_last h67))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t10517 ctx m h0 h7 h17 h28 h34 h42 h65 h67 h101 h120)

theorem t10519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => t10518 ctx m h0 h7 h28 h34 h42 h65 h67 h101 h120)
    (fun h43 => ctx.cL448 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h34) (Seeds.swap_last h43))
    (fun h44 => ctx.cL209 m h0 h7 h28 h44 h65 h67)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t10520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h98 => ctx.cL20 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t10519 ctx m h0 h7 h28 h34 h65 h67 h101 h120)

theorem L1177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) : False :=
  t10520 ctx m h0 h7 h28 h34 h65 h67 h120

theorem t10521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL123 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL1207 m h0 h7 h28 h35 h120 h158)
    (fun h159 => ctx.cL1021 m h0 h7 h28 h35 h129 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL68 m h0 h7 h28 h65 h120 h161)

theorem t10522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL405 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h7) (Seeds.swap_last h65))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t10521 ctx m h0 h7 h28 h35 h65 h120 h129)
    (fun h130 => ctx.cL859 m h0 h7 h28 h35 h80 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L1174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) : False :=
  t10522 ctx m h0 h7 h28 h35 h65 h80 h120

theorem t10523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL900 (r872 m) h120 h127 (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_first h98))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL837 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_last h130) (Seeds.swap_last h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => Seeds.unit60 (r648 m) h65 h131 h143)

theorem t10524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t10523 ctx m h0 h7 h28 h65 h98 h120 h143 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL457 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_first h120) h98 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h0))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t10525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L1148 ctx (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h28) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t10524 ctx m h0 h7 h28 h65 h81 h98 h120 h143)
    (fun h82 => ctx.cL627 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h82) (Seeds.swap_last h0))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem L1075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h143 : W143 m) : False :=
  t10525 ctx m h0 h7 h28 h65 h98 h120 h143

theorem t10526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h69 : W69 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL781 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_last h130) h183 h0 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h158))
    (fun h184 => ctx.cL247 (r4022 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h185 => ctx.cL489 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h7)) h130 (Seeds.swap_last (Seeds.swap_first h31)))

theorem t10527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1236 m h0 h7 h14 h31 h66 h121)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => t10526 ctx m h0 h7 h31 h69 h121 h130 h141 h158)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL753 (r26 m) (Seeds.swap_last h0) h31 h14 h71 h141)

theorem t10528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => ctx.cL788 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0) (Seeds.swap_first h7))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => ctx.cK74 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t10529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t10527 ctx m h0 h7 h14 h31 h121 h130 h141 h158)
    (fun h15 => ctx.cL1212 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 h141 (Seeds.swap_first h0) (Seeds.swap_first h7) h121)
    (fun h16 => t10528 ctx m h0 h7 h16 h31 h130 h141)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L1109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  t10529 ctx m h0 h7 h31 h121 h130 h141 h158

theorem t10530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h98 : W98 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL717 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h25) (Seeds.swap_first h35))
    (fun h65 => ctx.cL1104 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) h42 (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)

theorem L1105 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h98 : W98 m) : False :=
  t10530 ctx m h0 h7 h14 h25 h35 h42 h79 h98

theorem t10531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL576 m h0 h7 h14 h25 h35 h42 h97)
    (fun h98 => L1105 ctx m h0 h7 h14 h25 h35 h42 h79 h98)
    (fun h99 => ctx.cL1150 (r84 m) (Seeds.swap_last h42) h14 h7 h25 (Seeds.swap_last h79) (Seeds.swap_first h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL1237 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h101 (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h157)))

theorem L1106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h79 : W79 m) (h157 : W157 m) : False :=
  t10531 ctx m h0 h7 h14 h25 h35 h42 h79 h157

theorem t10532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h61 : W61 m) (h104 : W104 m) (h120 : W120 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1060 (r1 m) h0 h7 h20 h26 h61 h104)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => ctx.cL406 (r409 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h104) (Seeds.swap_last h7) h22 (Seeds.swap_last h120))
    (fun h23 => ctx.cL406 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h104 (Seeds.swap_last h0) h23 (Seeds.swap_first h120))

theorem t10533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h98 : W98 m) (h106 : W106 m) (h120 : W120 m) (h156 : W156 m) (h163 : W163 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1066 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h48 (Seeds.swap_last h98) (Seeds.swap_last h106) (Seeds.swap_first h163) h31)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1067 (r315 m) (Seeds.swap_last h31) h98 (Seeds.swap_last h26) h106 h50 h163)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL18 (r4515 m) (Seeds.swap_last (Seeds.swap_first h52)) (Seeds.swap_last (Seeds.swap_first h106)) h156)
    (fun h53 => ctx.cL1068 (r2218 m) (Seeds.swap_last (Seeds.swap_first h61)) h106 (Seeds.swap_last h0) (Seeds.swap_first h120) h53)

theorem t10534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h98 : W98 m) (h106 : W106 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1025 m) h156 h162)
    (fun h163 => t10533 ctx m h0 h26 h31 h45 h61 h98 h106 h120 h156 h163)
    (fun h164 => ctx.cL164 (r1 m) h0 h7 h26 h61 h120 h164)
    (fun h165 => ctx.cL1069 (r295 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h106 (Seeds.swap_last h0) (Seeds.swap_last h7) h165)
    (fun h166 => ctx.cL1 (r2833 m) (Seeds.swap_last h106) (Seeds.swap_last h166))
    (fun h167 => ctx.cL1070 (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h156 h167 (Seeds.swap_last h106) h31)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1240 ctx, L1239 ctx, L1230 ctx, L1201 ctx, L1167 ctx, L1180 ctx, L1149 ctx, L1116 ctx, L1148 ctx, L1206 ctx, L1181 ctx, L1072 ctx, L1173 ctx, L1191 ctx, L1099 ctx, L1153 ctx, L1155 ctx, L1154 ctx, L1080 ctx, L1161 ctx, L1177 ctx, L1174 ctx, L1075 ctx, L1109 ctx, L1105 ctx, L1106 ctx, t10532 ctx, t10534 ctx⟩

end SevenDirections.Checked.B135
