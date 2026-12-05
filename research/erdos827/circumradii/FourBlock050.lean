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

/-! Conditional deductions for the seven-point chord proof, block 51. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B50

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL194 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W158 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL227 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W141 m → False
  cL223 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W100 m → W123 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  ct3964 : ∀ m : Model G, W0 m → W7 m → W27 m → W45 m → W65 m → W79 m → W120 m → W142 m → False
  ct3966 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → W120 m → W143 m → W158 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL303 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W83 m → W125 m → False
  cL275 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W125 m → W143 m → False
  cL308 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W64 m → W120 m → W139 m → False
  cL104 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W65 m → False
  cL273 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W80 m → False
  ct4037 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W65 m → W121 m → W126 m → False
  ct4041 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W65 m → W123 m → W126 m → False
  ct4042 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W65 m → W124 m → W126 m → W139 m → False

theorem t3967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.six70 (r3072 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h127) (Seeds.swap_first h0) (Seeds.swap_last h27) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL14 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h143) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => ctx.cL60 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h45) h120 h27 (Seeds.swap_last h65))
    (fun h131 => Seeds.unit60 (r648 m) h65 h131 h143)

theorem t3968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.ct3966 m h0 h7 h16 h27 h45 h65 h79 h120 h143 h158)
    (fun h159 => t3967 ctx m h0 h16 h27 h45 h65 h79 h120 h143 h159)
    (fun h160 => ctx.cL240 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) h27 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => ctx.ct3964 m h0 h7 h27 h45 h65 h79 h120 h142)
    (fun h143 => t3968 ctx m h0 h7 h16 h27 h45 h65 h79 h120 h143)

theorem t3970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL154 (r200 m) (Seeds.swap_last h66) h79 (Seeds.swap_first h16) h65 (Seeds.swap_first h27) (Seeds.swap_first h185))
    (fun h67 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL107 m h0 h7 h27 h65 h69 h185)
    (fun h70 => ctx.cL243 m h0 h7 h27 h70 h185)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.five21 (r1212 m) h16 h7 h27 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL98 (r1832 m) h124 (Seeds.swap_first h138) h184 (Seeds.swap_first h79) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h185 => t3970 ctx m h0 h7 h16 h27 h65 h79 h185)

theorem t3972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t3971 ctx m h0 h7 h16 h27 h45 h65 h79 h98 h124 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL289 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h98 (Seeds.swap_last (Seeds.swap_first h124)) h7 (Seeds.swap_first h143))

theorem t3973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit111 (r1401 m) (Seeds.swap_last h27) (Seeds.swap_first h31) (Seeds.swap_last h101) (Seeds.swap_last h16) (Seeds.swap_first h124) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five21 (r3168 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h101) h69 (Seeds.swap_last h16))
    (fun h70 => Seeds.unit60 (r1344 m) h124 h70 h101)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t3972 ctx m h0 h7 h16 h27 h31 h45 h65 h79 h98 h124)
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t3973 ctx m h0 h16 h27 h31 h65 h79 h101 h124)

theorem t3975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL243 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h126) (Seeds.swap_last h79) h65)
    (fun h127 => Seeds.six70 (r3072 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h127) (Seeds.swap_first h0) (Seeds.swap_last h27) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.five21 (r3294 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_first h129) (Seeds.swap_last h32))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => Seeds.unit60 (r648 m) h65 h131 h143)

theorem t3976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL3 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h79) (Seeds.swap_last h158))
    (fun h159 => t3975 ctx m h0 h7 h16 h27 h32 h45 h65 h79 h143 h159)
    (fun h160 => Seeds.five36 (r132 m) h0 h79 h27 (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h160))
    (fun h161 => ctx.cL36 (r26 m) (Seeds.swap_last h0) h32 h124 (Seeds.swap_first h161))

theorem t3977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL37 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) h180 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h79) (Seeds.swap_last h32))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t3976 ctx m h0 h7 h16 h27 h32 h45 h65 h79 h124 h143 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r505 m) h27 (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h143)) h45)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL158 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h45 h138 h79)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t3977 ctx m h0 h7 h16 h27 h32 h45 h65 h79 h124 h143)

theorem t3979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h124 : W124 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL225 (r1742 m) h180 (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h127 => Seeds.unit61 (r2767 m) (Seeds.swap_last h124) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h143)) h16)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t3980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h143 : W143 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL117 (r3390 m) h143 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h182)) h96 (Seeds.swap_first h0))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => ctx.cL74 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_first h182) (Seeds.swap_first h27) h65)
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six25 (r1134 m) (Seeds.swap_first h159) (Seeds.swap_last h101) h45 (Seeds.swap_last h35) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t3981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL3 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h79) (Seeds.swap_last h158))
    (fun h159 => t3980 ctx m h0 h16 h27 h35 h45 h65 h79 h143 h159 h182)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL237 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h161) h35 (Seeds.swap_last h16))

theorem t3982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t3979 ctx m h0 h7 h16 h35 h124 h143 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t3981 ctx m h0 h16 h27 h35 h45 h65 h79 h124 h143 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r505 m) h27 (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h143)) h45)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL223 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) h0 (Seeds.swap_first h35) (Seeds.swap_last h142))
    (fun h143 => t3982 ctx m h0 h7 h16 h27 h35 h45 h65 h79 h124 h143)

theorem t3984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3974 ctx m h0 h7 h16 h27 h31 h45 h65 h79 h124)
    (fun h32 => t3978 ctx m h0 h7 h16 h27 h32 h45 h65 h79 h124)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t3983 ctx m h0 h7 h16 h27 h35 h45 h65 h79 h124)

theorem t3985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) : False :=
  branch20 m
    (fun h120 => t3969 ctx m h0 h7 h16 h27 h45 h65 h79 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t3984 ctx m h0 h7 h16 h27 h45 h65 h79 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L150 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) : False :=
  t3985 ctx m h0 h7 h16 h27 h45 h65 h79

theorem t3986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.six8 (r3612 m) (Seeds.swap_first h125) (Seeds.swap_first h70) h7 h27 h0 (Seeds.swap_first h83))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => t3986 ctx m h0 h7 h16 h27 h61 h83 h97 h125 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h61))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => ctx.cL234 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 h42 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h43 => ctx.cL305 m h0 h7 h16 h27 h43 h83)
    (fun h44 => t3987 ctx m h0 h7 h16 h27 h44 h61 h83 h97 h125)
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3989 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL160 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h61))
    (fun h127 => Seeds.six33 (r2534 m) (Seeds.swap_last (Seeds.swap_first h27)) h83 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h127)) h42 h99)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL57 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_first h66) (Seeds.swap_last h125) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h7))
    (fun h130 => ctx.cL47 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h130)) h83)
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t3990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t3989 ctx m h7 h16 h27 h42 h61 h66 h83 h99 h125 h182)
    (fun h43 => ctx.cL305 m h0 h7 h16 h27 h43 h83)
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => ctx.cL238 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => t3990 ctx m h0 h7 h16 h27 h61 h66 h83 h99 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h61))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => t3991 ctx m h0 h7 h16 h27 h61 h66 h83 h99 h125)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r3368 m) h83 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h69))
    (fun h70 => Seeds.six8 (r3612 m) (Seeds.swap_first h125) (Seeds.swap_first h70) h7 h27 h0 (Seeds.swap_first h83))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t3988 ctx m h0 h7 h16 h27 h61 h83 h97 h125)
    (fun h98 => ctx.cL74 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_first h16) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h99 => t3992 ctx m h0 h7 h16 h27 h61 h83 h99 h125)
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L303 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) : False :=
  t3993 ctx m h0 h7 h16 h27 h61 h83 h125

theorem t3994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.six11 (r2216 m) (Seeds.swap_last h7) h42 (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h27) (Seeds.swap_last h0))
    (fun h127 => ctx.cL12 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 (Seeds.swap_first h127) h143)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))
    (fun h131 => Seeds.six7 (r1082 m) (Seeds.swap_first h131) (Seeds.swap_last h61) h31 (Seeds.swap_last h27) (Seeds.swap_first h0) (Seeds.swap_first h42) h16)

theorem t3995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h79 : W79 m) (h125 : W125 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3994 ctx m h0 h7 h16 h27 h31 h42 h61 h125 h143)
    (fun h32 => Seeds.six7 (r3992 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h158) (Seeds.swap_first h143))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t3996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h79 : W79 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit66 (r1639 m) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h157) (Seeds.swap_last h125))
    (fun h158 => t3995 ctx m h0 h7 h16 h27 h42 h61 h79 h125 h143 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL276 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h79 : W79 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t3996 ctx m h0 h7 h16 h27 h42 h61 h79 h125 h143)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.six26 (r1284 m) (Seeds.swap_first h143) h16 (Seeds.swap_last h45) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t3998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3997 ctx m h0 h7 h16 h27 h61 h79 h125 h143)
    (fun h80 => Seeds.five0 (r2678 m) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => ctx.cL213 m h0 h7 h16 h82 h125 h143)
    (fun h83 => L303 ctx m h0 h7 h16 h27 h61 h83 h125)

theorem L275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h125 : W125 m) (h143 : W143 m) : False :=
  t3998 ctx m h0 h7 h16 h27 h61 h125 h143

theorem t3999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL312 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h16) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h131 => ctx.cL143 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h139) h0 (Seeds.swap_last h131))

theorem t4000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h127 : W127 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.six52 (r1008 m) (Seeds.swap_first h96) h32 h16 (Seeds.swap_last h80) (Seeds.swap_last h27) h158 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h97 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit60 (r659 m) h99 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => L275 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h120 h64 h101)

theorem t4001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t4000 ctx m h0 h7 h16 h27 h32 h64 h80 h120 h127 h139 h158)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL136 (r1718 m) h129 (Seeds.swap_first h120) h182 (Seeds.swap_last h64) h139 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h130 => ctx.cL312 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h16) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h131 => ctx.cL143 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h139) h0 (Seeds.swap_last h131))

theorem t4002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t4001 ctx m h0 h7 h16 h27 h32 h64 h80 h120 h139 h158 h182)
    (fun h159 => Seeds.five13 (r3326 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h160 => Seeds.five2 (r2354 m) h160 (Seeds.swap_first h27) h120 (Seeds.swap_first h182))
    (fun h161 => L303 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h120 h161 h64)

theorem t4003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit107 (r2090 m) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h7)) h180 (Seeds.swap_last h16))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t4002 ctx m h0 h7 h16 h27 h32 h64 h80 h120 h139 h182)
    (fun h183 => Seeds.five13 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => L303 ctx (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h80 h0 (Seeds.swap_last (Seeds.swap_first h120)) h184 h27)
    (fun h185 => ctx.cL134 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h27) h185)

theorem t4004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3999 ctx m h0 h7 h16 h27 h31 h64 h80 h120 h139)
    (fun h32 => t4003 ctx m h0 h7 h16 h27 h32 h64 h80 h120 h139)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL278 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h139 (Seeds.swap_last (Seeds.swap_first h64)))

theorem t4005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h64 : W64 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t4004 ctx m h0 h7 h16 h27 h64 h80 h120 h139)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL276 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h83 => Seeds.unit6 (r1152 m) (Seeds.swap_last h139) h16 h83)

theorem L308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h64 : W64 m) (h120 : W120 m) (h139 : W139 m) : False :=
  t4005 ctx m h0 h7 h16 h27 h64 h120 h139

theorem t4006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.six4 (r3326 m) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h42))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => ctx.cL70 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h97) (Seeds.swap_first h7))

theorem t4007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => t4006 ctx m h0 h7 h16 h28 h42 h70 h81 h97)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4008 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) : False :=
  branch20 m
    (fun h120 => Seeds.six14 (r1860 m) h42 (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82))
    (fun h121 => Seeds.unit66 (r1519 m) (Seeds.swap_first h121) (Seeds.swap_last h42) (Seeds.swap_last h97) (Seeds.swap_last h65))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h97 : W97 m) : False :=
  branch11 m
    (fun h66 => t4008 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h82 h97)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => t4007 ctx m h0 h7 h16 h28 h31 h42 h65 h81 h97)
    (fun h82 => t4009 ctx m h0 h7 h16 h28 h31 h42 h65 h82 h97)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL241 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h42 (Seeds.swap_first h16) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL103 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h121 h141)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h100 : W100 m) (h143 : W143 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit98 (r2530 m) (Seeds.swap_last h100) h158 (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h28)) h16 (Seeds.swap_last h143))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.five36 (r2472 m) (Seeds.swap_last h131) (Seeds.swap_last h65) (Seeds.swap_first h158) h79 (Seeds.swap_last h42))

theorem t4013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL165 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h0))
    (fun h181 => ctx.cL194 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 h66 h65 (Seeds.swap_first h181) h7)
    (fun h182 => t4012 ctx m h0 h7 h16 h28 h31 h42 h65 h79 h100 h143 h158 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t4011 ctx m h0 h7 h16 h28 h31 h42 h65 h79 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => t4013 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h79 h100 h143 h158)

theorem t4015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.six80 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h16)) h42 (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h181 => ctx.cL194 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 h66 h65 (Seeds.swap_first h181) h7)
    (fun h182 => Seeds.five2 (r3024 m) (Seeds.swap_first h124) (Seeds.swap_first h28) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))

theorem t4016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.six52 (r1160 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h139) (Seeds.swap_first h42) (Seeds.swap_last h120))
    (fun h121 => Seeds.six66 (r3276 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t4015 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h81 h100 h124 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t4016 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h81 h100 h139 h158)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)

theorem t4018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4014 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h79 h100 h158)
    (fun h80 => Seeds.six4 (r3926 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h81 => t4017 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h81 h100 h158)
    (fun h82 => ctx.cL8 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL59 (r438 m) (Seeds.swap_last h79) h42 (Seeds.swap_first h100) (Seeds.swap_first h65) h69 (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h80 => Seeds.six4 (r3926 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h81 => Seeds.five20 (r1758 m) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h81) h100 (Seeds.swap_last h28))
    (fun h82 => ctx.cL8 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t4018 ctx m h0 h7 h16 h28 h31 h42 h65 h66 h100 h158)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t4019 ctx m h0 h7 h16 h28 h31 h42 h65 h69 h100 h158)
    (fun h70 => ctx.cL197 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h158) h65 (Seeds.swap_last h42))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h100 : W100 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL68 m h0 h7 h28 h65 h120 h161)
    (fun h121 => ctx.cL103 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h121 h141)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL66 (r4158 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h65))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h100 : W100 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.five35 (r846 m) (Seeds.swap_first h0) h139 h31 h161 h100)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t4021 ctx m h0 h7 h16 h28 h31 h42 h65 h100 h141 h161)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h100 : W100 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t4020 ctx m h0 h7 h16 h28 h31 h42 h65 h100 h158)
    (fun h159 => Seeds.unit52 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h42) (Seeds.swap_first h31))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => t4022 ctx m h0 h7 h16 h28 h31 h42 h65 h100 h161)

theorem t4024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t4010 ctx m h0 h7 h16 h28 h31 h42 h65 h97)
    (fun h98 => ctx.cL103 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h31 h7 (Seeds.swap_last h98) (Seeds.swap_first h65))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t4023 ctx m h0 h7 h16 h28 h31 h42 h65 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem L104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) : False :=
  t4024 ctx m h0 h7 h16 h28 h31 h42 h65

theorem t4025 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t4026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL123 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65)
    (fun h121 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h124 => t4025 ctx m h0 h7 h16 h35 h42 h65 h80 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch26 m
    (fun h156 => t4026 ctx m h0 h7 h16 h28 h35 h42 h65 h80 h96 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h159 => Seeds.unit72 (r1432 m) h159 (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h96)) h16 (Seeds.swap_last h28))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL227 (r1088 m) h28 (Seeds.swap_first h42) h161 (Seeds.swap_last (Seeds.swap_first h0)) h96 (Seeds.swap_last h80))

theorem t4028 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL107 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_first h96) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h182 => Seeds.five21 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h185 => Seeds.unit64 (r102 m) h96 h121 h7 h138 h65 h35 (Seeds.swap_last h185))

theorem t4029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t4028 ctx m h7 h16 h35 h65 h80 h96 h121 h138)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h124 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r871 m) (Seeds.swap_first h43) (Seeds.swap_first h66) h182 h143)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL73 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h80) (Seeds.swap_first h65) (Seeds.swap_first h35) (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL107 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_first h96) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h182 => t4030 ctx m h0 h16 h28 h35 h43 h65 h80 h96 h143 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch23 m
    (fun h138 => t4029 ctx m h0 h7 h16 h28 h35 h65 h80 h96 h138)
    (fun h139 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => t4031 ctx m h0 h7 h16 h28 h35 h43 h65 h80 h96 h143)

theorem t4033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch7 m
    (fun h42 => t4027 ctx m h0 h7 h16 h28 h35 h42 h65 h80 h96)
    (fun h43 => t4032 ctx m h0 h7 h16 h28 h35 h43 h65 h80 h96)
    (fun h44 => ctx.cL246 m h0 h7 h28 h35 h44 h65)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t4034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) : False :=
  branch16 m
    (fun h96 => t4033 ctx m h0 h7 h16 h28 h35 h65 h80 h96)
    (fun h97 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem L273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) : False :=
  t4034 ctx m h0 h7 h16 h28 h35 h65 h80

theorem t4035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h159 => ctx.cL302 (r3446 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t4036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r205 m) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h180) (Seeds.swap_first h65))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t4035 ctx m h0 h7 h28 h35 h65 h98 h121 h126 h185)

theorem t4037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit66 (r1519 m) (Seeds.swap_first h121) (Seeds.swap_last h42) (Seeds.swap_last h97) (Seeds.swap_last h65))
    (fun h98 => t4036 ctx m h0 h7 h16 h28 h35 h65 h98 h121 h126)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4038 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h126 : W126 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit59 (r950 m) (Seeds.swap_last h98) h126 h161 (Seeds.swap_first h0) h141)
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL261 m h0 h7 h16 h28 h123 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h159 => ctx.cL92 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) h184 (Seeds.swap_last (Seeds.swap_first h0)) h159 h98 (Seeds.swap_last h35))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t4038 ctx m h0 h7 h16 h35 h65 h98 h126 h161)

theorem t4040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r205 m) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h180) (Seeds.swap_first h65))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => ctx.cL192 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) h182 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t4039 ctx m h0 h7 h16 h28 h35 h65 h98 h123 h126 h184)
    (fun h185 => ctx.cL32 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h7) (Seeds.swap_last h35) (Seeds.swap_first h42))

theorem t4041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit100 (r1550 m) (Seeds.swap_last (Seeds.swap_first h65)) h42 (Seeds.swap_last h123) (Seeds.swap_first h126) h97)
    (fun h98 => t4040 ctx m h0 h7 h16 h28 h35 h42 h65 h98 h123 h126)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => L273 ctx m h0 h7 h16 h28 h35 h65 h80)
    (fun h81 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h82 => Seeds.six49 (r3758 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h82)) h124 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L150 ctx, L303 ctx, L275 ctx, L308 ctx, L104 ctx, L273 ctx, t4037 ctx, t4041 ctx, t4042 ctx⟩

end SevenDirections.Checked.B50
