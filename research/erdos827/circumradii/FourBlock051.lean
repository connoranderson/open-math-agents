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
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 52. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B51

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL120 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W158 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL256 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W123 m → W158 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL33 : ∀ m : Model G, W0 m → W7 m → W32 m → W125 m → W140 m → W180 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL104 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W65 m → False
  ct4037 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W65 m → W121 m → W126 m → False
  ct4041 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W65 m → W123 m → W126 m → False
  ct4042 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W65 m → W124 m → W126 m → W139 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL176 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W98 m → False
  cL155 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W130 m → False
  cL178 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W69 m → W123 m → False
  cL129 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → W130 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  ct4119 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W33 m → W44 m → W65 m → W124 m → W142 m → False

theorem t4043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.ct4042 m h0 h7 h16 h28 h35 h42 h65 h124 h126 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t4044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.ct4037 m h0 h7 h16 h28 h35 h42 h65 h121 h126)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.ct4041 m h0 h7 h16 h28 h35 h42 h65 h123 h126)
    (fun h124 => t4043 ctx m h0 h7 h16 h28 h35 h42 h65 h124 h126)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h126 : W126 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL57 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h161) (Seeds.swap_first h7) h28)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r434 m) (Seeds.swap_last h43) h96 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h159 => ctx.cL20 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t4045 ctx m h0 h7 h16 h28 h35 h43 h65 h126 h161)

theorem t4047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r205 m) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h180) (Seeds.swap_first h65))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL278 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h43) (Seeds.swap_last h0))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => t4047 ctx m h0 h7 h28 h43 h65 h98 h124 h126 h143)

theorem t4049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.five13 (r2318 m) (Seeds.swap_first h121) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h98) (Seeds.swap_first h43))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL42 m h0 h7 h16 h28 h43 h123)
    (fun h124 => t4048 ctx m h0 h7 h16 h28 h35 h43 h65 h98 h124 h126)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => t4046 ctx m h0 h7 h16 h28 h35 h43 h65 h96 h126)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t4049 ctx m h0 h7 h16 h28 h35 h43 h65 h98 h126)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => t4044 ctx m h0 h7 h16 h28 h35 h42 h65 h126)
    (fun h43 => t4050 ctx m h0 h7 h16 h28 h35 h43 h65 h126)
    (fun h44 => ctx.cL246 m h0 h7 h28 h35 h44 h65)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L122 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h126 : W126 m) : False :=
  t4051 ctx m h0 h7 h16 h28 h35 h65 h126

theorem t4052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL104 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h7 (Seeds.swap_last h42) h70)
    (fun h32 => Seeds.six11 (r3782 m) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h33 => Seeds.unit6 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit61 (r1363 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h99)) h79)

theorem t4053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h141 : W141 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL256 m h0 h7 h28 h70 h123 h158)
    (fun h124 => Seeds.five21 (r392 m) h79 h70 h0 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h125 => ctx.cL233 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_first h141) (Seeds.swap_last h16))

theorem t4054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => t4053 ctx m h0 h7 h16 h28 h61 h70 h79 h100 h141 h158 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL247 (r2604 m) (Seeds.swap_last h183) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h79)) h42)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.six74 (r918 m) (Seeds.swap_first h61) (Seeds.swap_first h100) h158 (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_first h185) (Seeds.swap_last h28))

theorem t4055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4054 ctx m h0 h7 h16 h28 h42 h61 h70 h79 h100 h141 h158)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))

theorem t4056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t4055 ctx m h0 h7 h16 h28 h42 h70 h79 h100 h126 h141 h158)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL246 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h16)) h79 (Seeds.swap_last h141) h0)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL276 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h16 h131 h70)

theorem t4057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t4056 ctx m h0 h7 h16 h28 h33 h42 h70 h79 h100 h141 h158)
    (fun h142 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h143 => Seeds.six5 (r1014 m) (Seeds.swap_last h100) h33 h143 (Seeds.swap_last h16) h158 (Seeds.swap_last h28))

theorem t4058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL104 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h7 (Seeds.swap_last h42) h70)
    (fun h32 => Seeds.six11 (r3782 m) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h33 => t4057 ctx m h0 h7 h16 h28 h33 h42 h70 h79 h100 h158)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t4059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t4052 ctx m h0 h7 h16 h28 h42 h70 h79 h99 h158)
    (fun h100 => t4058 ctx m h0 h7 h16 h28 h42 h70 h79 h100 h158)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h99 : W99 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL256 m h0 h7 h28 h70 h123 h158)
    (fun h124 => ctx.cL143 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h0))
    (fun h125 => Seeds.six49 (r4128 m) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h99)))

theorem t4061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h99 : W99 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4060 ctx m h0 h7 h28 h61 h70 h99 h158)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h100 : W100 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.six76 (r3720 m) h28 (Seeds.swap_last h181) (Seeds.swap_first h158) (Seeds.swap_first h0) (Seeds.swap_first h80) (Seeds.swap_first h100) h121 (Seeds.swap_first h16) (Seeds.swap_first h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL256 m h0 h7 h28 h70 h123 h158)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.five40 (r1682 m) (Seeds.swap_last h70) (Seeds.swap_last h65) (Seeds.swap_last h180) (Seeds.swap_last h16) (Seeds.swap_last h28))
    (fun h181 => t4062 ctx m h0 h7 h16 h28 h65 h70 h80 h100 h158 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL311 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_first h185) (Seeds.swap_last h42) (Seeds.swap_first h158) (Seeds.swap_last h65))

theorem t4064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL8 (r558 m) (Seeds.swap_last h80) (Seeds.swap_last h42) (Seeds.swap_first h100) h63)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t4063 ctx m h0 h7 h16 h28 h42 h65 h70 h80 h100 h158)

theorem t4065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h97 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t4061 ctx m h0 h7 h28 h70 h99 h158)
    (fun h100 => t4064 ctx m h0 h7 h16 h28 h42 h70 h80 h100 h158)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h100 : W100 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL256 m h0 h7 h28 h70 h123 h158)
    (fun h124 => Seeds.five32 (r890 m) h139 h124 h33 h70 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h125 => ctx.cL62 m h0 h7 h42 h100 h125 h139)

theorem t4067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h100 : W100 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL104 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h7 (Seeds.swap_last h42) h70)
    (fun h32 => ctx.cL276 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h158) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h33 => t4066 ctx m h0 h7 h28 h33 h42 h61 h70 h100 h139 h158)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t4068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h100 : W100 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4067 ctx m h0 h7 h16 h28 h42 h61 h70 h100 h139 h158)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL197 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) h70 h42)

theorem t4069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h97 => Seeds.six4 (r3326 m) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h42))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL8 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => t4068 ctx m h0 h7 h16 h28 h42 h70 h81 h100 h139 h158)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t4069 ctx m h0 h7 h16 h28 h42 h70 h81 h139 h158)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h143 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)

theorem t4071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4059 ctx m h0 h7 h16 h28 h42 h70 h79 h158)
    (fun h80 => t4065 ctx m h0 h7 h16 h28 h42 h70 h80 h158)
    (fun h81 => t4070 ctx m h0 h7 h16 h28 h42 h70 h81 h158)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem L124 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h158 : W158 m) : False :=
  t4071 ctx m h0 h7 h16 h28 h42 h70 h158

theorem t4072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL103 m h0 h7 h16 h28 h126 h160)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five21 (r3240 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t4073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL216 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h47) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h0)) h16)
    (fun h160 => t4072 ctx m h0 h7 h16 h28 h31 h47 h65 h121 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h127 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five21 (r3240 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))
    (fun h131 => ctx.cL98 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0) (Seeds.swap_last h47) (Seeds.swap_last h28))

theorem t4075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL219 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h65)) h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL216 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h47) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h0)) h16)
    (fun h160 => t4074 ctx m h0 h7 h16 h28 h31 h47 h65 h98 h124 h138 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4076 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h127 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five21 (r3240 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))
    (fun h131 => Seeds.five21 (r536 m) h98 h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t4077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t4075 ctx m h0 h7 h16 h28 h31 h47 h65 h98 h124 h138)
    (fun h139 => t4076 ctx m h0 h7 h16 h31 h47 h65 h98 h124 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL14 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t4078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch20 m
    (fun h120 => ctx.cL107 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_first h47) (Seeds.swap_first h28) h65 h120)
    (fun h121 => t4073 ctx m h0 h7 h16 h28 h31 h47 h65 h98 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t4077 ctx m h0 h7 h16 h28 h31 h47 h65 h98 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit107 (r2839 m) (Seeds.swap_last h47) h138 (Seeds.swap_first h33) h65 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h139 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL240 m h0 h7 h28 h47 h141 h160)
    (fun h142 => ctx.cL14 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t4080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL103 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 h126 (Seeds.swap_last h28) h16 h7)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit80 (r2421 m) h98 (Seeds.swap_last (Seeds.swap_first h28)) h81 (Seeds.swap_last h160) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => t4079 ctx m h0 h7 h16 h28 h33 h47 h65 h81 h130 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t4081 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL150 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h47 (Seeds.swap_first h28) (Seeds.swap_first h16) h0)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t4080 ctx m h0 h7 h16 h28 h33 h47 h65 h81 h98 h160)
    (fun h82 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4082 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL216 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h47) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h0)) h16)
    (fun h160 => t4081 ctx m h0 h7 h16 h28 h33 h47 h65 h98 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4078 ctx m h0 h7 h16 h28 h31 h47 h65 h98)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => t4082 ctx m h0 h7 h16 h28 h33 h47 h65 h98)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L176 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h98 : W98 m) : False :=
  t4083 ctx m h0 h7 h16 h28 h47 h65 h98

theorem t4084 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h130 : W130 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit107 (r2137 m) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h7) h130 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h97 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h98 => L176 ctx m h0 h7 h16 h28 h47 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4085 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => Seeds.six33 (r746 m) h28 h66 h33 h181 h139 h65 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL117 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h47)) h184)
    (fun h185 => t4084 ctx m h0 h7 h16 h28 h33 h47 h65 h130 h139 h185)

theorem t4086 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit107 (r2137 m) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h7) h130 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h97 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => L176 ctx m h0 h7 h16 h28 h47 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.six25 (r2670 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h47)) h100 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4087 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t4086 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h130 h141 h158)
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => ctx.cL197 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h160) (Seeds.swap_first h0))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4088 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit107 (r2839 m) (Seeds.swap_last h47) h138 (Seeds.swap_first h33) h65 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h139 => t4085 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h130 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t4087 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h130 h141)
    (fun h142 => ctx.cL14 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t4089 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => t4088 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h130)
    (fun h67 => ctx.cL177 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h65) h16 (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five21 (r3240 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => t4089 ctx m h0 h7 h16 h28 h33 h47 h65 h130)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L155 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h130 : W130 m) : False :=
  t4090 ctx m h0 h7 h16 h28 h47 h65 h130

theorem t4091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.six29 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h32) h47 (Seeds.swap_first h69) (Seeds.swap_first h181) (Seeds.swap_first h97))
    (fun h182 => ctx.cL192 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) h182 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL120 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) h47)
    (fun h185 => ctx.cL191 m h0 h7 h16 h28 h123 h185)

theorem t4092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t4091 ctx m h0 h7 h16 h28 h32 h47 h65 h69 h97 h123)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4093 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t4092 ctx m h0 h7 h16 h28 h32 h47 h65 h69 h123)

theorem t4094 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => t4093 ctx m h0 h7 h16 h28 h32 h47 h69 h123)
    (fun h33 => ctx.cL8 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h69 : W69 m) (h123 : W123 m) : False :=
  t4094 ctx m h0 h7 h16 h28 h47 h69 h123

theorem t4095 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h98 => Seeds.six81 (r1202 m) (Seeds.swap_first h65) (Seeds.swap_last h139) h28 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h130) h16 (Seeds.swap_first h0) (Seeds.swap_first h185) (Seeds.swap_last h67) (Seeds.swap_last h81))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL33 (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h120) (Seeds.swap_last h100) (Seeds.swap_first h81) (Seeds.swap_last h67))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4096 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => t4095 ctx m h0 h16 h28 h33 h42 h65 h67 h81 h120 h130 h139 h185)

theorem t4097 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h160 => t4096 ctx m h0 h16 h28 h33 h42 h65 h67 h81 h120 h130 h139 h160)
    (fun h161 => ctx.cL32 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h161) (Seeds.swap_first h7) (Seeds.swap_last h28))

theorem t4098 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h98 => Seeds.six6 (r1832 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h67))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL8 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4099 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => ctx.cL143 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last h139) (Seeds.swap_first h80) (Seeds.swap_first h0) (Seeds.swap_last h65))
    (fun h81 => t4097 ctx m h0 h7 h16 h28 h33 h42 h65 h67 h81 h120 h130 h139)
    (fun h82 => t4098 ctx m h0 h7 h16 h28 h33 h65 h67 h82 h139)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4100 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL270 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h0) (Seeds.swap_last h65))
    (fun h139 => t4099 ctx m h0 h7 h16 h28 h33 h42 h65 h67 h120 h130 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL86 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 h130 (Seeds.swap_first h67) (Seeds.swap_last h28) (Seeds.swap_last h33))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL274 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h7 (Seeds.swap_first h143) h65)

theorem t4101 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL143 (r128 m) h7 h16 h67 h121 h185)

theorem t4102 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t4101 ctx m h7 h16 h28 h65 h67 h81 h121 h130)
    (fun h82 => ctx.cL218 m h0 h7 h28 h67 h82 h98)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit66 (r1519 m) (Seeds.swap_first h121) (Seeds.swap_last h42) (Seeds.swap_last h97) (Seeds.swap_last h65))
    (fun h98 => t4102 ctx m h0 h7 h16 h28 h65 h67 h98 h121 h130)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.six1 (r924 m) (Seeds.swap_last (Seeds.swap_first h100)) h67 (Seeds.swap_last h16) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h33))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => t4100 ctx m h0 h7 h16 h28 h33 h42 h65 h67 h120 h130)
    (fun h121 => t4103 ctx m h0 h7 h16 h28 h33 h42 h65 h67 h121 h130)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL254 m h0 h7 h16 h28 h67 h123)
    (fun h124 => ctx.cL197 m h0 h7 h16 h28 h67 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4105 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL249 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h43 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL229 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h43) (Seeds.swap_first h100) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t4104 ctx m h0 h7 h16 h28 h33 h42 h65 h67 h130)
    (fun h43 => t4105 ctx m h0 h7 h16 h28 h33 h43 h65 h67 h130)
    (fun h44 => ctx.cL209 m h0 h7 h28 h44 h65 h67)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL177 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h65) h16 (Seeds.swap_last h67))

theorem t4107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => t4106 ctx m h0 h7 h16 h28 h33 h65 h67 h130)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL265 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h67) h28 (Seeds.swap_last h65))

theorem L129 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h130 : W130 m) : False :=
  t4107 ctx m h0 h7 h16 h28 h65 h67 h130

theorem t4108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL104 m h0 h7 h16 h28 h31 h42 h65)
    (fun h32 => Seeds.five2 (r846 m) (Seeds.swap_first h0) (Seeds.swap_last h120) h130 h32)
    (fun h33 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL147 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h69) (Seeds.swap_first h7) (Seeds.swap_last h65))

theorem t4109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => Seeds.six4 (r1860 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) h42 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66) h0)
    (fun h67 => L129 ctx m h0 h7 h16 h28 h65 h67 h130)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t4108 ctx m h0 h7 h16 h28 h42 h65 h69 h120 h130)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL141 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h66) (Seeds.swap_last h0))
    (fun h185 => Seeds.six17 (r3854 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h43) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t4111 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => t4110 ctx m h0 h7 h16 h28 h43 h65 h66 h81 h120 h130 h139)
    (fun h67 => L129 ctx m h0 h7 h16 h28 h65 h67 h130)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4112 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six49 (r3432 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h32 => Seeds.five2 (r846 m) (Seeds.swap_first h0) (Seeds.swap_last h120) h130 h32)
    (fun h33 => Seeds.six17 (r2186 m) (Seeds.swap_first h33) h43 h65 (Seeds.swap_first h120) h139 h7 (Seeds.swap_last h28))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))

theorem t4113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL143 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last h139) (Seeds.swap_first h80) (Seeds.swap_first h0) (Seeds.swap_last h65))
    (fun h81 => t4111 ctx m h0 h7 h16 h28 h43 h65 h81 h120 h130 h139)
    (fun h82 => t4112 ctx m h0 h7 h16 h28 h43 h65 h82 h120 h130 h139)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4114 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h130 : W130 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1331 m) h43 h66 (Seeds.swap_first h181))
    (fun h67 => L129 ctx m h0 h7 h16 h28 h65 h67 h130)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit66 (r489 m) h65 (Seeds.swap_first h143) (Seeds.swap_first h130) (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4115 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => t4114 ctx m h0 h7 h16 h28 h43 h65 h130 h143 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.six67 (r3414 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h143) (Seeds.swap_last h96) (Seeds.swap_first h0))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t4115 ctx m h0 h7 h16 h28 h43 h65 h98 h120 h130 h143)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL80 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h143) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4117 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t4113 ctx m h0 h7 h16 h28 h43 h65 h120 h130 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => t4116 ctx m h0 h7 h16 h28 h43 h65 h120 h130 h143)

theorem t4118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t4109 ctx m h0 h7 h16 h28 h42 h65 h120 h130)
    (fun h43 => t4117 ctx m h0 h7 h16 h28 h43 h65 h120 h130)
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => L155 ctx m h0 h7 h16 h28 h47 h65 h130)

theorem L187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) : False :=
  t4118 ctx m h0 h7 h16 h28 h65 h120 h130

theorem t4119 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h124 : W124 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL139 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h129))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => ctx.cL238 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) h131 (Seeds.swap_last h28) (Seeds.swap_last h124) (Seeds.swap_first h44) h7)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L122 ctx, L124 ctx, L176 ctx, L155 ctx, L178 ctx, L129 ctx, L187 ctx, t4119 ctx⟩

end SevenDirections.Checked.B51
