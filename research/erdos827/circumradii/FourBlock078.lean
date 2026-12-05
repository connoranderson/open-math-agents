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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 79. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B78

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL269 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W42 m → W161 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL156 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W65 m → W66 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL169 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → W130 m → W140 m → False
  cL58 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W66 m → W96 m → W129 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL518 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W142 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL526 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W130 m → W185 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  cL330 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → W125 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL454 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W182 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL492 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W64 m → W160 m → False
  cL466 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W64 m → W131 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL663 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W79 m → W126 m → False
  cL678 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W80 m → W127 m → False
  cL359 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → W160 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL482 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W158 m → False
  cL679 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W158 m → W182 m → False
  ct6169 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W121 m → W126 m → W143 m → W160 m → False
  ct6171 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W80 m → W121 m → W126 m → W143 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL605 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W143 m → W160 m → False
  cL470 : ∀ m : Model G, W0 m → W7 m → W26 m → W128 m → W142 m → W180 m → False
  cL502 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W100 m → W141 m → False
  cL535 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W100 m → W185 m → False
  cL335 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → W158 m → False
  cL711 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W82 m → W161 m → False
  cL589 : ∀ m : Model G, W0 m → W7 m → W27 m → W67 m → W98 m → W181 m → False
  cL471 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W79 m → W101 m → False
  ct6242 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W63 m → W67 m → W120 m → W129 m → False
  ct6245 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W65 m → W67 m → W97 m → W120 m → W129 m → False
  ct6247 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W65 m → W67 m → W120 m → W129 m → False

theorem t6172 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL286 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_first h143) (Seeds.swap_last h63) (Seeds.swap_last h81))
    (fun h64 => ctx.cL243 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h143) (Seeds.swap_last h160))
    (fun h65 => ctx.cL714 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h143) h17 (Seeds.swap_last (Seeds.swap_first h160)))

theorem t6173 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit59 (r1076 m) (Seeds.swap_last h79) h121 (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h0)) h160)
    (fun h80 => ctx.ct6171 m h0 h7 h17 h26 h80 h121 h126 h143 h160)
    (fun h81 => t6172 ctx m h0 h7 h17 h26 h81 h121 h126 h143 h160)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t6174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit60 (r2766 m) (Seeds.swap_last h26) (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => ctx.ct6169 m h0 h7 h16 h26 h121 h126 h143 h160)
    (fun h17 => t6173 ctx m h0 h7 h17 h26 h121 h126 h143 h160)

theorem t6175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t6174 ctx m h0 h7 h26 h121 h126 h143 h160)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem L605 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  t6175 ctx m h0 h7 h26 h126 h143 h160

theorem t6176 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h61 : W61 m) (h68 : W68 m) (h101 : W101 m) (h128 : W128 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => ctx.cL622 (r1998 m) (Seeds.swap_last h142) (Seeds.swap_last h81) (Seeds.swap_last h180) (Seeds.swap_first h128) (Seeds.swap_first h68) h61)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => ctx.cL157 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) h83 (Seeds.swap_last h142) (Seeds.swap_last h128))

theorem t6177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h61 : W61 m) (h68 : W68 m) (h128 : W128 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h100 => ctx.cL465 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_first h128) (Seeds.swap_first h68) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h7))
    (fun h101 => t6176 ctx m h0 h7 h15 h26 h61 h68 h101 h128 h142 h180)

theorem t6178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h128 : W128 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6177 ctx m h0 h7 h15 h26 h61 h68 h128 h142 h180)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cL350 m h0 h7 h26 h64 h128 h180)
    (fun h65 => ctx.cL506 (r126 m) h7 h0 (Seeds.swap_first h65) h142 h128)

theorem t6179 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h128 : W128 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t6178 ctx m h0 h7 h15 h26 h68 h128 h142 h180)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t6180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h128 : W128 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t6179 ctx m h0 h7 h15 h26 h128 h142 h180)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h128 : W128 m) (h142 : W142 m) (h180 : W180 m) : False :=
  t6180 ctx m h0 h7 h26 h128 h142 h180

theorem t6181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h80 : W80 m) (h100 : W100 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h42) h100)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => ctx.cL20 (r3674 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h100) h27)
    (fun h45 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h46 => ctx.cL236 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h46 (Seeds.swap_first h141) (Seeds.swap_last h80))
    (fun h47 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))

theorem t6182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h80 => t6181 ctx m h0 h7 h27 h80 h100 h120 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL20 (r2528 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t6183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h100 : W100 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t6182 ctx m h0 h7 h27 h65 h100 h120 h141)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h100 : W100 m) (h141 : W141 m) : False :=
  t6183 ctx m h0 h7 h27 h65 h100 h141

theorem t6184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL359 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h65 (Seeds.swap_last h185))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL231 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h100) (Seeds.swap_last h0))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h100 : W100 m) (h185 : W185 m) : False :=
  t6184 ctx m h0 h7 h27 h65 h100 h185

theorem t6185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h96 : W96 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.six74 (r1812 m) (Seeds.swap_last (Seeds.swap_first h158)) h32 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) h96 (Seeds.swap_last h129))
    (fun h67 => ctx.cL134 m h0 h7 h16 h32 h67 h124)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.six5 (r3638 m) h0 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h16) (Seeds.swap_first h70))
    (fun h71 => ctx.cL47 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h158))

theorem t6186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => t6185 ctx m h0 h7 h16 h32 h96 h124 h129 h138 h158)
    (fun h97 => Seeds.unit100 (r1555 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h138)) h124 h32)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1250 m) h158 h27 (Seeds.swap_first h100))
    (fun h101 => ctx.cL233 (r4044 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t6187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => t6186 ctx m h0 h7 h16 h27 h32 h65 h124 h129 h138 h158 h184)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t6188 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL281 m h0 h7 h14 h27 h65 h158)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t6187 ctx m h0 h7 h16 h27 h65 h124 h129 h138 h158 h184)
    (fun h17 => ctx.cL439 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h129 (Seeds.swap_last h17) (Seeds.swap_first h184))

theorem t6189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six66 (r2664 m) h184 h65 (Seeds.swap_last h124) (Seeds.swap_first h27) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h138))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => t6188 ctx m h0 h7 h27 h65 h124 h129 h138 h158 h184)
    (fun h130 => ctx.cL14 (r1010 m) (Seeds.swap_last h27) h158 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL306 (r3782 m) (Seeds.swap_first h158) (Seeds.swap_first h131) (Seeds.swap_last h138) (Seeds.swap_last h27) (Seeds.swap_first h7) (Seeds.swap_last h65))

theorem t6190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit66 (r199 m) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h181) h65)
    (fun h182 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t6189 ctx m h0 h7 h27 h65 h124 h138 h158 h184)
    (fun h185 => ctx.cL182 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 h158 (Seeds.swap_last h185))

theorem t6191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t6190 ctx m h0 h7 h27 h65 h124 h138 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h138 : W138 m) (h158 : W158 m) : False :=
  t6191 ctx m h0 h7 h27 h65 h138 h158

theorem t6192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit82 (r4860 m) h0 (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_first h127) (Seeds.swap_first h31) (Seeds.swap_last h82))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL164 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h0 (Seeds.swap_first h130) (Seeds.swap_first h161))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6193 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h181 => ctx.cL331 (r1994 m) (Seeds.swap_last h82) (Seeds.swap_last h181) h0 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h35))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL289 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h43) (Seeds.swap_last h35))
    (fun h184 => Seeds.unit107 (r1377 m) h184 (Seeds.swap_first h66) h138 (Seeds.swap_last h27) (Seeds.swap_first h14))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6194 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t6193 ctx m h0 h14 h27 h35 h43 h66 h82 h124 h130 h138 h161)
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL482 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 h45 (Seeds.swap_last h130) (Seeds.swap_last h124))
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.six24 (r1934 m) h82 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h27) h61 (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h43 => Seeds.six35 (r3372 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7) (Seeds.swap_last h61))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL482 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 h45 (Seeds.swap_last h130) (Seeds.swap_last h124))
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6196 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h130 : W130 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6195 ctx m h0 h7 h14 h27 h35 h61 h66 h82 h124 h130 h161)
    (fun h62 => ctx.cL454 (r168 m) (Seeds.swap_last h7) h62 h82 h0 h27 h161)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))

theorem t6197 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t6194 ctx m h0 h7 h14 h27 h35 h66 h82 h124 h130 h138 h161)
    (fun h139 => t6196 ctx m h0 h7 h14 h27 h35 h66 h82 h98 h124 h130 h139 h161)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL591 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 h66 (Seeds.swap_first h27) h14 (Seeds.swap_last h7))
    (fun h97 => ctx.cL236 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h97) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h98 => t6197 ctx m h0 h7 h14 h27 h35 h66 h82 h98 h124 h130 h161)
    (fun h99 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6199 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL679 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h127) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => ctx.cL20 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h130 => t6198 ctx m h0 h7 h14 h27 h35 h66 h82 h124 h130 h161)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL591 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 h66 (Seeds.swap_first h27) h14 (Seeds.swap_last h7))
    (fun h97 => ctx.cL236 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h97) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h98 => Seeds.six72 (r1934 m) (Seeds.swap_last (Seeds.swap_first h161)) h82 (Seeds.swap_last (Seeds.swap_first h66)) h64 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h99 => ctx.cL492 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h161) h99 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h82))
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL431 (r158 m) h66 h61 h0 (Seeds.swap_last h14) (Seeds.swap_first h27) (Seeds.swap_last h125))
    (fun h62 => ctx.cL454 (r168 m) (Seeds.swap_last h7) h62 h82 h0 h27 h161)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => t6200 ctx m h0 h7 h14 h27 h35 h64 h66 h82 h125 h161)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit72 (r2082 m) (Seeds.swap_last (Seeds.swap_first h14)) h27 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL659 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_last h35) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t6199 ctx m h0 h7 h14 h27 h35 h66 h82 h124 h161)
    (fun h125 => t6201 ctx m h0 h7 h14 h27 h35 h66 h82 h125 h161)

theorem t6203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6192 ctx m h0 h7 h14 h31 h66 h82 h161)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t6202 ctx m h0 h7 h14 h27 h35 h66 h82 h161)

theorem t6204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL138 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h15 h139)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL617 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h15 h66)
    (fun h125 => ctx.cL526 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h42) (Seeds.swap_first h27))

theorem t6205 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL169 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 h139 h42 h27 h31)
    (fun h32 => ctx.cL269 m h0 h7 h15 h27 h32 h42 h161)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t6204 ctx m h0 h7 h15 h27 h35 h42 h66 h82 h139)

theorem t6206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.six7 (r998 m) (Seeds.swap_first h43) (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h15) h120 h139)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL617 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h15 h66)
    (fun h125 => Seeds.unit107 (r2852 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h35) h125 h66)

theorem t6207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h43 : W43 m) (h66 : W66 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL236 (r252 m) h31 (Seeds.swap_last h0) h66 h43 (Seeds.swap_first h82) (Seeds.swap_last h139))
    (fun h32 => Seeds.unit6 (r444 m) (Seeds.swap_last h43) (Seeds.swap_last h32) (Seeds.swap_last h161))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t6206 ctx m h0 h7 h15 h27 h35 h43 h66 h82 h139)

theorem t6208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t6205 ctx m h0 h7 h15 h27 h42 h66 h82 h139 h161)
    (fun h43 => t6207 ctx m h0 h7 h15 h27 h43 h66 h82 h139 h161)
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL5 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 h45 h161)
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL431 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_first h0) (Seeds.swap_last h27))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL659 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_last h35) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL663 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h66)) h161)

theorem t6210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL431 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h141) h0 (Seeds.swap_last h31))
    (fun h32 => Seeds.five7 (r3086 m) h161 (Seeds.swap_first h141) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t6209 ctx m h0 h7 h27 h35 h66 h82 h141 h161)

theorem t6211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t6208 ctx m h0 h7 h15 h27 h66 h82 h139 h161)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => t6210 ctx m h0 h7 h15 h27 h66 h82 h141 h161)
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL319 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h27) h66 h97 (Seeds.swap_first h82))
    (fun h98 => Seeds.six24 (r966 m) h27 h98 (Seeds.swap_first h31) h82 h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h99 => ctx.cL440 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h99 h66 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h82))
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h98 : W98 m) (h127 : W127 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.six14 (r1860 m) h42 (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL659 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_last h35) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.six21 (r3302 m) (Seeds.swap_last h161) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h66) (Seeds.swap_first h42))
    (fun h125 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t6214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h127 : W127 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL329 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h42))
    (fun h97 => ctx.cL573 (r158 m) h66 h97 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h98 => t6213 ctx m h0 h7 h16 h27 h35 h42 h66 h82 h98 h127 h139 h161)
    (fun h99 => Seeds.unit60 (r659 m) h99 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL329 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h42))
    (fun h97 => Seeds.five0 (r1838 m) h130 (Seeds.swap_last (Seeds.swap_first h66)) h161 (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.six4 (r288 m) h98 h42 h16 (Seeds.swap_last h130) h66 (Seeds.swap_last h7) h82)
    (fun h99 => Seeds.five13 (r4112 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6215 ctx m h0 h7 h16 h27 h35 h42 h61 h66 h82 h130 h161)
    (fun h62 => ctx.cL454 (r168 m) (Seeds.swap_last h7) h62 h82 h0 h27 h161)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit60 (r624 m) h64 h130 h161)
    (fun h65 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))

theorem t6217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t6214 ctx m h0 h7 h16 h27 h35 h42 h66 h82 h127 h139 h161)
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => ctx.cL584 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h82)) h129)
    (fun h130 => t6216 ctx m h0 h7 h16 h27 h35 h42 h66 h82 h130 h139 h161)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t6218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.six14 (r1860 m) h42 (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL659 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_last h35) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL663 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h66)) h161)

theorem t6219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t6217 ctx m h0 h7 h16 h27 h35 h42 h66 h82 h139 h161)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => t6218 ctx m h0 h7 h16 h27 h35 h42 h66 h82 h141 h161)
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL321 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h43)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL659 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_last h35) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.six17 (r3080 m) (Seeds.swap_first h124) (Seeds.swap_first h0) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => Seeds.unit107 (r2852 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h35) h125 h66)

theorem t6221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => ctx.cL60 (r1994 m) (Seeds.swap_last h82) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL87 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 (Seeds.swap_first h138) (Seeds.swap_first h183))
    (fun h184 => ctx.cL58 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h82 : W82 m) (h98 : W98 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit61 (r1358 m) h161 (Seeds.swap_last h27) h45 (Seeds.swap_last h98) (Seeds.swap_first h61))
    (fun h62 => ctx.cL454 (r168 m) (Seeds.swap_last h7) h62 h82 h0 h27 h161)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => t6221 ctx m h0 h7 h16 h27 h35 h45 h64 h82 h98 h138 h161)
    (fun h65 => ctx.cL143 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h45 h65 h82)

theorem t6223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h82 : W82 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL122 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 h138 (Seeds.swap_last h27) (Seeds.swap_last h7) h96 h16)
    (fun h97 => ctx.cL105 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 h138 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h35)) h16)
    (fun h98 => t6222 ctx m h0 h7 h16 h27 h35 h45 h82 h98 h138 h161)
    (fun h99 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h82 : W82 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL431 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_first h0) (Seeds.swap_last h27))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL659 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h161 (Seeds.swap_last h35) (Seeds.swap_last h82))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL500 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t6225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t6223 ctx m h0 h7 h16 h27 h35 h45 h82 h138 h161)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => t6224 ctx m h0 h7 h27 h35 h45 h82 h141 h161)
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t6219 ctx m h0 h7 h16 h27 h35 h42 h66 h82 h161)
    (fun h43 => t6220 ctx m h0 h7 h16 h27 h35 h43 h66 h82 h161)
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t6225 ctx m h0 h7 h16 h27 h35 h45 h66 h82 h161)
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6212 ctx m h0 h7 h27 h31 h66 h82 h161)
    (fun h32 => ctx.cL342 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_first h161) h27)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t6226 ctx m h0 h7 h16 h27 h35 h66 h82 h161)

theorem t6228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6203 ctx m h0 h7 h14 h27 h66 h82 h161)
    (fun h15 => t6211 ctx m h0 h7 h15 h27 h66 h82 h161)
    (fun h16 => t6227 ctx m h0 h7 h16 h27 h66 h82 h161)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem L711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h161 : W161 m) : False :=
  t6228 ctx m h0 h7 h27 h66 h82 h161

theorem t6229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL318 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h35) (Seeds.swap_last h14) (Seeds.swap_first h27) (Seeds.swap_last h7))
    (fun h15 => ctx.cL330 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 h98 (Seeds.swap_first h27) h181 (Seeds.swap_first h15))
    (fun h16 => ctx.cL704 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t6230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL452 (r168 m) (Seeds.swap_last h7) h62 h82 h0 h27 (Seeds.swap_last h98))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t6229 ctx m h0 h7 h27 h35 h65 h67 h82 h98 h181)

theorem t6231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t6230 ctx m h0 h7 h27 h35 h67 h82 h98 h181)

theorem t6232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h67 : W67 m) (h98 : W98 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h79) (Seeds.swap_first h67))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => t6231 ctx m h0 h7 h27 h67 h82 h98 h181)
    (fun h83 => Seeds.six53 (r126 m) h0 h27 h83 h67 h7 (Seeds.swap_last h98) h181)

theorem L589 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h67 : W67 m) (h98 : W98 m) (h181 : W181 m) : False :=
  t6232 ctx m h0 h7 h27 h67 h98 h181

theorem t6233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) (h128 : W128 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.five7 (r200 m) h68 h79 (Seeds.swap_first h128) (Seeds.swap_last h141) (Seeds.swap_first h120))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL518 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 (Seeds.swap_last h68))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL302 (r126 m) h7 h0 h17 h27 h101 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t6234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) (h128 : W128 m) : False :=
  branch23 m
    (fun h138 => Seeds.six86 (r2882 m) (Seeds.swap_last h27) h17 h138 h128 h0 h31)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => t6233 ctx m h0 h7 h17 h27 h68 h79 h101 h128 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL466 (r126 m) h7 h0 h17 h68 h27 (Seeds.swap_last h143))

theorem t6235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => t6234 ctx m h0 h7 h17 h27 h31 h68 h79 h101 h128)

theorem t6236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t6235 ctx m h0 h7 h27 h31 h68 h79 h101 h128)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t6237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6236 ctx m h0 h7 h27 h31 h68 h79 h101)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.cL499 (r3654 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h35) (Seeds.swap_first h101) (Seeds.swap_last h0) (Seeds.swap_first h27) h7)

theorem L471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) : False :=
  t6237 ctx m h0 h7 h27 h68 h79 h101

theorem t6238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL329 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h182 h79)
    (fun h80 => L502 ctx (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_first h159) (Seeds.swap_last h35) (Seeds.swap_first h129) (Seeds.swap_last h80))
    (fun h81 => ctx.cL342 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.six79 (r2640 m) h35 h120 h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h0) (Seeds.swap_last h28) (Seeds.swap_first h83))

theorem t6239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL539 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) (Seeds.swap_first h129) (Seeds.swap_last h28) h120 (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.six66 (r362 m) (Seeds.swap_last h97) h67 (Seeds.swap_first h35) h0 (Seeds.swap_first h28) h42 (Seeds.swap_last h158))
    (fun h159 => t6238 ctx m h0 h7 h28 h35 h42 h63 h67 h120 h129 h159 h182)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.five2 (r3074 m) h161 (Seeds.swap_first h28) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))

theorem t6240 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t6239 ctx m h0 h7 h28 h35 h42 h63 h67 h97 h120 h129 h182)
    (fun h43 => ctx.cL659 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL659 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h120) (Seeds.swap_first h46))
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t6241 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t6240 ctx m h0 h7 h28 h35 h63 h67 h97 h120 h129 h182)
    (fun h98 => ctx.cL12 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h63) (Seeds.swap_first h98))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t6242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => ctx.cL592 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h28) h120)
    (fun h181 => ctx.cL678 (r1718 m) h129 (Seeds.swap_first h120) h181 (Seeds.swap_first h67) (Seeds.swap_first h7) (Seeds.swap_last h35))
    (fun h182 => t6241 ctx m h0 h7 h28 h35 h63 h67 h120 h129 h182)
    (fun h183 => ctx.cL547 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h183) (Seeds.swap_last h28))
    (fun h184 => ctx.cL663 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h184 (Seeds.swap_first h120) h35 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => ctx.cL156 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h35 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t6243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL539 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) (Seeds.swap_first h129) (Seeds.swap_last h28) h120 (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.six5 (r1160 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h28) (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h42) (Seeds.swap_last h158))
    (fun h159 => Seeds.five21 (r902 m) (Seeds.swap_last h120) (Seeds.swap_first h159) (Seeds.swap_first h42) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL68 m h0 h7 h28 h65 h120 h161)

theorem t6244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6243 ctx m h0 h7 h14 h28 h35 h42 h65 h67 h81 h97 h120 h129)
    (fun h82 => Seeds.unit111 (r2817 m) (Seeds.swap_last h65) (Seeds.swap_first h97) (Seeds.swap_last h82) (Seeds.swap_last h35) (Seeds.swap_first h120) (Seeds.swap_first h42))
    (fun h83 => ctx.cL8 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h83))

theorem t6245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => t6244 ctx m h0 h7 h14 h28 h35 h42 h65 h67 h97 h120 h129)
    (fun h43 => ctx.cL659 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_first h43))
    (fun h44 => ctx.cL246 m h0 h7 h28 h35 h44 h65)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.five34 (r1118 m) (Seeds.swap_last h120) (Seeds.swap_last h46) h129 (Seeds.swap_first h14) (Seeds.swap_first h67))
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t6246 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.five36 (r1104 m) (Seeds.swap_last h120) (Seeds.swap_last h46) h129 (Seeds.swap_last h80) h67)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => ctx.cL8 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h83))

theorem t6247 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => Seeds.six7 (r1838 m) (Seeds.swap_first h67) (Seeds.swap_first h42) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h120)) h129)
    (fun h43 => ctx.cL659 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_first h43))
    (fun h44 => ctx.cL246 m h0 h7 h28 h35 h44 h65)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t6246 ctx m h0 h7 h15 h28 h46 h65 h67 h120 h129)
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L605 ctx, L470 ctx, L502 ctx, L535 ctx, L335 ctx, L711 ctx, L589 ctx, L471 ctx, t6242 ctx, t6245 ctx, t6247 ctx⟩

end SevenDirections.Checked.B78
