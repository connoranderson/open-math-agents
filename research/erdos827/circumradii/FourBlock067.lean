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
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 68. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B67

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL83 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W130 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL85 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W67 m → W130 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL76 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W69 m → W121 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL215 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W183 m → False
  cL224 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W80 m → False
  cL308 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W64 m → W120 m → W139 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL171 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → W161 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL710 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W101 m → W157 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL340 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W64 m → W120 m → False
  cL504 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W79 m → False
  cL371 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W124 m → W180 m → False
  cL681 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W158 m → False
  ct5302 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W66 m → W82 m → W141 m → False
  ct5304 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W45 m → W69 m → W82 m → W141 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL336 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W70 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL346 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W125 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL503 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W127 m → W185 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  ct5383 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W62 m → W122 m → W129 m → False

theorem t5305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL124 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_first h69) h61 h45 (Seeds.swap_last h183))
    (fun h184 => Seeds.five2 (r1514 m) h82 (Seeds.swap_first h7) h61 (Seeds.swap_first h184))
    (fun h185 => ctx.cL224 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) h185 (Seeds.swap_last (Seeds.swap_first h7)) h61 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h69))

theorem t5306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h62 : W62 m) (h69 : W69 m) (h82 : W82 m) (h122 : W122 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL233 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h184) (Seeds.swap_first h45) h14)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL147 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h31))
    (fun h159 => Seeds.five5 (r1998 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h160 => ctx.cL704 (r126 m) h7 h0 h82 h45 h160)
    (fun h161 => ctx.cL710 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h82) (Seeds.swap_first h69))

theorem t5307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h62 : W62 m) (h69 : W69 m) (h82 : W82 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL237 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h62) (Seeds.swap_last h183) h141)
    (fun h184 => t5306 ctx m h0 h7 h14 h29 h31 h45 h62 h69 h82 h122 h141 h184)
    (fun h185 => Seeds.unit60 (r1327 m) h14 (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t5308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h62 : W62 m) (h69 : W69 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => t5307 ctx m h0 h7 h14 h29 h31 h45 h62 h69 h82 h122 h141)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.five40 (r1952 m) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h82) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h31)))

theorem t5309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5305 ctx m h0 h7 h14 h29 h31 h45 h61 h69 h82 h141)
    (fun h62 => t5308 ctx m h0 h7 h14 h29 h31 h45 h62 h69 h82 h141)
    (fun h63 => ctx.cL504 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h82 h31)
    (fun h64 => ctx.cL539 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h82 h31)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.ct5304 m h0 h7 h14 h26 h31 h45 h69 h82 h141)
    (fun h27 => ctx.cL184 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h31) h27)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => t5309 ctx m h0 h7 h14 h29 h31 h45 h69 h82 h141)

theorem t5311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => ctx.ct5302 m h0 h7 h14 h31 h45 h66 h82 h141)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t5310 ctx m h0 h7 h14 h31 h45 h69 h82 h141)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL243 (r252 m) h31 (Seeds.swap_last h0) h71 h45 h141)

theorem t5312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL682 m h0 h7 h14 h26 h31 h47)
    (fun h27 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h28 => ctx.cL290 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h31) (Seeds.swap_last h141) h7 h28)
    (fun h29 => ctx.cL7 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_first h47) (Seeds.swap_first h82))

theorem t5313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL276 (r84 m) (Seeds.swap_last h42) h14 h31 h7 (Seeds.swap_first h82) (Seeds.swap_first h141))
    (fun h43 => Seeds.unit52 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5311 ctx m h0 h7 h14 h31 h45 h82 h141)
    (fun h46 => ctx.cL6 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46 h31)
    (fun h47 => t5312 ctx m h0 h7 h14 h31 h47 h82 h141)

theorem L431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h82 : W82 m) (h141 : W141 m) : False :=
  t5313 ctx m h0 h7 h14 h31 h82 h141

theorem t5314 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.six49 (r4128 m) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => ctx.cL215 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_first h129) (Seeds.swap_last h26) h125 (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h79))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t5315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5314 ctx m h0 h7 h14 h26 h33 h45 h70 h79 h99 h125 h129)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL128 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) h33)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit66 (r255 m) (Seeds.swap_first h83) h125 (Seeds.swap_first h129) (Seeds.swap_first h70))

theorem t5316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) (h99 : W99 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t5315 ctx m h0 h7 h14 h26 h33 h45 h70 h99 h125 h129)

theorem t5317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) (h99 : W99 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => t5316 ctx m h0 h7 h14 h26 h33 h45 h70 h99 h129 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL246 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_first h14) h129 (Seeds.swap_last h33) (Seeds.swap_first h7))
    (fun h141 => Seeds.five0 (r2522 m) (Seeds.swap_first h33) (Seeds.swap_first h129) (Seeds.swap_first h45) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45) (Seeds.swap_last h7))
    (fun h97 => ctx.cL3 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h33))
    (fun h98 => ctx.cL342 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h45 h98)
    (fun h99 => t5317 ctx m h0 h7 h14 h26 h33 h45 h70 h99 h129)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t5319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t5318 ctx m h0 h7 h14 h26 h33 h45 h70 h129)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t5320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) : False :=
  branch21 m
    (fun h126 => ctx.cL203 m h0 h7 h14 h33 h45 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5319 ctx m h0 h7 h14 h33 h45 h70 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h70 : W70 m) : False :=
  t5320 ctx m h0 h7 h14 h33 h45 h70

theorem t5321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) (h130 : W130 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL11 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h14) (Seeds.swap_first h25))
    (fun h121 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h122 => ctx.cL484 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_last h122) h45)
    (fun h123 => ctx.cL195 (r1034 m) (Seeds.swap_last h33) h158 (Seeds.swap_first h123) (Seeds.swap_last h99) (Seeds.swap_first h83))
    (fun h124 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t5321 ctx m h0 h7 h14 h25 h33 h45 h83 h99 h130 h158)
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL573 (r288 m) (Seeds.swap_last h25) (Seeds.swap_last h7) (Seeds.swap_last h161) (Seeds.swap_last h130))

theorem t5323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) : False :=
  branch21 m
    (fun h126 => ctx.cL203 m h0 h7 h14 h33 h45 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t5322 ctx m h0 h7 h14 h25 h33 h45 h83 h99 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5324 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.five37 (r1278 m) (Seeds.swap_last h45) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h180))
    (fun h181 => Seeds.six7 (r3438 m) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h182 => ctx.cL342 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => ctx.cL29 (r2724 m) (Seeds.swap_last h184) (Seeds.swap_last h99) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t5325 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t5324 ctx m h7 h26 h33 h45 h63 h83 h99 h125 h129 h158)
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => Seeds.unit111 (r657 m) (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_last h160) (Seeds.swap_last h14) (Seeds.swap_first h63) (Seeds.swap_first h138))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t5326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL171 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 h125 h61 (Seeds.swap_first h83))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t5325 ctx m h7 h14 h26 h33 h45 h63 h83 h99 h125 h129 h138)
    (fun h64 => ctx.cL308 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h45))
    (fun h65 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t5327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h125 => t5326 ctx m h0 h7 h14 h26 h33 h45 h83 h99 h125 h129 h138)

theorem t5328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => t5327 ctx m h0 h7 h14 h26 h33 h45 h83 h99 h129 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL246 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_first h14) h129 (Seeds.swap_last h33) (Seeds.swap_first h7))
    (fun h141 => Seeds.five0 (r2522 m) (Seeds.swap_first h33) (Seeds.swap_first h129) (Seeds.swap_first h45) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) : False :=
  branch21 m
    (fun h126 => ctx.cL203 m h0 h7 h14 h33 h45 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5328 ctx m h0 h7 h14 h26 h33 h45 h83 h99 h129)
    (fun h130 => ctx.cL140 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) h83 (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) (h99 : W99 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t5323 ctx m h0 h7 h14 h25 h33 h45 h83 h99)
    (fun h26 => t5329 ctx m h0 h7 h14 h26 h33 h45 h83 h99)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t5331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45) (Seeds.swap_last h7))
    (fun h97 => ctx.cL3 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h33))
    (fun h98 => ctx.cL342 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h45 h98)
    (fun h99 => t5330 ctx m h0 h7 h14 h33 h45 h83 h99)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem L622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h83 : W83 m) : False :=
  t5331 ctx m h0 h7 h14 h33 h45 h83

theorem t5332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL24 m h0 h7 h28 h34 h138)
    (fun h139 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h140 => Seeds.six72 (r482 m) (Seeds.swap_last (Seeds.swap_first h182)) h14 (Seeds.swap_last h42) h7 (Seeds.swap_first h140) (Seeds.swap_first h34) h0)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t5332 ctx m h0 h7 h14 h28 h34 h42 h81 h124 h126 h182)
    (fun h43 => ctx.cL49 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 (Seeds.swap_last h14) (Seeds.swap_last h182) h43)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t5334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t5333 ctx m h0 h7 h14 h28 h34 h63 h81 h124 h126 h182)
    (fun h183 => ctx.cL12 (r3176 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h67))
    (fun h184 => Seeds.six62 (r1020 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h28) (Seeds.swap_first h14) h126 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t5335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => t5334 ctx m h0 h7 h14 h28 h34 h63 h67 h81 h124 h126)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL59 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h28))
    (fun h130 => ctx.cL85 m h0 h7 h14 h28 h34 h67 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL504 m h0 h7 h14 h28 h34 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5335 ctx m h0 h7 h14 h28 h34 h63 h67 h81 h124)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t5337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six6 (r992 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h43))
    (fun h99 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h100 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h101 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem t5338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL233 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) (Seeds.swap_first h67) (Seeds.swap_first h126) h29 h42)
    (fun h43 => t5337 ctx m h0 h7 h14 h29 h34 h43 h63 h67 h124)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL448 (r876 m) h126 (Seeds.swap_first h0) h124 (Seeds.swap_first h14) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t5339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => t5338 ctx m h0 h7 h14 h29 h34 h63 h67 h124 h126)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h130 => ctx.cL84 m h0 h7 h14 h29 h34 h67 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL8 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 h124)
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => t5336 ctx m h0 h7 h14 h28 h34 h63 h67 h124)
    (fun h29 => t5339 ctx m h0 h7 h14 h29 h34 h63 h67 h124)

theorem t5341 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.six47 (r3276 m) (Seeds.swap_first h180) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h14) (Seeds.swap_first h159) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.six72 (r482 m) (Seeds.swap_last (Seeds.swap_first h182)) h14 (Seeds.swap_last h42) h7 (Seeds.swap_first h140) (Seeds.swap_first h34) h0)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t5342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL3 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h34))
    (fun h98 => ctx.cL6 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28) (Seeds.swap_last h7))
    (fun h99 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h100 => ctx.cL597 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h100) (Seeds.swap_last h34))
    (fun h101 => t5341 ctx m h0 h7 h14 h28 h34 h42 h65 h81 h101 h124 h140 h159)

theorem t5343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r2057 m) h67 h42 (Seeds.swap_first h156))
    (fun h157 => ctx.cL597 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h67) (Seeds.swap_last h157) h124)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t5342 ctx m h0 h7 h14 h28 h34 h42 h65 h67 h81 h124 h140 h159)
    (fun h160 => ctx.cL157 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t5344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL24 m h0 h7 h28 h34 h138)
    (fun h139 => ctx.cL659 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h42) (Seeds.swap_first h67))
    (fun h140 => t5343 ctx m h0 h7 h14 h28 h34 h42 h65 h67 h81 h124 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => t5344 ctx m h0 h7 h14 h28 h34 h42 h65 h67 h81 h124)
    (fun h43 => ctx.cL448 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h34) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL76 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h81 h45 h124)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t5346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL8 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 h124)
    (fun h27 => ctx.cL87 m h0 h7 h14 h27 h67 h81)
    (fun h28 => t5345 ctx m h0 h7 h14 h28 h34 h65 h67 h81 h124)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5346 ctx m h0 h7 h14 h34 h65 h67 h81 h124)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.five18 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_last h67) (Seeds.swap_first h83) h65)

theorem t5348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t5340 ctx m h0 h7 h14 h34 h63 h67 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t5347 ctx m h0 h7 h14 h34 h65 h67 h124)

theorem L391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h67 : W67 m) (h124 : W124 m) : False :=
  t5348 ctx m h0 h7 h14 h34 h67 h124

theorem t5349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) : False :=
  branch16 m
    (fun h96 => ctx.cL105 (r2648 m) h71 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL539 (r566 m) (Seeds.swap_last h98) (Seeds.swap_last h79) (Seeds.swap_last h42) (Seeds.swap_first h71) (Seeds.swap_first h34) (Seeds.swap_last h7))
    (fun h99 => ctx.cL637 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_last h99) h7)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t5350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => t5349 ctx m h0 h7 h14 h26 h34 h42 h63 h71 h79)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL659 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_last h79) h125)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL121 (r170 m) (Seeds.swap_last h7) h79 h63 (Seeds.swap_last h14) h47 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t5351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL408 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h125)) h0 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL371 (r3662 m) (Seeds.swap_first h98) (Seeds.swap_first h71) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h63) (Seeds.swap_last h125))
    (fun h99 => ctx.cL637 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_last h99) h7)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t5352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last h71) h34)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t5351 ctx m h0 h7 h14 h26 h34 h63 h71 h81 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t5353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5350 ctx m h0 h7 h14 h26 h34 h63 h71 h79 h125)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5352 ctx m h0 h7 h14 h26 h34 h63 h71 h81 h125)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t5354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t5353 ctx m h0 h7 h14 h26 h34 h63 h71 h125)
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => ctx.cL231 m h0 h7 h14 h28 h34 h125)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t5355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL258 (r126 m) h7 h0 h61 h71 h34 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t5354 ctx m h0 h7 h14 h34 h63 h71 h125)
    (fun h64 => ctx.cL298 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h71 h34)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h125 : W125 m) : False :=
  t5355 ctx m h0 h7 h14 h34 h71 h125

theorem t5356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL138 (r302 m) h96 (Seeds.swap_last h62) (Seeds.swap_first h27) h66 (Seeds.swap_last h7) (Seeds.swap_last h14))
    (fun h63 => Seeds.five13 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h127) (Seeds.swap_first h66) (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h64 => ctx.cL333 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h65 => ctx.cL46 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h27) h66 (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h43))

theorem t5357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h66 : W66 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L431 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h79 h34 h127)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL302 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 (Seeds.swap_first h34) h29 (Seeds.swap_first h127))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.six49 (r3176 m) (Seeds.swap_last h34) (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t5356 ctx m h0 h7 h14 h27 h34 h43 h66 h96 h127)
    (fun h28 => ctx.cL342 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h29 => t5357 ctx m h0 h7 h14 h29 h34 h66 h127)

theorem t5359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h45 : W45 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => ctx.cL312 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 h45 (Seeds.swap_last h26) (Seeds.swap_first h127))
    (fun h27 => ctx.cL141 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h34) (Seeds.swap_first h27) (Seeds.swap_first h83) (Seeds.swap_first h45))
    (fun h28 => ctx.cL342 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h29 => Seeds.six49 (r3176 m) (Seeds.swap_last h34) (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h45 : W45 m) (h66 : W66 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L431 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h79 h34 h127)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t5359 ctx m h0 h7 h14 h34 h45 h66 h83 h96 h127)

theorem t5361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h66 : W66 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => t5358 ctx m h0 h7 h14 h34 h43 h66 h96 h127)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5360 ctx m h0 h7 h14 h34 h45 h66 h96 h127)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL340 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h47) (Seeds.swap_last h66) (Seeds.swap_last h127) h0)

theorem t5362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL126 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h181)) h96 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h34))
    (fun h182 => Seeds.unit107 (r633 m) h182 (Seeds.swap_first h127) h96 (Seeds.swap_last h7) (Seeds.swap_first h34))
    (fun h183 => Seeds.five0 (r1166 m) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h184 => ctx.cL597 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => ctx.cL704 m h0 h7 h34 h69 h185)

theorem t5363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => t5362 ctx m h0 h7 h34 h43 h62 h69 h83 h96 h127 h161)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL123 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h45 h161 h96)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => ctx.cL47 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h157 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL94 (r302 m) h96 (Seeds.swap_last h62) (Seeds.swap_first h69) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t5363 ctx m h0 h7 h14 h27 h34 h62 h69 h83 h96 h127 h161)

theorem t5365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => ctx.cL681 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => t5364 ctx m h0 h7 h14 h27 h34 h62 h69 h83 h96 h122 h127)
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => ctx.cL189 (r126 m) h7 h0 (Seeds.swap_last h14) h69 h96 h124)
    (fun h125 => ctx.cL500 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h125 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h69)))

theorem t5366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => Seeds.unit0 (r360 m) h26 h62)
    (fun h27 => t5365 ctx m h0 h7 h14 h27 h34 h62 h69 h83 h96 h127)
    (fun h28 => ctx.cL342 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h29 => ctx.cL143 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) h69 (Seeds.swap_first h29) h34)

theorem t5367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t5366 ctx m h0 h7 h14 h34 h62 h69 h83 h96 h127)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL333 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h65 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t5368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L431 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h79 h34 h127)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL3 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_first h81))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t5367 ctx m h0 h7 h14 h34 h69 h83 h96 h127)

theorem t5369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => t5361 ctx m h0 h7 h14 h34 h66 h96 h127)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t5368 ctx m h0 h7 h14 h34 h69 h96 h127)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL130 (r126 m) h7 h0 (Seeds.swap_last h14) h71 h96 h127)

theorem L494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h96 : W96 m) (h127 : W127 m) : False :=
  t5369 ctx m h0 h7 h14 h34 h96 h127

theorem t5370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL8 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 h124)
    (fun h27 => ctx.cL83 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h126 h71)
    (fun h28 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h29 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))

theorem t5371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5370 ctx m h0 h7 h14 h34 h61 h71 h81 h124 h126 h139)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => ctx.cL297 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h81) (Seeds.swap_last h139) h0 h63)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t5372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h83 : W83 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL8 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 h124)
    (fun h27 => ctx.cL83 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h126 h71)
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t5373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5371 ctx m h0 h7 h14 h34 h71 h81 h124 h126 h139)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t5372 ctx m h0 h7 h14 h34 h71 h83 h124 h126)

theorem t5374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL139 (r126 m) h7 h0 h61 h28 h34 (Seeds.swap_first h126))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => ctx.cL297 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h28)) h81 (Seeds.swap_last h14))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t5375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL8 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 h124)
    (fun h27 => ctx.cL83 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h126 h71)
    (fun h28 => t5374 ctx m h0 h7 h14 h28 h34 h71 h81 h124 h126)
    (fun h29 => Seeds.unit107 (r2851 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h140)) h71 h29 (Seeds.swap_first h126))

theorem t5376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL143 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_last h140) (Seeds.swap_first h79) (Seeds.swap_first h0) (Seeds.swap_last h71))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5375 ctx m h0 h7 h14 h34 h71 h81 h124 h126 h140)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t5372 ctx m h0 h7 h14 h34 h71 h83 h124 h126)

theorem t5377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h71 : W71 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t5373 ctx m h0 h7 h14 h34 h71 h124 h126 h139)
    (fun h140 => t5376 ctx m h0 h7 h14 h34 h71 h124 h126 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => L391 ctx m h0 h7 h14 h34 h67 h124)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL68 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)) h124)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t5377 ctx m h0 h7 h14 h34 h71 h124 h126)

theorem L671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h124 : W124 m) (h126 : W126 m) : False :=
  t5378 ctx m h0 h7 h14 h34 h124 h126

theorem t5379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L431 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h79 h34 h127)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h127 : W127 m) (h185 : W185 m) : False :=
  t5379 ctx m h0 h7 h14 h34 h127 h185

theorem t5380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h63 : W63 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => ctx.cL107 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h7)) h138 h14)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t5381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL673 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h43 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t5380 ctx m h0 h7 h14 h43 h63 h125 h138)
    (fun h64 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h125 : W125 m) (h138 : W138 m) : False :=
  t5381 ctx m h0 h7 h14 h43 h125 h138

theorem t5382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h46 : W46 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => ctx.cL20 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t5383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t5382 ctx m h0 h7 h35 h46 h122 h129)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L431 ctx, L336 ctx, L622 ctx, L391 ctx, L346 ctx, L494 ctx, L671 ctx, L503 ctx, L654 ctx, t5383 ctx⟩

end SevenDirections.Checked.B67
